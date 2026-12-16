"""Verify the audited manuscripts and rebuild every proof in isolation."""
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CLAIMS = {
    "projection": ("Projection", "sharp_lower sharp_upper"),
    "sat": ("Residuals", "product_count product_zero exact_live exact_zero exact_total"),
    "width": ("GuardCover", "fixed_of_cover five_cover signed_four"),
}
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def verify(name, lean):
    namespace, names = CLAIMS[name]
    folder = ROOT / name
    audit = (folder / "AUDIT.md").read_text()
    for file in ("Main.lean", "paper.md"):
        digest = sha256((folder / file).read_bytes()).hexdigest()
        if f"{digest}  {file}" not in audit.splitlines():
            raise ValueError(f"{name}/{file} differs from the audit")
    source = (folder / "Main.lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|extern|run_tac)\b", source):
        raise ValueError(f"unexpected proof feature in {name}")
    with tempfile.TemporaryDirectory() as tmp:
        def run(*args):
            return subprocess.check_output(
                [lean, *args], cwd=tmp, env={"PATH": os.environ["PATH"], "LEAN_PATH": "."},
                text=True, stderr=subprocess.STDOUT,
            ).strip()

        shutil.copyfile(ROOT / "lean-toolchain", Path(tmp, "lean-toolchain"))
        shutil.copyfile(folder / "Main.lean", Path(tmp, "Main.lean"))
        if not run("--version").startswith("Lean (version 4.19.0,"):
            raise ValueError("expected Lean 4.19.0")
        lib = Path(run("--print-prefix")) / "lib/lean"
        deps = {Path(p).resolve() for p in run("--deps", "Main.lean").splitlines()}
        expected = {lib / "Init.olean"}
        if name != "width":
            expected.add(lib / "Std.olean")
        if deps != {p.resolve() for p in expected}:
            raise ValueError(f"unexpected dependencies for {name}: {deps}")
        run("-DwarningAsError=true", "-o", "Main.olean", "Main.lean")
        targets = [namespace + "." + t for t in names.split()]
        Path(tmp, "Check.lean").write_text(
            "import Main\n" + "".join(f"#print axioms {t}\n" for t in targets)
        )
        report = run("-DwarningAsError=true", "Check.lean")
        lines = report.splitlines()
        for target, line in zip(targets, lines, strict=True):
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
            if not m or m[1] != target or not set(m[2].split(", ")) <= STANDARD:
                raise ValueError(line)
        print(report)


if __name__ == "__main__":
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Lean 4.19.0 must be on PATH")
    try:
        for note in CLAIMS:
            verify(note, lean)
        preprint = ROOT / "depth-four"
        report = subprocess.check_output(["./verify.sh"], cwd=preprint)
        if report != (preprint / "verification.txt").read_bytes():
            raise SystemExit("Depth-four verification log differs from the release")
        print(report.decode(), end="")
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.output) from error
