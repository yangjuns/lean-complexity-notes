# Lean notes on Boolean complexity

Three AI-assisted research notes with self-contained proofs in Lean 4.19.0.
The notes have not been peer reviewed. No priority claim is made.
They study restricted representations and query models. The P versus NP question remains open here.

| Research question | Result and evidence |
| --- | --- |
| [How many clauses express binary inner-product orthogonality?](projection/paper.md) | Exactly (3ⁿ − 1)/2 on the original bits, even with a free affine side condition. [Proof](projection/Main.lean) · [Audit](projection/AUDIT.md) |
| [When can adaptive queries become a fixed list?](width/paper.md) | A cover by N test rows gives 1 + N(h − 1) queries for positive height budget h. A signed four-column condition gives 5h − 4. [Proof](width/Main.lean) · [Audit](width/AUDIT.md) |
| [How many residual functions remain across a cut?](sat/paper.md) | For disjoint not-all-equal triples, 2ʳ3ˢ live functions where r and s count triples with one and two bits read. One extra false function occurs exactly when some triple is fully read. [Proof](sat/Main.lean) · [Audit](sat/AUDIT.md) |

## Reproduce the release

With Python 3.10 or later and Lean 4.19.0 on PATH, run from the repository root.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
```

Each audit records the hashes of the note and its proof. The script checks
these hashes and the direct toolchain dependencies, builds each source in
its own empty directory with warnings as errors, then imports the result to
check the axiom dependencies of the named theorems. The only allowed axioms
are Lean's standard propext, Classical.choice and Quot.sound. No external
enumerator, prebuilt project module or additional package is needed.
The correspondence of prose and mathematical definitions is a separate
review documented in each audit.
