"""Render the research notes from their audited Markdown, or check their PDFs."""
import argparse
from pathlib import Path

import pypandoc
import typst

ROOT = Path(__file__).resolve().parent
VERSIONS = {
    'matching': 'v1.2.0', 'subset': 'v1.2.0', 'diagonal': 'v1.5.0',
    'preview': 'v1.6.0', 'masks': 'v1.7.0', 'sparse': 'v1.8.0',
    'hitting': 'v1.9.0', 'negative': 'v1.10.1', 'omission': 'v1.11.0',
}
URL = 'https://github.com/yangjuns/lean-complexity-notes/blob/v1.2.0'
STYLE = r"""
#set document(date: none)
#let ink = rgb("#103e37")
#set page(paper: "a4", margin: (x: 24mm, y: 24mm),
  header: block(width: 100%, below: 0pt)[
    #set text(8.8pt, fill: ink)
    *LEAN COMPLEXITY NOTES* #h(1fr) Research note  /  v1.2.0
    #v(-4pt)
    #line(length: 100%, stroke: 0.6pt + ink)
  ],
  footer: context text(8.8pt, fill: ink)[AI-assisted  ·  Not peer reviewed #h(1fr) Lean 4.19.0   /   #counter(page).display("1 / 1", both: true)])
#set text(font: "Libertinus Serif", size: 11.35pt, lang: "en")
#set par(justify: true, leading: 0.59em)
#show heading.where(level: 1): set text(21pt, fill: ink)
#show heading.where(level: 1): set par(justify: false)
#show heading.where(level: 2): set text(14pt, fill: ink)
#show link: set text(fill: rgb("#00625e"))
#set table(stroke: none, inset: (x: 8pt, y: 3pt),
  fill: (_, y) => if y == 0 {rgb("#cbe4dc")} else if calc.even(y) {rgb("#eff6f4")})
"""

def render(folder):
    paper = (folder / 'paper.md').read_text(encoding='utf-8')
    title = paper.splitlines()[0].removeprefix('# ')
    version = VERSIONS[folder.name]
    url = URL.replace('v1.2.0', version)
    for name in ('Main.lean', 'AUDIT.md'):
        paper = paper.replace(f']({name})', f']({url}/{folder.name}/{name})')
    body = pypandoc.convert_text(paper, 'typst', format='markdown+tex_math_dollars')
    if folder.name == 'masks':
        # Keep the short inequalities and the two-row construction paragraphs intact.
        body = ('#show math.equation.where(block: false): it => box(it)\n'
                '#show par: it => block(breakable: false, it)\n' + body)
    if folder.name in ("preview", "hitting", "negative", "omission"):
        body = body.replace(" sect ", " ∩ ")
    if folder.name == 'omission':
        body = body.replace(" diameter ", " ∅ ").replace(r"L \\ C", "L ∖ C")
        body = body.replace(r"\| p \|", "abs(p)")
        # Keep the union tests together and give the reporting criterion its full proof.
        body = '#show math.equation.where(block: false): it => box(it)\n' + body
        for start in ('#emph[Proof.] Apply Lemma 1', 'A sufficient promise'):
            body = body.replace(start, '#pagebreak()\n' + start, 1)
    if folder.name == 'negative':
        # Preserve set notation and keep the conflict formula with its introduction.
        body = body.replace(" diameter ", " ∅ ").replace(r"E \\ T", "E ∖ T")
        body = body.replace("for every $t gt.eq N$", "#box[for every $t gt.eq N$]")
        body = body.replace("For each pair", "#pagebreak()\nFor each pair", 1)
    if folder.name == 'subset':
        body = body.replace("#strong[Proof.] Before", "#pagebreak()\n#strong[Proof.] Before")
    source = STYLE.replace("v1.2.0", version) + f'#set document(title: "{title}")\n' + body
    return typst.compile(source.encode(), ignore_system_fonts=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--paper', choices=VERSIONS, help='Render only the selected note')
    args = parser.parse_args()
    for name in (args.paper,) if args.paper else VERSIONS:
        pdf = ROOT / name / 'paper.pdf'
        data = render(pdf.parent)
        if args.write:
            pdf.write_bytes(data)
        elif data != pdf.read_bytes():
            raise SystemExit(f'PDF mismatch for {name}')
        print(f'{name} PDF verified' if not args.write else f'Wrote {pdf}')
