# Audit of Exact lookahead for recurrent selection with spacing constraints

The release uses Lean 4.19.0 and its implicit Init import. The proof has no external packages. Run `sha256sum -c SHA256SUMS` and `python3 verify.py --jobs 1` at the collection root. The verifier builds each note in a fresh directory, requires the listed declarations to be theorems in the compiled module, and checks their axiom reports.

## Statement correspondence

- The table in the paper is row-major. `Often` uses arbitrarily large indices. `Hits` quantifies over every row whose support is unbounded. `Spaced` tests every ordered pair of selected columns beyond a cutoff, including the cutoff as a possible first column.
- `Possible` quantifies over one selector before the array. It permits an array-dependent cutoff. `Reads` is extensional agreement through column H(n), inclusive, over all rows. `exactPreview` assumes H is nondecreasing and H(n) is at least n. It makes no regularity assumption on G. Its right side has a single threshold independent of the array.
- In Section 2, the trace constructing the input is column-major. `against` transposes it when supplying an array to the selector. Its two disjuncts force rows other than 0 and 1 to be empty. `causalInput` establishes independence from the current and later columns, and `builtPrefix` and `fixed` justify the successive construction. `necessary` bounds the entire finite image of early indices. It does not assume monotonicity of either function.
- In Section 3, `along`, `visits` and `coordinates` supply the diagonal requests. `Visible` tests the whole window before `Next` tests membership at the current column. `localStep` and `serviceRule` give the recursion. `localSelection` restricts agreement to rows through n and columns through H(n).
- In Section 4, `spacing` uses H with cutoff zero. `serveOne` rules out an earlier selection obstructing the distant point. `priority` handles bounded rows and served requests, and `recurrent` applies it to an arbitrarily late request for the target row. The positive direction of `exactPreview` uses this same selector for every G and transfers the spacing inequality with the given uniform cutoff.

The comparison with delay games provides context only. No complexity bound, separation, mechanized literature comparison or priority claim forms part of the theorem. The source and statement received separate checks. This release has not undergone journal or conference peer review.

## Files and axiom checks

```text
ec521514fed967cbcaa81af51d4c63bf9192012de813549bbf6989c91e7fa364  Main.lean
304690b85f2347183229d8b0417de174ef984a783cd109eb9ef91c7da6c83fa3  paper.md
```

The axiom reports for the following 15 declarations use only a subset of propext, Classical.choice and Quot.sound.

```lean
#print axioms Preview.builtPrefix
#print axioms Preview.fixed
#print axioms Preview.causalInput
#print axioms Preview.necessary
#print axioms Preview.along
#print axioms Preview.visits
#print axioms Preview.coordinates
#print axioms Preview.localStep
#print axioms Preview.serviceRule
#print axioms Preview.localSelection
#print axioms Preview.spacing
#print axioms Preview.serveOne
#print axioms Preview.priority
#print axioms Preview.recurrent
#print axioms Preview.exactPreview
```
