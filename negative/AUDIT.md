# Statement and dependency audit

The [note](paper.md) uses [Lean 4.19.0](Main.lean) with the implicit Init import only. All declarations below are in namespace NegativeCells.

## Statement map

- A table is a predicate on pairs of natural numbers. Hits S r requires one hit in each unbounded row indexed below r on every table. There may be other rows. Separated forbids adjacent selections everywhere. Certificates quantifies over every selection and all supersets of the table that avoid the listed zeros. It allows all positive cells for free.
- The lemma is cofinite. Possible permits a different table at each row and column. The common threshold is common.
- The counting theorem is adjacent. The reduction to lists of row indices is reduce. Block records a sufficient condition on the row indices of all newly true cells in a superset, without asserting a converse. The proof of clash uses the union of two tables. Theorem cover counts pairs with multiplicity at most the list lengths, even if a row index repeats.
- The consequences are finiteRows, unbounded and impossible. The first two cover constant and variable budgets. The last excludes every fixed budget for countably many rows. No effective selection or lower bound on computation time is claimed.

## Direct local dependencies

| Target | Earlier theorems |
| --- | --- |
| exchange | constant, split |
| bound | constant, monotone, split, point |
| cover | monotone, constant, split, exchange, bound |
| common | cofinite |
| blocks | reduce |
| adjacent | common, blocks, cover, clash |
| finiteRows | adjacent |
| unbounded | adjacent |
| impossible | finiteRows |

All other targets use no earlier local theorems. The word split inside point is a tactic.

## Reproduction

At the collection root run `sha256sum -c SHA256SUMS` and `python3 verify.py --jobs 1`. The axiom report for constant lists propext. Theorems monotone, split, exchange, point, bound, cover, reduce and clash use propext and Quot.sound. The remaining targets also use Classical.choice.

~~~
725de2a697786c6586b291efb241363fbf011a8d96f68a401953e23dd0f53f59  paper.md
639ef082b4cf79b0bf19e829be0d9c5067680c5e40c1d6b03697d8ce26d3370a  Main.lean
~~~

~~~lean
#print axioms NegativeCells.constant
#print axioms NegativeCells.monotone
#print axioms NegativeCells.split
#print axioms NegativeCells.exchange
#print axioms NegativeCells.point
#print axioms NegativeCells.bound
#print axioms NegativeCells.cover
#print axioms NegativeCells.cofinite
#print axioms NegativeCells.common
#print axioms NegativeCells.reduce
#print axioms NegativeCells.clash
#print axioms NegativeCells.blocks
#print axioms NegativeCells.adjacent
#print axioms NegativeCells.finiteRows
#print axioms NegativeCells.unbounded
#print axioms NegativeCells.impossible
~~~
