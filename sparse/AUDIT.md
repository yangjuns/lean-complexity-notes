# Audit of Sparse diagonal selection under a prefix budget

The [v1.8.0 note](paper.md) uses twelve theorems in the namespace `SparseWitness` of [Main.lean](Main.lean). The general results are `prefixBound`, `recurringHits` and `escapes`. The logarithmic instance uses `logSchedule`, `logDiagonal` and the separate theorem `locality`.

## Statement correspondence

- **Section 1, definitions.** Each array has type `Nat → Nat → Prop` with the row index first. `Unbounded` quantifies over every lower bound and allows equality at that bound. `Within P b` tests every list of distinct members of $P$ at most $N$ and bounds its length by $b(N)$. Neither endpoint of the prefix $0,\ldots,N$ is excluded. `First` requires membership at $n$, the bound $t\le n$ and absence throughout $t\le m<n$. `Selected` also requires the witness index $s<b(n)$.
- **Theorem 1.** The two conditions form `Schedule` in the order stated. `prefixBound` uses only the first. `firstUnique` makes the relation from requests to first occurrences single valued. `countByRequests` bounds the length of a list of distinct outputs covered by a list of requests. Several requests may cover the same output. For `prefixBound` the covering list is `List.range (b N)`. For `recurringHits` the second schedule condition supplies a sufficiently late threshold. An unbounded row supplies an upper witness $N$ for `firstExists`. This lemma proves existence of a first point by induction on $N$. Its conclusion only asserts `First`. The first schedule condition then bounds the witnessing index at the chosen point.
- **Theorem 2.** `Reliable A C b` requires both unboundedness of $C_i$ and eventual exclusion from $A_i$ only when `Within (A i) b` holds. The cutoff is inside the quantifier over rows. Exclusion applies at the cutoff itself. The conclusion of `escapes` negates the existence of a row agreeing with the selection at every column. The proof first transfers the prefix bound to the putative equal row and then invokes reliability on that row.
- **Theorem 3.** `row` takes the first coordinate of `visit`. `threshold s` is $2^{s+1}$. The first part of `logSchedule` uses `Nat.le_log2` after deriving $N>0$ from the threshold inequality. The second uses the occurrence of $(i,k)$ and the bound on the second coordinate. The budget is `Nat.log2 N` with no additive term. The combined statement `logDiagonal` assumes `Reliable A C Nat.log2` for the conjunction of all three conclusions. Its first two conjuncts also follow directly from `prefixBound` and `recurringHits` using `logSchedule`, with no hypothesis on $A$ or $C$.
- **Theorem 4.** `locality` quantifies over two arrays and one column $n$. Agreement is pointwise equivalence for row indices strictly below `Nat.log2 n` and column indices at most $n$. The first coordinate bound in `coordinates` puts the witnessing row inside this rectangle. The same request works in both directions. This theorem is independent of `Reliable` and of `logDiagonal`.

The declarations specify predicates and their logical dependence on array entries. They provide no machine model, verifier construction, running time bound, spacing guarantee or complexity class separation. The note makes no priority claim and has not undergone peer review.

## Source and theorem dependencies

The definition `visit` and the proofs of `along` and `visits` reproduce the [v1.5.0 enumeration](https://github.com/yangjuns/lean-complexity-notes/blob/v1.5.0/diagonal/Main.lean) in this note's namespace. No earlier module is imported. The table lists direct references to other named theorems of this file, omitting definitions and Lean library lemmas.

| Theorem | Named theorem dependencies |
| --- | --- |
| `firstExists` | None |
| `firstUnique` | None |
| `countByRequests` | None |
| `prefixBound` | `firstUnique`, `countByRequests` |
| `recurringHits` | `firstExists` |
| `escapes` | `prefixBound`, `recurringHits` |
| `along` | None |
| `visits` | `along` |
| `coordinates` | None |
| `logSchedule` | `visits`, `coordinates` |
| `locality` | `coordinates` |
| `logDiagonal` | `prefixBound`, `recurringHits`, `escapes`, `logSchedule` |

## Files and axiom checks

At the collection root run `sha256sum -c SHA256SUMS` and `python3 verify.py --jobs 1`. The verifier builds the proof in a fresh directory with Lean 4.19.0 and warnings as errors. A separate checker verifies that each target is a theorem of the compiled module and reports its axiom dependencies.

```text
8b009bb982f54efc8dcfe984fe066f1a6f538deffc02b2b5cd4d4a35ef73f911  Main.lean
448da027454c5a06d7ab99e3d24ce4959698dbefc382a7700c78b2519d59a0b3  paper.md
```

The expected report lists no axioms for `firstUnique`, exactly `propext` and `Quot.sound` for `along` and `visits`, and exactly `propext`, `Classical.choice` and `Quot.sound` for each of the other nine theorems.

```lean
#print axioms SparseWitness.firstExists
#print axioms SparseWitness.firstUnique
#print axioms SparseWitness.countByRequests
#print axioms SparseWitness.prefixBound
#print axioms SparseWitness.recurringHits
#print axioms SparseWitness.escapes
#print axioms SparseWitness.along
#print axioms SparseWitness.visits
#print axioms SparseWitness.coordinates
#print axioms SparseWitness.logSchedule
#print axioms SparseWitness.locality
#print axioms SparseWitness.logDiagonal
```
