# Statement and dependency audit

The [note](paper.md) uses [Lean 4.19.0](Main.lean) with the implicit Init import only. All declarations below are in namespace UniformSpacing. The family is a predicate on predicates on the natural numbers. The definition Tall is always **countable** tallness in this file.

## Statement map

- Theorem 1 is `criterion`. It assumes downward closure for the subset relation and closure under admissibility of every half-open initial cut. Each target row is unbounded. One admissible set must meet all rows unboundedly. On the other side a *single* threshold and nondecreasing majorant of the identity work for all sets, with a strict gap for each pair. The converse uses neither closure assumption.
- `cofinite` concerns extensions of a good set by one integer. Its conclusion is eventual goodness, with a threshold that can depend on the set. It needs no finiteness assumption on that set. The uniformization uses only histories inside a fixed finite interval.
- `intersection` assumes both families satisfy the two closure conditions and are separately countably tall. Its conclusion concerns two families. It gives no assertion for a countably infinite intersection.
- Theorem 2 is `budgetCriterion`. The resource type is arbitrary in Type. Each budget and charge is natural-valued, and each prefix inequality is tested on all duplicate-free lists of selected indices through its **inclusive** endpoint. The full prefix is one such list and any sublist has no greater total charge. No search bound or decidability of the functions is assumed.
- In the example, `exactSize` uses a list-based cardinality upper bound and applies even at zero. `slack` uses the positive parameter d+1. The inequality uses addition to avoid truncated subtraction. `obstruction` applies to every finite bound. The use of the constant full target in its proof excludes even one infinite admissible set.

## Dependencies

The enumeration visit, along and visits is reused from [Preview](https://github.com/yangjuns/lean-complexity-notes/blob/v1.6.0/preview/Main.lean). It is included in this file. Direct local theorem dependencies, excluding definitions and core library lemmas, are as follows.

| Conclusion | Local dependencies |
| --- | --- |
| visits | along |
| cofinite | visits |
| uniformOfTall | cofinite, finiteBound, majorant, rising, latest, emptyGood, goodMember |
| spacedHits | visits |
| tallOfUniform | spacedHits |
| criterion | uniformOfTall, tallOfUniform |
| intersection | uniformOfTall, spacedHits |
| budgetCriterion | criterion, budgetDown, budgetClosed |
| exactSize | listBound, totalCost |
| many | listBound |
| obstruction | many, exactSize |

All other targets use no earlier local theorems. The nonconstructive steps include simultaneous choice of counterexample tables, thresholds and witnesses. The note does not assert a computable selector, a complexity separation, or priority for the criterion.

## Reproduction

At the collection root, check the manifest with `sha256sum -c SHA256SUMS` and run `python3 verify.py --jobs 1`. The verifier compiles each source in isolation, rejects unexpected imports and checks the theorem names and axiom reports. The expected axiom sets are empty for emptyGood, goodMember, budgetDown and budgetClosed. The theorem rising uses only propext. Theorems along, visits, listBound, totalCost, exactSize, slack, many and obstruction use propext and Quot.sound. The remaining targets also use Classical.choice.

~~~
422ac54895cdcf6756a629a48a3b3d58290e77316afe5fb0e81941e9d5922222  paper.md
b80c5555b4f6b0757fda9a55760732e6bd68f8f5c34b83d0051f07d6d0c10115  Main.lean
~~~

~~~lean
#print axioms UniformSpacing.along
#print axioms UniformSpacing.visits
#print axioms UniformSpacing.emptyGood
#print axioms UniformSpacing.goodMember
#print axioms UniformSpacing.cofinite
#print axioms UniformSpacing.finiteBound
#print axioms UniformSpacing.majorant
#print axioms UniformSpacing.rising
#print axioms UniformSpacing.latest
#print axioms UniformSpacing.uniformOfTall
#print axioms UniformSpacing.spacedHits
#print axioms UniformSpacing.tallOfUniform
#print axioms UniformSpacing.criterion
#print axioms UniformSpacing.intersection
#print axioms UniformSpacing.budgetDown
#print axioms UniformSpacing.budgetClosed
#print axioms UniformSpacing.budgetCriterion
#print axioms UniformSpacing.listBound
#print axioms UniformSpacing.totalCost
#print axioms UniformSpacing.exactSize
#print axioms UniformSpacing.slack
#print axioms UniformSpacing.many
#print axioms UniformSpacing.obstruction
~~~
