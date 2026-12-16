# Statement and dependency audit

The [paper](paper.md) and [Lean proof](Main.lean) use one abstract type of vertices. Only the implicit Init import of Lean 4.19.0 is used in the proof. The independent checker imports Lean reflection to inspect the compiled module.

## Scope of the statements

1. In LocalOmission, Frame supplies the length function, rank, truth predicate, base flag and a relation between a parent and an ordered pair of children. Legal includes length equality, strict descent on both sides, and the truth equivalence for **each** allowed pair. TotalOnTruth covers every true nonbase. Lemma 1 uses descend in one direction and reflect in the other. The former needs coverage but no label soundness. The latter needs soundness but no coverage. localized specializes to bounded bit strings. noShort expands the negative quantifier. uncovered checks the incomplete three-vertex frame explicitly.
2. In UnionOmission, the index list of Joined need not be duplicate-free. Theorem 2 uses sameLength, allAtBase, branchMember, branchIntersection and vertexWitness. The test at a vertex ranges over all its decompositions. Comparable means inclusion of the two child supports in one direction or the other, separately at each decomposition of a true parent. The corresponding local transfers are comparableBranch and comparableVertex. The two-label criterion is twoColors. The height-one example uses heightOne, emptyProof, oppositeLeaf and noCommonVertex. terminalCommon excludes a common omission without a common defect at a vertex with no outgoing pair. Minimality refers only to height.
3. In PromiseOmission, Eligible is the predicate defining L. Reported quantifies over one vertex at the specified length. Theorem 3 uses pointwiseCriterion, lengthCriterion and existenceCriterion. The third statement keeps an explicit coverage implication. No negative evidence is inferred from disjointness. truthPromise and shortWitnesses are conditional on agreement on true vertices. oneChild still checks both child labels on a branch. These sufficient promises range over all corresponding true vertices in the frame, without restricting them to length n. uniqueOmission realizes the six-vertex example at any one common length. UniqueSplit counts ordered pairs.
4. In RootOmission, Reach is reflexive and admits either child of each retained pair. ReachableDefect tests AtVertex in the original frame. Proposition 4 is retainedCriterion, with the two implications rootDescent and rootMissing. allEdges and preservingPairs are specializations. fiveVertices realizes the counterexample with a single-bit certificate and a bound of one.

No efficient computation of any predicate, polynomial bound, encoding of propositional formulas or unconditional existence of a missing certificate is claimed. The examples use abstract vertices. The literature reference is background and is not a premise of any theorem.

## Proof dependencies

The following table lists direct references to the other named theorems in this note, obtained from the compiled proof terms. Definitions and Lean library dependencies are omitted. Unlisted targets have no direct reference to another theorem on the list.

| Target | Earlier theorems |
| --- | --- |
| LocalOmission.localized | LocalOmission.descend, LocalOmission.reflect |
| UnionOmission.branchIntersection | UnionOmission.branchMember |
| UnionOmission.unionOnlyBranch | UnionOmission.branchIntersection |
| UnionOmission.comparableBranch | UnionOmission.branchIntersection, UnionOmission.joinedSound |
| UnionOmission.comparableVertex | UnionOmission.allAtBase, UnionOmission.comparableBranch |
| UnionOmission.sameLength | LocalOmission.descend, LocalOmission.reflect, UnionOmission.joinedSound |
| UnionOmission.noCommonVertex | UnionOmission.defectAtLength, UnionOmission.sameLength, UnionOmission.heightOne, UnionOmission.oppositeLeaf |
| PromiseOmission.truthPromise | PromiseOmission.eligibleTruth |
| PromiseOmission.shortWitnesses | PromiseOmission.defectAt, PromiseOmission.truthPromise |
| PromiseOmission.oneChild | PromiseOmission.eligibleTruth |
| PromiseOmission.noDefect | LocalOmission.descend, LocalOmission.reflect |
| PromiseOmission.lengthCriterion | PromiseOmission.eligibleTruth, PromiseOmission.noDefect, PromiseOmission.eligibleWhenExact |
| PromiseOmission.existenceCriterion | PromiseOmission.lengthCriterion |
| RootOmission.rootDescent | RootOmission.reachableTruth |
| RootOmission.rootMissing | RootOmission.along |
| RootOmission.retainedCriterion | RootOmission.rootDescent, RootOmission.rootMissing |
| RootOmission.allEdges | RootOmission.retainedCriterion |
| RootOmission.preservingPairs | RootOmission.retainedCriterion |

## Reproduction

At the collection root run `sha256sum -c SHA256SUMS` followed by `python3 verify.py --jobs 1`. The checker recompiles the file in a new directory, checks module ownership of every named theorem and reports its axioms. Only propext, Quot.sound and Classical.choice are permitted.

~~~
f3afa21fe31529f3e05d5e3eff87061d129e2290f53da72ef6f1b5b6194d2c54  paper.md
efb2ce50742d17a296e12e1dabcf6da31d93ee51517b5207c07989849f349afd  Main.lean
~~~

~~~lean
#print axioms LocalOmission.descend
#print axioms LocalOmission.reflect
#print axioms LocalOmission.localized
#print axioms LocalOmission.noShort
#print axioms LocalOmission.uncovered
#print axioms UnionOmission.defectAtLength
#print axioms UnionOmission.allAtBase
#print axioms UnionOmission.branchMember
#print axioms UnionOmission.branchIntersection
#print axioms UnionOmission.unionOnlyBranch
#print axioms UnionOmission.twoColors
#print axioms UnionOmission.vertexWitness
#print axioms UnionOmission.joinedSound
#print axioms UnionOmission.comparableBranch
#print axioms UnionOmission.comparableVertex
#print axioms UnionOmission.sameLength
#print axioms UnionOmission.terminalCommon
#print axioms UnionOmission.emptyProof
#print axioms UnionOmission.heightOne
#print axioms UnionOmission.oppositeLeaf
#print axioms UnionOmission.noCommonVertex
#print axioms PromiseOmission.defectAt
#print axioms PromiseOmission.eligibleTruth
#print axioms PromiseOmission.truthPromise
#print axioms PromiseOmission.shortWitnesses
#print axioms PromiseOmission.oneChild
#print axioms PromiseOmission.pointwiseCriterion
#print axioms PromiseOmission.noDefect
#print axioms PromiseOmission.eligibleWhenExact
#print axioms PromiseOmission.lengthCriterion
#print axioms PromiseOmission.existenceCriterion
#print axioms PromiseOmission.uniqueOmission
#print axioms RootOmission.reachableTruth
#print axioms RootOmission.rootDescent
#print axioms RootOmission.along
#print axioms RootOmission.rootMissing
#print axioms RootOmission.retainedCriterion
#print axioms RootOmission.allEdges
#print axioms RootOmission.preservingPairs
#print axioms RootOmission.fiveVertices
~~~
