# Where short certificates fail

**Abstract.** Suppose a label marks the statements that have certificates within a fixed length bound. A true statement without the label can be traced down a ranked decomposition to a missing base case or a failure to combine two labelled children. What information about that failure survives a change of labels? For a finite union we give exact tests at a fixed decomposition and at its parent. A three-vertex example shows why a common omission can yield disjoint sets of failures. For a proposed negative certificate we characterize soundness both at a reported vertex and for the existence of a failure at a given length. We also give a condition under which a reachable failure certifies an omission at a specified root.

## 1. A test at one length

Let each vertex $x$ have a length $b(x)$ and a rank, both natural numbers, a truth value and a base flag. Write $x \to (y,z)$ for an allowed decomposition. Each child has the parent's length and strictly smaller rank. For each allowed pair, its parent is true exactly when both children are true. Every true vertex outside the base has at least one decomposition. A base vertex may also have decompositions.

A sound label $C$ marks only true vertices. It need not mark every true base. For example, given a sound relation $R$ on vertices and bit strings and any function $q$ from natural numbers to natural numbers, let
$$
C(x) \iff \exists p\, (|p| \le q(b(x)) \land R(x,p)).
$$
A **defect** is a true unlabelled base or a decomposition whose children are labelled and whose parent is unlabelled. We say a vertex has a defect if either case occurs there.

**Lemma 1.** A true unlabelled vertex of length $n$ exists if and only if a defect occurs at length $n$.

*Proof.* Choose a true unlabelled vertex of least rank at that length. If it is outside the base, take a decomposition. Both children are true and must be labelled by minimality. Conversely, a defect at a decomposition has a true parent by soundness and the truth rule. The base case is immediate.

Coverage matters. Take three true vertices $a,b,d$ of length two, with respective ranks zero, one and one. The only base is $a$, and the only decomposition is $d\to(a,a)$. Label $a$ and $d$. The omission at $b$ produces no defect.

## 2. A union can move the witness

Take a nonempty finite list of sound labels $C_i$. Write $S(x)$ for the participating indices that label $x$, and $U$ for the label that holds when $S(x)$ is nonempty.

**Theorem 2.** If $U$ has a defect at length $n$, there is a true vertex of that length missed by every participant. Each participant has a defect somewhere at length $n$. For a particular parent $x$ with a defect under $U$, the following finer tests hold.

* At a true base missed by $U$, every participant has a defect.
* At a specified defective decomposition $x\to(y,z)$, the participants with a defect on that decomposition are precisely $S(y)\cap S(z)$.
* At the vertex $x$, some participant has a defect if and only if $x$ is a true base or some decomposition of $x$ has a common index on its two children.

*Proof.* Apply Lemma 1 first to $U$ and then separately to each participant at the same length. At the given parent, $S(x)$ is empty. A particular label therefore fails to combine the two children exactly when it covers both. Taking the existence of a decomposition gives the vertex test, including the alternative of a base defect.

If the two child sets are comparable by inclusion on every decomposition of a true parent, a defect of $U$ on a decomposition always has a participating witness there. The parent is true by soundness. Both child sets are nonempty, so the smaller one gives a witness.

**Sharp example.** With two participants, a defect of the union on a decomposition without a defect of either participant there occurs exactly when the parent has colour $00$ and the children have colours $10$ and $01$ in either order. These are the only two disjoint nonempty subsets of a two-element set, up to order.

Take a true root $d$ with two true base leaves $a,b$ at a common length. Give $d$ just the decomposition $(a,b)$. One label marks only $a$ and the other only $b$. Each is realized by accepting the empty string just at its own leaf, for any bound $q$. Both miss $d$. The first has a defect only at $b$, the second only at $a$. Height one is minimal in edges. A true terminal vertex missed by both must be a base and is a common defect.

## 3. What does a negative certificate certify?

Fix the length $n$ throughout this section. Identify predicates with sets of vertices of that length. Write $T$ for the true set. Let $L$ consist of the true bases and the parents admitting a decomposition whose two children lie in $C$. Soundness and the truth rule give $L\subseteq T$. The set of defective vertices is $D=L\setminus C$.

Suppose that a second label $N$ offers negative evidence. The rule reports the vertices in $W=L\cap N$. We impose no initial disjointness condition.

**Theorem 3.** Every reported vertex is defective exactly when
$$
L\cap C\cap N=\varnothing.
$$
If only the implication from a nonempty report to the existence of some defect is required, the exact condition is
$$
C=T \quad\Longrightarrow\quad C\cap N=\varnothing.
$$
For equivalence of the two existence statements, one must additionally require that a nonempty $D$ gives a nonempty $W$.

*Proof.* The false reports at individual vertices form $L\cap C\cap N$. For the second test, Lemma 1 says that $D$ is empty exactly when $C=T$. In that case every true nonbase has a decomposition with two labelled children, so $L=T=C$. Thus a report on a defect-free length exists precisely when the two labels overlap there. The last assertion supplies the reverse implication.

A sufficient promise for exact reporting at each vertex is that $N$ agrees with the complement of $C$ on true vertices. This also applies when $N$ itself means existence of a bit string within another bound. For the decomposition case alone it suffices to have that promise on true parents admitting a decomposition with at least one labelled child. The test still checks **both** children. Their labels establish truth of the parent before the promise is used.

A promise limited to uniquely decomposable vertices can miss all defects. Give four labelled true base vertices $a_1,\ldots,a_4$ rank zero. A true vertex $u$ of rank one has precisely the decompositions $(a_1,a_2)$ and $(a_3,a_4)$. A true vertex $v$ of rank two has just $(u,a_1)$. Use one common length and label neither $u$ nor $v$. The negative label marking only $v$ is correct on every uniquely decomposable vertex. Yet $u$ has a defect and there is no report.

## 4. A specified root

Keep any subfamily of the decompositions that still supplies a whole pair of children for every true nonbase. Use both edges of every retained pair for reachability, and allow a path of length zero. Defects are measured in the original family.

**Proposition 4.** If a true root is unlabelled, a defect is reachable from it. For the converse it suffices that on each retained decomposition a labelled parent has two labelled children.

*Proof.* Among reachable unlabelled vertices choose one of least rank. Truth propagates down every edge. Unless the chosen vertex is a base, both children of a retained pair must be labelled. This gives a defect. Conversely, a labelled root propagates its label along each retained path, whereas a defective vertex is unlabelled.

The converse can fail without preservation. Take a labelled true root with one unlabelled child and a labelled base child. Give the unlabelled child two labelled base children. All five vertices are true and share one length. The unlabelled child is a reachable defect.

## 5. Scope

All statements concern abstract ranked decompositions. For the certificate label in Section 1, failure at a parent still requires rejection of **every** bit string within the bound. The results neither construct a general negative certificate nor force a defect for any particular verifier. They give no complexity-class separation.

For background on local consistency tests see [Pich, *Circuit lower bounds in bounded arithmetics*](https://doi.org/10.1016/j.apal.2014.08.004). Here the label can itself contain an existential quantifier over certificates. We make no priority claim for the elementary descent argument.

[Lean source](Main.lean) and [statement audit](AUDIT.md).
