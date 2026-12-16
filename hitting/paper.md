# Uniform spacing for countably tall families

**Abstract.** Given countably many infinite sets of integers, can one admissible set meet each of them infinitely often? For hereditary families with finite character we give an equivalent condition that makes no reference to the input sets. There must be a single spacing rule under which *every* sufficiently late, sufficiently spaced set is admissible. This gives a criterion for simultaneous prefix budgets with any number of resources. We exhibit systems with growing slack in every coordinate that nevertheless impose an exact finite cap on the number of selections.

## 1. From individual choices to a uniform rule

Write $\mathbb N=\{0,1,\ldots\}$. A family $\mathcal F$ of subsets of $\mathbb N$ is hereditary if it is closed under subsets. We assume finite character in the following form. If $S\cap[0,k)$ belongs to $\mathcal F$ for every $k$, then $S$ belongs to $\mathcal F$.

Call $\mathcal F$ **countably tall** if for every sequence $(A_i)_{i\in\mathbb N}$ of infinite subsets of $\mathbb N$ there is one $S\in\mathcal F$ for which every $S\cap A_i$ is infinite. This is also called the $\omega$-hitting property. Finite sets in the family cannot witness it.

**Theorem 1** (`criterion`). Under the two assumptions above, $\mathcal F$ is countably tall if and only if there exist $b\in\mathbb N$ and a nondecreasing $g:\mathbb N\to\mathbb N$ with $g(x)\ge x$ such that $\mathcal F$ contains every set $S$ satisfying

$$
x\in S\ \Longrightarrow\ x\ge b,\qquad x,y\in S,\ x<y\ \Longrightarrow\ y>g(x).
$$

The same $b,g$ must work for every sequence of targets. The proof uses classical choice. It gives no computability bound on either the spacing rule or a sequence of selections.

**Proof.** Call a set $P$ good if the definition of countable tallness still holds when the witness $S$ must contain $P$. The empty set is good under our hypothesis. Every good set belongs to $\mathcal F$ by heredity, using the constant sequence of targets $\mathbb N$.

**Extension lemma** (`cofinite`). If $P$ is good, then $P\cup\{n\}$ is good for all sufficiently large $n$.

Indeed, suppose the set $D$ of exceptions were infinite. For each $n\in D$, choose a sequence of targets witnessing failure for $P\cup\{n\}$. Combine all these sequences into a single countable sequence and include $D$ itself as an additional target. Goodness gives a witness $S$ containing $P$. Pick $n\in S\cap D$. The same $S$ meets every target of the sequence chosen to defeat $P\cup\{n\}$, a contradiction.

Choose a threshold $f(P)$ from the lemma for each good $P$, and put $f(P)=0$ otherwise. Take $b=f(\varnothing)$. For each $x$, the finitely many possible histories $P\subseteq[0,x]$ have a common threshold. Let $g(x)$ majorize all their thresholds and $x$, taking running maxima to ensure monotonicity.

For any $S$ obeying the spacing rule, every finite initial segment of $S$ is good. The first selected point is at least $b$. If the last point selected so far is $x$, the entire history lies in $[0,x]$, and the next point exceeds $g(x)$. The extension lemma proves the induction step. By finite character, $S\in\mathcal F$.

Conversely, enumerate all pairs $(i,k)$ of natural numbers. At request $(i,k)$ choose a point in $A_i$ at least $b$ and $k$, and strictly larger than $g(x)$ if $x$ was the previous point. Such a point exists by unboundedness. The sequence increases and satisfies the spacing rule for every pair of its points. Its range meets each target arbitrarily far out. This proves the theorem.

**Corollary** (`intersection`). Two countably tall families satisfying the hypotheses have countably tall intersection. Take the larger starting threshold and the pointwise maximum of the two spacing functions. A single spaced selection then works for both families.

## 2. Prefix budgets and a finite obstruction

Let $J$ be a set of resources. With costs $c_j(n)$ and budgets $b_j(N)$ in $\mathbb N$, call $S$ admissible if for all $j\in J$ and $N\in\mathbb N$,

$$
\sum_{n\in S,\ n\le N}c_j(n)\le b_j(N).
$$

**Theorem 2** (`budgetCriterion`). One can meet every countable sequence of infinite targets under these simultaneous budgets exactly when a uniform spacing rule as in Theorem 1 suffices for admissibility. No monotonicity of budgets or common bound on costs is required.

**Proof.** Equivalently test the inequality on every list of distinct selected points at most $N$, since costs are nonnegative. This description is hereditary. Each test only involves the initial segment ending at $N$, so finite character holds. Apply Theorem 1.

**Example** (`exactSize`, `slack`, `obstruction`). Fix any integer $d\ge1$ and take $J=\mathbb N$. Put
$$
c_j(n)=j+1,\qquad b_j(N)=d(j+1)+N.
$$
At every point $n$ the slack $b_j(n)-c_j(n)$ is at least $n$, uniformly over all resources. Yet the admissible sets are exactly those of size at most $d$. Any $d$ points fit. For $d+1$ distinct points, take an upper bound $N$ on the points and inspect resource $j=N$. Their total cost is at least $(d+1)(N+1)$, exceeding $d(N+1)+N$. Consequently even the single target $\mathbb N$ cannot be met infinitely often. In this example the cost of a fixed point has no finite bound across resources.

## 3. Context and scope

[Brendle and Hrušák, p. 4](https://www.matmor.unam.mx/~michael/reprints_files/Brendle-Hrusak.pdf#page=4) use countable tallness and record its countable partition property. The extension lemma uses the same principle of combining countably many witness sequences. Cofinite branching also appears in [Miller's work on Hechler and Laver trees](https://arxiv.org/abs/1204.5198). Our proof extracts a bound indexed by the last selected integer by pooling all earlier finite histories. We make no claim of priority.

The [earlier lookahead note](https://github.com/yangjuns/lean-complexity-notes/blob/v1.6.0/preview/paper.md) starts from prescribed spacing and asks how far a selector must read. Here spacing is a conclusion about the admissible family. The argument supplies no polynomial-time verifier and proves no complexity class separation.

[Lean source](Main.lean) · [Statement and dependency audit](AUDIT.md) · AI-assisted research note, not peer reviewed.
