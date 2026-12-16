# Negative certificates for separated selection

**Abstract.** A single rule selects nonconsecutive columns of a Boolean array. It must hit each of the first $r$ rows at least once whenever that row has infinitely many ones. We let a certificate for selecting column $t$ retain all ones of the input at no charge. If it also needs at most $k(t)$ zeros, then
$$
k(t) + k(t+1) \ge r
$$
for every sufficiently large $t$. Thus a uniform budget of $k$ zeros can serve at most $2k$ rows. The lower bound holds with unrestricted access to the array.

## 1. What must a certificate preserve?

Write $\mathbb N=\{0,1,\ldots\}$. A table $A\subseteq\mathbb N^2$ records the cells equal to one. A fixed rule $S$ maps every table to a set of columns. We require the following two properties for **all** tables.

* **Separation.** The set $S(A)$ contains no two consecutive integers.
* **Hitting.** For each $i<r$ with $A_i=\{t:(i,t)\in A\}$ infinite, some $t\in A_i$ belongs to $S(A)$.

When $t\in S(A)$, a negative certificate is a finite list $Z$ of cells outside $A$ such that
$$
 A\subseteq B,\quad Z\cap B=\varnothing\quad\Longrightarrow\quad t\in S(B).
$$
Here intersection uses the entries of the list. We count the length of the list, including repetitions. We require some such certificate of length at most $k(t)$ for each selection, where $k$ maps natural numbers to natural numbers. The certificate may depend on both $A$ and $t$.

For comparison, a certificate for a finite Boolean function fixes some input bits and forces the same output on every completion [Kothari, p. 5](https://eccc.weizmann.ac.il/report/2015/195/download/#page=5). Our rule has one output bit per column and we charge only for zeros when forcing a one. Requiring $A\subseteq B$ even lets the certificate retain infinitely many ones.

## 2. From individual rows to one pair of columns

**Lemma.** For each $i<r$, all sufficiently large columns $t$ can be hit on a table supported on row $i$ alone. More precisely, there exists such a table $A$ with $t\in A_i$ and $t\in S(A)$.

**Proof.** Let $D_i$ be the set of columns admitting such a table. If its complement were infinite, use that complement as row $i$ and leave all other rows empty. Hitting gives a selected column in the complement, while the table itself puts that column in $D_i$. This contradiction proves the lemma.

For finitely many rows we can take the maximum of the thresholds. In particular, for any sufficiently late pair of adjacent columns we may choose one witnessing table for each row at each endpoint. These tables can all be different. A single table might let one selection hit many rows at once.

## 3. Counting conflicts

**Theorem.** Under the stated assumptions there exists $N$ such that $r\le k(t)+k(t+1)$ for every $t\ge N$.

**Proof.** The case $r=0$ is immediate. Take the common threshold from the lemma. Fix $t$ at or above it. For each $i<r$ choose a table supported on row $i$ witnessing selection at $t$. In a certificate for that selection record just the row indices of its zeros, forming a list $L_i$. Similarly obtain $R_j$ for each row $j<r$ at $t+1$.

For each pair $(i,j)$, including $i=j$, we must have
$$
 j\in L_i \quad\text{or}\quad i\in R_j.
$$
Indeed, if both memberships fail, take the union of the two witnessing tables. The first certificate keeps all its ones. It loses none of its required zeros because the second table adds ones only in row $j$. The same reasoning applies to the second certificate. The rule would select both columns on the union, violating separation.

Each entry in a left list can account for at most one pair with that left index. The same holds on the right. Counting all ordered pairs gives
$$
 r^2\le \sum_{i<r}|L_i|+\sum_{j<r}|R_j|\le r\,k(t)+r\,k(t+1).
$$
Division by $r$ finishes the proof.

**Consequences.** With constant budget $k$ we have $r\le 2k$. For one rule required to hit every infinite row of every table, the adjacent sums must tend to infinity. This does not assert that both individual budgets tend to infinity.

The [uniform spacing criterion](https://github.com/yangjuns/lean-complexity-notes/blob/v1.9.0/hitting/paper.md) concerns the existence of admissible sets. Here the constraint is how a selection persists as the input changes. We do not establish sufficiency of the budget bound, a running-time lower bound, or a separation of complexity classes.

[Lean source](Main.lean) · [Statement and dependency audit](AUDIT.md) · AI-assisted research note, not peer reviewed.
