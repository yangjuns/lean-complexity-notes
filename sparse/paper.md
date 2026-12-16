# Sparse diagonal selection under a prefix budget

*Lean Complexity Notes · Research note · v1.8.0 · AI-assisted · Not peer reviewed*

## Abstract

Can a sparse set of columns hit every unbounded row of a predicate array arbitrarily far out? We give a sufficient condition on a schedule of requests. One schedule selects at most $\lfloor\log_2 N\rfloor$ columns through each positive $N$. Its decision at a column depends on a finite rectangle of the array. Under a separate reliability hypothesis, the selected set differs from every row of a second array.

**Context.** [Post’s simple sets](https://doi.org/10.1090/S0002-9904-1944-08111-1) provide a classical setting for meeting every infinite computably enumerable set. Here the input is a predicate array. The rule may inspect both positive and negative entries in a finite rectangle. An enumeration of positive entries alone does not supply those answers. Our formal results concern the prefix budget, the information used at each decision, and the precise reliability hypothesis.

## 1. A theorem for arbitrary schedules

Rows, columns and requests are indexed by natural numbers starting at zero. Write $C_i$ for the set of columns where row $i$ of an array $C$ is true. A set is **unbounded** if for every $k$ it contains some $n\ge k$. A set $P$ **fits** a budget $b$ if for every $N$ the closed prefix $0,\ldots,N$ contains at most $b(N)$ members of $P$.

Request $s$ asks for the first member of $C_{r(s)}$ at or above a threshold $t(s)$. If there is no such member, the request contributes nothing. A column $n$ belongs to the selected set $S$ exactly when some $s<b(n)$ satisfies

$$
t(s)\le n,\qquad n\in C_{r(s)},\qquad
m\notin C_{r(s)}\ \text{ for every }t(s)\le m<n.
$$

Several requests may select the same column. It counts once.

**Theorem 1.** Let $r,t,b$ be functions from the natural numbers to the natural numbers. Consider two conditions on the schedule.

1. For every $N,s$, if $t(s)\le N$ then $s<b(N)$.
2. For every $i,k$, some request $s$ has $r(s)=i$ and $t(s)\ge k$.

The first condition alone implies that $S$ fits $b$. Under both conditions, for every unbounded row $C_i$ and every $k$, some $n\ge k$ belongs to both $C_i$ and $S$.

**Proof of the budget bound.** Fix $N$ and list any distinct selected columns through $N$. Each column $n$ on the list has a witnessing request $s$ with $t(s)\le n\le N$. By condition 1, all these witnesses come from the same list of $b(N)$ request indices starting at zero. This step needs no monotonicity of $b$.

A request cannot witness two distinct columns. The earlier column would violate the first occurrence condition at the later one. Take a witness for the first column on the list and erase it from the list of requests. Every remaining column still has a witness. Induction on the list of columns now bounds its length by $b(N)$.

**Proof of repeated hits.** Fix an unbounded $C_i$ and a lower bound $k$. Condition 2 supplies a request for $i$ with $t(s)\ge k$. There is a point of $C_i$ at or above $t(s)$. Taking the least such point $n$ gives $n\ge k$. Condition 1 applied at $n$ gives $s<b(n)$, so this very request witnesses $n\in S$.

## 2. When the selected set differs from every row

Let $A$ be a second predicate array. Call $C$ **reliable** for $A$ under $b$ if, for each $i$ such that $A_i$ fits $b$, the row $C_i$ is unbounded and there exists a cutoff $k$ such that

$$
n\ge k\ \text{ and }\ n\in C_i\quad\Longrightarrow\quad n\notin A_i.
$$

The cutoff may depend on $i$. The hypothesis imposes no condition on rows whose sets $A_i$ exceed the budget.

**Theorem 2.** Under both schedule conditions and reliability, no row of $A$ equals $S$.

**Proof.** Suppose $A_i=S$. By Theorem 1, this particular $A_i$ fits $b$. Reliability now gives an unbounded $C_i$ and a cutoff $k$. The repeated hit in Theorem 1 gives $n\ge k$ in both $C_i$ and $S$. Equality puts $n$ in $A_i$, contradicting the cutoff condition.

## 3. A logarithmic budget on closed prefixes

Let $L$ be Lean's `Nat.log2`, with $L(0)=0$ and $L(N)=\lfloor\log_2 N\rfloor$ for $N>0$. Set $b=L$ and $t(s)=2^{s+1}$. To choose $r(s)$ we reuse the [pair enumeration from v1.5.0](https://github.com/yangjuns/lean-complexity-notes/blob/v1.5.0/diagonal/Main.lean).

Start at $(0,0)$. After $(a+1,d)$ visit $(a,d+1)$, and after $(0,d)$ visit $(d+1,0)$. Take $r(s)$ to be the first coordinate of pair number $s$. Starting at $(a+d,0)$, the first rule reaches $(a,d)$. Each diagonal ends at $(0,d)$ for its sum $d$, so the second rule starts the next diagonal. Thus every pair occurs. Induction on $s$ using the two rules shows that each coordinate is at most $s$.

**Theorem 3.** This schedule satisfies both conditions of Theorem 1. Hence $S$ has at most $L(N)$ members in $0,\ldots,N$ for every $N$, and hits every unbounded $C_i$ arbitrarily far out. If $C$ is reliable for $A$ under $L$, then $S$ differs from every $A_i$.

**Proof.** If $2^{s+1}\le N$, then $N>0$ and $s+1\le L(N)$, giving condition 1. For condition 2, take an index $s$ where the pair is $(i,k)$. Then $r(s)=i$ and $k\le s<2^{s+1}$. Apply Theorems 1 and 2. In particular, the budget is zero at both $N=0$ and $N=1$.

## 4. Finite dependence

**Theorem 4.** For the logarithmic schedule, two arrays $C,D$ give the same decision at $n$ whenever they agree at every entry $(i,m)$ with

$$
i<L(n),\qquad m\le n.
$$

**Proof.** A request $s$ witnessing selection at $n$ in $C$ has $r(s)\le s<L(n)$. Agreement transfers the true entry at $n$ and all the false entries at $t(s)\le m<n$ in this row. The same request therefore witnesses selection in $D$. Interchanging the arrays proves the converse.

The budget, repeated hits and finite dependence hold for every $C$. Only the diagonal conclusion uses reliability. The [Lean proof](Main.lean) and [statement audit](AUDIT.md) concern predicate arrays. They give no construction of a reliable verifier, no running time bound and no complexity class separation. We make no priority claim.
