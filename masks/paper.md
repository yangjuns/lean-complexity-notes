# Recurrent selection with nested read masks and directed conflicts

*Lean Complexity Notes · Research note · v1.7.0 · AI-assisted · Not peer reviewed*

## Abstract

A selector must hit every infinite row of a binary array infinitely often while avoiding conflicts between selected columns. The columns it may inspect form a growing family of finite sets. We prove that eventual conflict avoidance is possible exactly when every sufficiently late decision can see all its future conflicts. If coverage fails at arbitrarily late times, two rows suffice to force conflicts beyond every cutoff.

## 1. Which columns must be visible?

Rows and columns are indexed by the natural numbers starting at zero. Write $C_i$ for the set of true columns of row $i$ in an array $C$. Fix two families of finite sets.

* The **read mask** $W(n)$ contains $0,\ldots,n$, and $W(n)\subseteq W(n+1)$.
* The **conflict set** $E(x)$ contains only columns strictly greater than $x$. Selecting both $x$ and any $y\in E(x)$ creates a conflict.

The [prefix result in v1.6.0](https://github.com/yangjuns/lean-complexity-notes/blob/v1.6.0/preview/paper.md) used a readable prefix through $H(n)$ and excluded the interval $x<y\le G(x)$ after a selection at $x$. Here both the visible future columns and the conflict sets may have gaps.

A selector is a single map $F$ from arrays to sets of columns. Two arrays agreeing in all rows on the columns of $W(n)$ must give the same decision about selecting $n$. For every array $C$, put $S=F(C)$ and require the following.

1. For every unbounded row $C_i$ and every $k$, some $n\ge k$ belongs to both $C_i$ and $S$.
2. There is a cutoff $k$, possibly depending on $C$, such that for every selected $x\ge k$ no member of $E(x)$ is selected.

**Theorem** (Masked.exactMask). Such a selector exists if and only if

$$
\exists b\ \forall x\ge b,\qquad E(x)\subseteq W(x).
$$

The bound $b$ is independent of the array.

## 2. Missing columns and the two-row obstruction

Suppose that arbitrarily large $x$ have a conflict outside $W(x)$. Fix a selector respecting the read masks and satisfying recurrence. We construct a single array on which conflicts occur with arbitrarily large left endpoints.

Choose pairs $x_i,y_i$ in succession with $y_i\in E(x_i)$ and $y_i\notin W(x_i)$. Each mask is finite, so we can take $x_{i+1}$ greater than $y_i$ and every member of $W(x_i)$. This gives

$$
x_i<y_i<x_{i+1},\qquad y_j\notin W(x_i)\quad\text{for every }j\ge i.
$$

The second condition prevents circular dependence. The current $y_i$ may lie below the largest visible column. All later $y_j$ lie beyond it.

Set row zero to be true exactly at the $x_i$. Leave row one unspecified at the $y_i$ and false elsewhere. All further rows are empty. At stage $i$, provisionally fill the unspecified entries with false and set the entry at $y_i$ in row one to the selector's decision at $x_i$. This assignment and all later assignments leave that decision unchanged. Thus in the completed array, row one is true at $y_i$ exactly when $x_i$ is selected.

Recurrence in row zero forces infinitely many $x_i$ to be selected. Hence row one is infinite. Given any cutoff $k$, recurrence in row one supplies a selected true column $y_i\ge x_k$. Since $y_j<x_k$ whenever $j<k$, we have $i\ge k$. The corresponding $x_i$ is selected and satisfies $x_i\ge i\ge k$. This pair violates the proposed cutoff.

## 3. Assigning columns to requests

Assume the stated coverage condition and fix a witness $b$. Select nothing before $b$. Use the request enumeration from the prefix construction. List pairs of natural numbers by increasing sum, decreasing the first coordinate within each sum. Request $r$, numbered from zero, asks for a point in the row given by the first coordinate of its pair. Each coordinate is at most $r$. In particular, the pair $(i,k)$ gives a request for row $i$ with index at least $k$.

At time $n\ge b$, request $r$ is **visible** if $r\le n$, it has received no assignment, and its row is true at $n$ or at some column of $E(n)$. An earlier selection $x$ blocks $n$ if $n\in E(x)$.

If $n$ is blocked or no request is visible, skip $n$. Otherwise take the least visible request. If its row is true at $n$, select $n$ and assign it to that request alone. If its row is false at $n$, skip $n$ even if a later request could use it. A request is completed only by an assignment to it, even when other selected columns hit the same row.

All current tests of the array use columns in $W(n)$ by coverage and the inclusion of $n$. Earlier assignments agree for any two arrays agreeing on $W(n)$, by induction and nesting of the masks. This gives the required dependence on the visible entries. The blocking rule prevents conflicts.

## 4. Why every infinite row is hit repeatedly

We show by induction on $r$ that eventually all requests of index below $r$ are invisible. For $r=0$ there are no such requests. For the induction step, choose $N\ge\max(b,r)$ from which all smaller requests are invisible. If the row of request $r$ is bounded, the request disappears once all its points are past because conflicts point strictly forward. A request that receives an assignment also disappears.

Suppose instead that the row is unbounded and $r$ never receives an assignment. Choose a point $m\ge N$ of the row outside all sets $E(t)$ for $t<N$. These finitely many sets have finite union.

If a selected $t<m$ blocked $m$, then $t\ge N$. At time $t$, request $r$ was visible because $m\in E(t)$. All smaller requests were invisible. A selection at $t$ would therefore have been assigned to $r$, a contradiction. Thus $m$ is unblocked. At $m$ the same request has priority and its row is true, so it receives an assignment. This completes the induction.

For every unbounded row $C_i$ and every $k$, the request for $(i,k)$ receives a selected column at least as large as its index, hence at least $k$. This proves recurrence.

## 5. Scope

The [Lean proof](Main.lean) and [audit](AUDIT.md) concern dependence on the specified array entries. No computability or time bound is assumed for the masks or the selector. The result gives no complexity-class separation. We make no claim of priority.
