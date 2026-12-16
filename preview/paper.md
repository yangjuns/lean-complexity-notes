# Exact lookahead for recurrent selection with spacing constraints

*Lean Complexity Notes · Research note · v1.6.0 · AI-assisted · Not peer reviewed*

## Abstract

A selector must repeatedly hit every infinite row of a binary array while leaving prescribed gaps between selected columns. We show that the visible prefix must eventually reach the end of each required gap. Finite rectangles suffice for the matching construction. Two rows suffice for the obstruction, even against selectors with access to infinitely many rows.

## 1. Information and requirements

Index rows and columns by the natural numbers starting at zero. Write $C_i$ for the support of row $i$ in the array $C$. Rows may be empty or repeated. Fix functions $H,G$ from the natural numbers to themselves. The horizon $H$ is nondecreasing and $H(n)\ge n$. We impose no monotonicity on $G$.

A selector is a single map $F$ from arrays to sets of columns. At column $n$, two arrays agreeing on all entries through column $H(n)$ must give the same decision about $n$. This condition allows access to infinitely many rows. The horizon is an absolute column index, inclusive.

For each array put $S=F(C)$. We require both of the following.

1. **Recurrence.** For every unbounded $C_i$, the intersection $S\cap C_i$ is unbounded.
2. **Eventual spacing.** There is a threshold $k$, allowed to depend on $C$, such that any two selected columns $k\le x<y$ satisfy $G(x)<y$.

**Theorem** (exactPreview). A selector meeting these requirements on every array exists if and only if

$$
\exists b\ \forall x\ge b,\qquad G(x)\le H(x).
$$

In the positive direction the same selector works for all such $G$. It satisfies $H(x)<y$ for all selected $x<y$, even before $b$, and its decision at $n$ depends only on entries with $i\le n$ and column at most $H(n)$. The converse will only use $H(n)\ge n$.

## 2. Why two rows suffice for the converse

Assume the set $B$ of columns with $H(x)<G(x)$ is unbounded. Fix a proposed selector $F$. We specify a table using the following equations, leaving all other rows empty.

$$
C_0=B,\qquad C_1=\{G(x)\mid x\in B\cap F(C)\}.
$$

To define the second row at $t$, consider only those $x\in B$ with $G(x)=t$. Each satisfies $x\le H(x)<t$. Any completions of columns strictly before $t$ agree on the decision at every such $x$. Filling the columns successively therefore gives a well-defined array for this $F$.

If recurrence holds then $B\cap S$ is unbounded. Its image under $G$ is unbounded because $G(x)>x$ on $B$. Recurrence in row 1 therefore supplies arbitrarily large selected $y=G(x)$ with $x\in B\cap S$.

Suppose spacing holds from $k$ onward. Choose such a $y$ above every value $G(u)$ with $u<k$. The resulting $x$ satisfies $k\le x<y$. Spacing would give $G(x)<y$, contradicting the choice of $y$. The finite image bound allows repeated values and downward jumps of $G$.

## 3. A selector that reserves future opportunities

Use one request per natural number $r$. Its row $i(r)$ is the first coordinate in the enumeration of all pairs by increasing coordinate sum, with the first coordinate decreasing within each sum. Thus the rows start with $0,1,0,2,1,0,\ldots$. We have $i(r)\le r$, and for every $i,k$ there is a request for $i$ with index at least $k$, supplied by the pair $(i,k)$.

At time $n$ a request is **visible** if its index is at most $n$, it has never been served, and its row has a point in $[n,H(n)]$. A time is **free** if every previously selected $x$ satisfies $H(x)<n$.

At a free time with at least one visible request, consider the least such request. Select $n$ and serve this request if its row contains $n$. Otherwise leave $n$ unselected, including at blocked times or when no request is visible. In particular, if the least visible request has only a future point in the window, a later request cannot take the current slot.

## 4. Why no unbounded row is lost

Selections satisfy the asserted spacing by the free-time test. The decision at $n$ uses only the stated finite rectangle. Indeed, the earlier service records agree for two arrays equal on that rectangle, by induction on time and monotonicity of $H$. The visibility tests and the current-column tests for indices through $n$ then agree as well.

We prove by induction on $r$ that after some time no request of index below $r$ is visible. This is immediate for $r=0$. Assume it holds from time $N$ onward. If the row of request $r$ is bounded, the request eventually disappears from view. If the row is unbounded, suppose the request is never served and take a point $m$ in its row with

$$
m>H(\max(N,r)).
$$

A selection at $t<m$ that blocks $m$ would have $H(t)\ge m$. Monotonicity gives $t>\max(N,r)$. Request $r$ is visible at $t$ because of $m$, and all earlier requests are out of view. Any selection at $t$ would therefore serve $r$, a contradiction. Thus $m$ is free. At $m$ the same request has priority and contains the current point, so it is served after all. A served request never returns to view. This completes the induction.

Given an unbounded row $i$ and threshold $k$, its request indexed by the pair $(i,k)$ is served at a time at least its index, hence at least $k$. This proves recurrence. The inequality $G(x)\le H(x)$ beyond $b$ gives the required spacing with $k=b$ for every array.

## 5. Context and scope

Delay games also ask how much future input is needed for a winning strategy. For background see [Holtmann, Kaiser and Thomas](https://arxiv.org/abs/1209.0800) on regular games and [Zimmermann](https://arxiv.org/abs/1509.07495) on unbounded lookahead. Here a column can contain an arbitrary subset of countably many rows. We prescribe the horizon itself and characterize feasibility for this particular recurrence and spacing condition.

The [Lean source](Main.lean) and [audit](AUDIT.md) cover the theorem above. They give no running-time bound, finite-state realization or complexity-class separation. We make no claim of priority.
