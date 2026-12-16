# Audit of Recurrent selection with nested read masks and directed conflicts

The target of this v1.7.0 note is `Masked.exactMask` in [Main.lean](Main.lean). The [paper](paper.md) and the proof were checked separately. Lean 4.19.0 reported only its implicit `Init` dependency. A single-threaded build in an empty directory treated warnings as errors. A separate checker imported the compiled module and confirmed that each of the 15 declarations listed below is a theorem from that module.

## Statement correspondence

- **Section 1.** `Preview.Table` takes a row and then a column, both natural numbers starting at zero. For the tables `W` and `E`, the first argument is the decision time. `LocallyFinite` gives each set its own finite upper bound. `HasPast` includes the current column. `Nested` states inclusion for every pair of ordered times, equivalently successive inclusions as in the paper. `Forward` requires every conflict to point strictly to the right.
- **Quantifiers.** `Feasible` chooses one selector before quantifying over arrays. `ReadsMask` requires agreement in all rows on the specified columns. `Hits` uses `Often` for both the row and its selected points. `SafeTail` allows a cutoff chosen for the array and includes the cutoff as a possible left endpoint. `Covered` gives one bound for all later decisions, independent of the array. `exactMask` proves the equivalence under the five stated hypotheses.
- **Section 2.** `necessary` uses finiteness of the masks and forward conflicts. It takes each new left endpoint beyond the previous right endpoint and an upper bound on the previous mask. The current missing column need only be outside that mask. In the proof, `input` leaves every row after row one empty. The auxiliary trace is indexed by pairs. `hidden` ensures that a visible entry of row one uses an earlier trace bit, so `fixed` justifies the assignment. A hit in row one at or beyond $x_k$ forces a selected conflict whose left endpoint is at least $k$.
- **Section 3.** `visit` and `row` enumerate requests. `visible` enforces the coverage threshold, release time, absence of an earlier assignment and a true entry in the current column or an outgoing conflict. `step` requires a true entry now, no smaller visible request and no earlier assignment blocking the column. Thus a smaller request visible only in the future still takes priority. `localStep` compares individual decisions and `serviceRule` gives the recursion. In `reads`, nesting and coverage make each earlier test available in the current mask.
- **Section 4.** `earlyBound` bounds the union of finitely many earlier conflict sets. `serveOne` raises the priority threshold to include both the coverage bound and the request index. An earlier selection blocking the chosen distant point would have served the request. `priority` treats unbounded rows by service and bounded rows by forwardness. `recurrent` uses the request for $(i,k)$ and both coordinate bounds. `sufficient` uses the resulting selector with conflict cutoff zero, since it selects nothing before coverage begins.
- **Section 5.** The result concerns dependence on array entries. It gives no computability or time bound and no complexity-class separation. This audit makes no priority claim. The note has not undergone journal or conference peer review.

## Source and theorem dependencies

The five `Preview` lemmas and their definitions are reproduced from the [v1.6.0 prefix proof](https://github.com/yangjuns/lean-complexity-notes/blob/v1.6.0/preview/Main.lean). They supply the causal trace and the enumeration. The mask proof addresses missing columns inside the visible range and individual forward conflict sets. It does not invoke the prefix criterion. All proof terms are compiled in this note.

The table lists the direct references to other named theorems in this source. Definitions and Lean library lemmas are omitted from this table. Names without a namespace in the right column belong to `Masked`.

| Theorem | Named theorem dependencies |
| --- | --- |
| `Preview.builtPrefix` | None |
| `Preview.fixed` | `Preview.builtPrefix` |
| `Preview.along` | None |
| `Preview.visits` | `Preview.along` |
| `Preview.coordinates` | None |
| `Masked.necessary` | `Preview.fixed` |
| `Masked.localStep` | `Preview.coordinates` |
| `Masked.serviceRule` | `Preview.fixed`, `localStep` |
| `Masked.reads` | `serviceRule`, `localStep` |
| `Masked.earlyBound` | None |
| `Masked.serveOne` | `earlyBound`, `serviceRule` |
| `Masked.priority` | `serveOne` |
| `Masked.recurrent` | `Preview.visits`, `Preview.coordinates`, `priority`, `serveOne`, `serviceRule` |
| `Masked.sufficient` | `reads`, `recurrent`, `serviceRule` |
| `Masked.exactMask` | `necessary`, `sufficient` |

## Files and axiom checks

Run `sha256sum -c SHA256SUMS` and `python3 verify.py --jobs 1` at the collection root to check the archived files and rebuild the collection.

```text
70716a7e6295f539dca85176122d91367c9a3f86d377a1c3f01b04b7d50659c4  Main.lean
651ff216e36a8929143314321d1f509e4d14b4427ab4974822705d02769dce03  paper.md
```

Lean reported exactly `propext` and `Quot.sound` for `Preview.along`, `Preview.visits` and `Masked.earlyBound`. Each of the other twelve theorems used exactly `propext`, `Classical.choice` and `Quot.sound`.

```lean
#print axioms Preview.builtPrefix
#print axioms Preview.fixed
#print axioms Preview.along
#print axioms Preview.visits
#print axioms Preview.coordinates
#print axioms Masked.necessary
#print axioms Masked.localStep
#print axioms Masked.serviceRule
#print axioms Masked.reads
#print axioms Masked.earlyBound
#print axioms Masked.serveOne
#print axioms Masked.priority
#print axioms Masked.recurrent
#print axioms Masked.sufficient
#print axioms Masked.exactMask
```
