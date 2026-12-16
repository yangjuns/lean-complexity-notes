# 本所成果 · Discrete mathematics and Boolean complexity in Lean

本所公开的 13 篇研究短文和 1 篇预印本收录在这里。预读论文的推广附在同一条目中。点击题目阅读英文正文，或按篇查看 Lean 证明和核验说明。

| 研究题目 · Paper | Lean 4.19.0 | 核验说明 · Audit |
| --- | --- | --- |
| [短证书的局部缺陷与见证条件](omission/paper.md) · Where short certificates fail · [PDF](omission/paper.pdf) | [LocalOmission, UnionOmission,<br>PromiseOmission, RootOmission](omission/Main.lean) | [同长分解与见证范围](omission/AUDIT.md) |
| [无相邻选点的负证书下界](negative/paper.md) · Negative certificates for separated selection · [PDF](negative/paper.pdf) | [NegativeCells](negative/Main.lean) | [假格证书与相邻列下界](negative/AUDIT.md) |
| [可数反复命中族的统一间距判据](hitting/paper.md) · Uniform spacing for countably tall families · [PDF](hitting/paper.pdf) | [UniformSpacing](hitting/Main.lean) | [有限特征与统一间距](hitting/AUDIT.md) |
| [前缀预算下的稀疏对角选择](sparse/paper.md) · Sparse diagonal selection under a prefix budget · [PDF](sparse/paper.pdf) | [SparseWitness](sparse/Main.lean) | [前缀、读取与可靠性](sparse/AUDIT.md) |
| [反复命中与间距约束的精确预读界](preview/paper.md) · Exact lookahead for recurrent selection with spacing constraints · [PDF](preview/paper.pdf)<br>扩展 · [嵌套可读列集与有向冲突下的反复命中](masks/paper.md) · Recurrent selection with nested read masks and directed conflicts · [PDF](masks/paper.pdf) | [Preview](preview/Main.lean)<br>扩展 · [Masked](masks/Main.lean) | [时间顺序与量词](preview/AUDIT.md)<br>扩展 · [可读范围与量词](masks/AUDIT.md) |
| [可数谓词阵列中的稳健对角选择](diagonal/paper.md) · Robust diagonal selection in countable predicate arrays · [PDF](diagonal/paper.pdf) | [DiagonalSelection](diagonal/Main.lean) | [扩张判据与删边边界](diagonal/AUDIT.md) |
| [仿射证书的加权误差界](affine/paper.md) · A weighted error bound for affine certificates of binary orthogonality | [AffineError](affine/Main.lean) | [定义、误判与重数](affine/AUDIT.md) |
| [按揭示变量数计算赋值与掩码对](reveal/paper.md) · Counting satisfying assignments with a prescribed number of reveals in an ordered CNF | [ProjectionDecode](reveal/Main.lean) | [编码与计数](reveal/AUDIT.md) |
| [三维匹配的两种证书为何仍不够？](matching/paper.md) · Three quarters of a perfect matching in connected linear cubic tripartite hypergraphs · [PDF](matching/paper.pdf) | [Matching](matching/Main.lean) | [构造与匹配数](matching/AUDIT.md) |
| [多大的模数能拒绝无解的平分问题？](subset/paper.md) · A sharp bound on the first rejecting modulus for number partitioning · [PDF](subset/paper.pdf) | [SubsetResidues and DenseResidues](subset/Main.lean) | [上界与两族构造](subset/AUDIT.md) |
| [模二内积为零需要多少条子句？](projection/paper.md) · Exact clause cost of binary inner-product orthogonality | [Projection](projection/Main.lean) | [定义与上下界](projection/AUDIT.md) |
| [什么时候可以提前列好问题？](width/paper.md) · Five test inputs for adaptive width reduction in signed CNF | [GuardCover](width/Main.lean) | [相容条件与适用范围](width/AUDIT.md) |
| [不同赋值会留下多少种函数？](sat/paper.md) · Exact residual counts for disjoint not-all-equal triples | [Residuals](sat/Main.lean) | [切分与计数](sat/AUDIT.md) |
| [深度四查询树预印本（PDF）](depth-four/paper.pdf) · Four adaptive queries versus eleven fixed variables in width-five CNF | [WidthFive](depth-four/Main.lean) | [命题核对](depth-four/Audit.lean) · [复验指南](depth-four/README.md) |

These thirteen research notes and one preprint are AI-assisted and have not been peer reviewed.
The read mask extension accompanies the lookahead note and shares its entry.
They study short certificates, countable selection, combinatorial optimization, modular tests, Boolean representations and query models. We make no claim of priority or resolution of P versus NP.

## Results and scope

- **Short certificates.** Suppose every true nonbase decomposes, each decomposition preserves length and decreases rank, and a parent is true exactly when both children are true. At any fixed length, a sound label misses a true vertex exactly when it misses a true base or fails to combine two labelled children. If a finite union has a defect, each participant has one at that length, possibly at different vertices. The note gives separate criteria for when a report guarantees a defect at the reported vertex and when it guarantees one somewhere at that length.
- **Negative certificates.** Suppose a fixed rule selects nonadjacent columns on every Boolean table, hitting each unbounded row among the first `r` at least once. For each selected column `t`, assume one can mark at most `k(t)` false cells so that the rule still selects `t` on every table preserving those values and all original true cells. Then `k(t) + k(t+1) ≥ r` for all sufficiently large `t`. A constant bound requires `2k ≥ r`. For one rule serving all rows, the adjacent sums must tend to infinity. Divergence alone does not guarantee a rule even for two rows, as shown by the budget `k(2m) = 0`, `k(2m+1) = m+1`.
- **Uniform spacing.** A family of sets of natural numbers is countably tall if, for every sequence of unbounded sets, some member of the family meets every set in the sequence arbitrarily far out. For a hereditary family of finite character, this is equivalent to the existence of a cutoff `b` and a nondecreasing function `g` with `g(n) ≥ n` such that the family contains every subset of `[b, ∞)` satisfying `g(x) < y` for all its elements `x < y`. Prefix budgets motivate this criterion.
- **Sparse selection.** A rule meeting each unbounded row arbitrarily late uses at most ⌊log₂ N⌋ columns through each positive N. To differ from every row of a second array, it suffices to have eventual reliability on rows that fit the budget.
- **Read masks.** With nested finite read sets containing the past and present, a single selector can hit every unbounded row recurrently while eventually avoiding finite forward conflict sets exactly when all sufficiently late decisions can see their entire conflict sets.
- **Lookahead.** A selector can meet every unbounded row arbitrarily late with prescribed eventual spacing exactly when the visible horizon eventually covers the prescribed exclusion intervals. Two rows suffice to witness failure.
- **Diagonal selection.** Under prefix replacement, a cover by disagreements implies a recurrent choice even after finitely many deletions per row preserving inhabited columns. Deleting at most one entry per column can destroy all covers. The note also characterizes extensions from arbitrary prescribed sets of columns.
- **Affine certificates.** With a fixed subspace for each certificate, the weighted error of a list for binary orthogonality is bounded below in terms of the dimension and list length. Only multiplicity on negative pairs needs a cap.
- **Ordered CNF.** For a fixed list on n bits of width at most w with (12w + 1)t ≤ n, at most a fraction 3⁻ˢ of all assignment and weight-t mask pairs both satisfy the formula and reveal exactly s bits.
- **Three-dimensional matching.** For every positive m, a connected linear 3-partite 3-uniform hypergraph with degree three and 4m vertices per part has maximum matching size exactly 3m in our construction. It has both strictly positive fractional and signed integer solutions to the perfect matching equations.
- **Number partitioning.** For nonnegative integers summing to 2T, each strictly below T, infeasibility implies rejection by some modulus strictly between T/2 and T. The first rejection can occur at T − 1 for arbitrarily large T even with distinct positive entries.
- **Clause cost.** On the original bits, binary inner-product orthogonality needs exactly (3ⁿ − 1)/2 clauses even with a free affine side condition.
- **Adaptive queries.** For a positive height budget h, a cover by N test rows gives a fixed list of at most 1 + N(h − 1) queries. Under the signed four-column compatibility condition the bound is 5h − 4.
- **Residual functions.** For disjoint not-all-equal triples, a cut with r triples read once and s read twice leaves 2ʳ3ˢ distinct live functions. An additional false function occurs exactly when a triple is fully read.
- **Depth four.** For CNF of width at most five with distinct variables in each clause, if four adaptive queries always suffice to reduce every clause to width at most two by restriction, eleven fixed variables suffice. One formula requires all eleven and has minimum adaptive height four.

## 复验全部成果 · Verify the fourteen papers and the read mask extension

Use Linux with Python 3.10 or later and Lean 4.19.0 on PATH. Run both commands from the collection root.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
```

The checks rebuild each proof in an empty directory with warnings treated as errors.
The named theorems use only Lean's standard axioms from the set `propext`, `Classical.choice` and `Quot.sound`.
Each audit separately reviews the correspondence between the paper and the formal statements. Use `python3 verify.py --jobs 1` for serial builds. The default is up to four concurrent jobs. The verifier discovers new note directories containing `Main.lean`, `paper.md` and `AUDIT.md`. Include the output of `sha256sum Main.lean paper.md` and one fully qualified `#print axioms` command per audited target in the audit. Run the verifier tests with `python3 -B -m unittest test_verify`.

To compare the ten PDFs byte for byte, install `typst==0.15.2` and `pypandoc-binary==1.17` for Python (Pandoc 3.9). Run `python3 render.py` for the nine PDFs typeset from audited Markdown, including the read mask extension. Run `python3 depth-four/check_release.py` for the preprint.

## Citing a note

Please cite the title, the collection *Lean Complexity Notes*, the release tag and the permanent link to the individual note. Each entry in the [BibTeX file](references.bib) identifies one of the recent notes. The repository account identifies the publisher. No individual authorship is inferred.

## 版本 · Versions

[Collection v1.11.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.11.0) adds *Where short certificates fail*. The thirteen earlier papers and proofs are unchanged.

[Collection v1.10.1](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.10.1) revises the negative certificates note with a two-row counterexample to the converse of the adjacent-sum bound. The other twelve papers and proofs are unchanged.

[Collection v1.10.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.10.0) adds the lower bound on negative certificates for separated selection. The twelve earlier papers and proofs are unchanged.

[Collection v1.9.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.9.0) adds the uniform spacing criterion for countably tall families. The eleven earlier papers and proofs are unchanged.

[Collection v1.8.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.8.0) adds sparse diagonal selection under a prefix budget. The ten earlier papers and proofs are unchanged.

[Collection v1.7.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.7.0) extends the prefix model to read masks with gaps and finite sets of forward conflicts. The ten earlier papers and proofs are unchanged.

[Collection v1.6.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.6.0) adds the exact lookahead criterion. The nine earlier papers and proofs are unchanged.

[Collection v1.5.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.5.0) adds the diagonal selection note. The eight earlier papers and proofs are unchanged.

[Collection v1.4.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.4.0) adds the weighted error bound for affine certificates. The seven earlier papers and proofs are unchanged.

[Collection v1.3.1](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.3.1) extends the same note to tail counts with multiple possible witness formulas. The other six contributions are unchanged.

[Collection v1.3.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.3.0) adds the ordered CNF counting note with a Lean proof and audit.

[Collection v1.2.0](https://github.com/yangjuns/lean-complexity-notes/releases/tag/v1.2.0) adds two research notes on matching and number partitioning. The four earlier manuscripts and proofs are unchanged.

Collection v1.1.0 brings together the [three notes at v1.0.0](https://github.com/yangjuns/lean-complexity-notes/tree/v1.0.0) and the [original preprint at v1.0.0](https://github.com/yangjuns/lean-width-five/tree/v1.0.0).
The papers, proofs and audits are unchanged. For the preprint's stand-alone instructions, use `depth-four/` as the working directory.
