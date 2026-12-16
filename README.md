# 本所成果 · Boolean complexity in Lean

本所公开的 3 篇研究短文和 1 篇预印本收录在这里。点击题目阅读英文正文，或按篇查看 Lean 证明和核验说明。

| 研究题目 · Paper | Lean 4.19.0 | 核验说明 · Audit |
| --- | --- | --- |
| [模二内积为零需要多少条子句？](projection/paper.md) · Exact clause cost of binary inner-product orthogonality | [Projection](projection/Main.lean) | [定义与上下界](projection/AUDIT.md) |
| [什么时候可以提前列好问题？](width/paper.md) · Five test inputs for adaptive width reduction in signed CNF | [GuardCover](width/Main.lean) | [相容条件与适用范围](width/AUDIT.md) |
| [不同赋值会留下多少种函数？](sat/paper.md) · Exact residual counts for disjoint not-all-equal triples | [Residuals](sat/Main.lean) | [切分与计数](sat/AUDIT.md) |
| [深度四查询树预印本（PDF）](depth-four/paper.pdf) · Four adaptive queries versus eleven fixed variables in width-five CNF | [WidthFive](depth-four/Main.lean) | [命题核对](depth-four/Audit.lean) · [复验指南](depth-four/README.md) |

These three research notes and one preprint are AI-assisted and have not been peer reviewed.
They study restricted Boolean representations and query models. We make no claim of priority or resolution of P versus NP.

## Results and scope

- **Clause cost.** On the original bits, binary inner-product orthogonality needs exactly (3ⁿ − 1)/2 clauses even with a free affine side condition.
- **Adaptive queries.** For a positive height budget h, a cover by N test rows gives a fixed list of at most 1 + N(h − 1) queries. Under the signed four-column compatibility condition the bound is 5h − 4.
- **Residual functions.** For disjoint not-all-equal triples, a cut with r triples read once and s read twice leaves 2ʳ3ˢ distinct live functions. An additional false function occurs exactly when a triple is fully read.
- **Depth four.** For CNF of width at most five with distinct variables in each clause, if four adaptive queries always suffice to reduce every clause to width at most two by restriction, eleven fixed variables suffice. One formula requires all eleven and has minimum adaptive height four.

## 复验全部成果 · Verify all four proofs

Use Linux with Python 3.10 or later and Lean 4.19.0 on PATH. Run both commands from the collection root.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
```

The checks rebuild each proof in an empty directory with warnings treated as errors.
The named theorems use only Lean's standard axioms from the set `propext`, `Classical.choice` and `Quot.sound`.
The audits document how the statements correspond to the papers. To also rebuild and compare the PDF byte for byte, install `typst==0.15.2` for Python and run `python3 depth-four/check_release.py`.

## 版本 · Versions

Collection v1.1.0 brings together the [three notes at v1.0.0](https://github.com/yangjuns/lean-complexity-notes/tree/v1.0.0) and the [original preprint at v1.0.0](https://github.com/yangjuns/lean-width-five/tree/v1.0.0).
The papers, proofs and audits are unchanged. For the preprint's stand-alone instructions, use `depth-four/` as the working directory.
