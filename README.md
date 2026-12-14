# DEPP (Jiang, Balaban, Zhu, Mirarab 2023), in Lean

A Lean 4 formalization of Yueyu Jiang, Metin Balaban, Qiyun Zhu and Siavash Mirarab (2023), "DEPP:
Deep Learning Enables Extending Species Trees using Single Genes", *Systematic Biology* 72(1):17–34,
[doi:10.1093/sysbio/syac031](https://doi.org/10.1093/sysbio/syac031).

DEPP places new sequences on a species tree by learning an embedding of sequences in `ℝ^k` whose
Euclidean distances match the square roots of the tree's distances. The paper has no numbered
results: its mathematics is a set of claims in running text that justify the method, among them
that the square roots of the distances of any tree on `n` taxa are those of points in `ℝ^(n-1)`
(de Vienne et al.; Layer and Rhodes), that `n − 1` dimensions are needed, the choice of the
embedding size, the subsample size of its support values, and a bound used to measure horizontal
gene transfer.

Every mathematical claim of the paper is stated and proved, with nothing assumed, except two cited
results that are not formalized yet: the convergence of the Jukes–Cantor distance (p. 19) and
Theorem 2.2.1 of Politis, Romano and Wolf (1999) on subsampling (p. 22). The results the claims
rest on are proved, Layer and Rhodes' by their arguments.

## Status

| Part of the paper | Status |
| --- | --- |
| Introduction: three quartet topologies | proved |
| Background: additive matrices, the uniqueness of their tree | proved; the tree is unique unrooted, not rooted (E2) |
| Background: the convergence of the JC distance | not formalized (Section 9 of the report) |
| Learning objective: the square root embedding, embeddings of sequences, the losses | proved |
| Embedding size: `n − 1` dimensions needed, the query after insertion, inserting a leaf in an LR embedding, the default size | proved |
| Uncertainty: the subsample size, the correction `√(m/n)`, the rate `√n` | proved, reading `m` as the number of sites kept (E6) |
| Uncertainty: Theorem 2.2.1 of Politis, Romano, Wolf | not formalized |
| Evaluation: the HGT sum is at least 17 | proved; 17 is attained only on six taxa, the paper's trees give at least 18 (E7) |
| Case study, Discussion: MAG coverage, 19,900 pairs, `n − 1` dimensions necessary | proved |

## Main results

The paper's claims carry labels of their own ([`docs/Depp/paper_routes.tsv`](docs/Depp/paper_routes.tsv)). ★ marks the theorems of
the Challenge.

| Claim | Lean | Statement |
| --- | --- | --- |
| p. 20, `thm:sqrt-embedding` ★ | [`Depp.sqrt_embedding`](Depp/Embedding/Existence.lean#L62) | For a rooted tree with nonnegative branch lengths on `n` taxa, there are points in `ℝ^(n-1)` at distances `√d_ij`. |
| p. 20, `rem:function-of-tree` ★ | [`Depp.exists_sequence_embedding_iff`](Depp/Embedding/Existence.lean#L73) | An embedding of the sequences with these distances exists exactly when taxa with equal sequences are at distance `0`. |
| p. 20, `rem:lr-needs-n-1` ★ | [`Depp.card_sub_one_le_of_sqrt_embedding`](Depp/Embedding/Dimension.lean#L50) | With positive branch lengths, an embedding in `ℝ^k` with distances `√d_ij` needs `n − 1 ≤ k`. |
| p. 20, `rem:lr-needs-n-1` ★ | [`Depp.not_sqrt_embedding_after_insertion`](Depp/Embedding/Dimension.lean#L73) | After a query is inserted, the `n` reference taxa embed in `ℝ^(n-1)` and the `n + 1` taxa do not. |
| p. 20, `rem:lr-needs-n-1` ★ | [`Depp.exists_loss_eq_zero_iff`](Depp/Embedding/Dimension.lean#L92) | The loss of Eq. (1) can be made `0` in `ℝ^k` exactly when the sequences of distinct taxa differ and `n − 1 ≤ k`. |
| p. 20, `rem:lr-insertion` | [`Depp.lr_insertion`](Depp/Embedding/Insertion.lean#L601) | Inserting a leaf on an edge of an LR embedding divides that edge's coordinate in two and leaves the other coordinates of the old taxa intact. |
| p. 19, `bg:additive-unique` | [`Depp.additive_unique`](Depp/Background.lean#L127), [`Depp.rooted_not_unique`](Depp/Background.lean#L153) ★ | An additive matrix determines its unrooted tree; two different rooted trees can have the same distances. |
| p. 20, `eq:default-k` ★ | [`Depp.defaultEmbeddingSize_spec`](Depp/Embedding/Size.lean#L33) | `2^⌊½ log₂(100n)⌋` is `10√n` rounded down to a power of 2. |
| p. 21, `rem:subsample-rate` ★ | [`Depp.subsampleSize_tendsto_atTop`](Depp/Uncertainty.lean#L46), [`Depp.subsampleSize_div_tendsto_zero`](Depp/Uncertainty.lean#L67) | `m = n / log^{0.1}(n)` tends to infinity and `m/n` to `0`. |
| p. 23, `eval:hgt-17` ★ | [`Depp.hgt_sum_ge_seventeen`](Depp/Evaluation/HGT.lean#L91), [`Depp.hgt_sum_ge_seventeen_unrooted`](Depp/Evaluation/HGT.lean#L98) | In a binary species tree, the numbers of branches from a taxon to any five others sum to at least 17. |
| `eval:hgt-18` ★ | [`Depp.hgt_sum_ge_eighteen`](Depp/Evaluation/HGT.lean#L117), [`Depp.hgt_sum_ge_eighteen_unrooted`](Depp/Evaluation/HGT.lean#L124) | At least 18 in a rooted binary tree, and in an unrooted one with seven taxa or more; 17 and 18 are attained. |

The report, [`docs/Depp/REPORT.md`](docs/Depp/REPORT.md), lists every claim and its Lean statement
(Section 8).

## What the audit found

| | Finding |
| --- | --- |
| E2 | The paper's tree is rooted, but a distance matrix determines only the unrooted tree: two different rooted trees on three taxa have the same distances. |
| E7 | The HGT sum is at least 17, but 17 is attained only by an unrooted tree with six taxa, a caterpillar rather than the "balanced" tree; on the paper's rooted trees the minimum is 18, so the HGT level is at least 1/5 and never 0. |
| E8 | The Discussion says that Layer and Rhodes do not state that `n − 1` dimensions are necessary; their Theorem 3.1 states it. |
| E6 | The text masks `m` sites, while the theorem and the factor `√(m/n)` that motivate `m` make it the number of sites kept. |
| E3 | The result credited to de Vienne et al. (2012) is in their 2011 paper. |
| E1 | The Jukes–Cantor distance is printed without its minus sign. |

The full list, with the evidence, is in [Section 3 of the report](docs/Depp/REPORT.md#3-errors-and-gaps-in-the-paper).
The paper gives no proofs; the proofs of the cited results follow their sources, with one
difference of form ([Section 7](docs/Depp/REPORT.md#7-departures-from-the-papers-proofs)).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge, which has them by design, and no
  `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and writes the routes of the proofs; [`scripts/route_check.py`](scripts/route_check.py)
  compares them with the results the paper's claims rest on.
- Comparator accepts the Solution under the Lean and nanoda kernels.
- The statements and the report were checked against the paper by independent AI agents. No person
  has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | analysis, Euclidean spaces, affine independence, the central limit theorem |
| [Phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | rooted trees as hierarchies, unrooted trees as split families, tree metrics, Buneman's uniqueness theorem, rerooting binary trees |
| [PhyloPlacement](https://github.com/formal-phylogenetics/lean4-phylo-placement) | the library of the hub of phylogenetic placement |

## Palomar

The submission is in [`palomar/Depp/`](palomar/Depp): [`Challenge.lean`](palomar/Depp/Challenge.lean) (the statements of record,
in Mathlib's vocabulary), [`Solution.lean`](palomar/Depp/Solution.lean) (their proofs from the library) and [`comparator.json`](palomar/Depp/comparator.json).
Run Comparator with

```sh
lake env lake comparator --config=palomar/Depp/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Depp/paper_routes.tsv --accept docs/Depp/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Directory | Holds |
| --- | --- |
| [`Depp/`](Depp) | the paper's library, by section: `Background`, `Embedding/`, `Uncertainty`, `Evaluation/`, `Discussion`; `Trees/Rooted` bridges rooted and unrooted trees; `Defs` and `Bridge` hold the Challenge's definitions |
| [`Depp/External/`](Depp/External) | the cited results: Layer and Rhodes (2017), Buneman (1974), Politis, Romano and Wolf (1999) |
| [`Depp/Basic/`](Depp/Basic) | general lemmas on finite configurations in inner product spaces |
| [`palomar/Depp/`](palomar/Depp) | the Palomar submission |
| [`docs/Depp/`](docs/Depp) | the report, the credits, the routes of the paper's claims |
| [`scripts/`](scripts) | the audit and the checks |

## Related work and credits

- The square root embedding of tree metrics is due to de Vienne, Aguileta and Ollier (2011), with a
  direct proof by Layer and Rhodes (2017); H-DEPP (2022) and C-DEPP (2024) extend DEPP. No other
  formalization of these results was found ([report, Section 10](docs/Depp/REPORT.md#10-the-paper-in-the-literature)).
- The formalization was written by Claude (Anthropic) in Claude Code, at the request of The-Anh
  Vu-Le, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill; how
  it was made is in [`docs/Depp/CREDITS.md`](docs/Depp/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
