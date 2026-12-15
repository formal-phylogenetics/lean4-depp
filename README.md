# DEPP (Jiang, Balaban, Zhu, Mirarab 2023), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-depp/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-depp/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Yueyu Jiang, Metin Balaban, Qiyun Zhu and Siavash Mirarab (2023), "DEPP:
Deep Learning Enables Extending Species Trees using Single Genes", *Systematic Biology* 72(1):17–34,
[doi:10.1093/sysbio/syac031](https://doi.org/10.1093/sysbio/syac031).

DEPP places new sequences on a species tree by learning an embedding of sequences in `ℝ^k` whose
Euclidean distances match the square roots of the tree's distances. The paper has no numbered
results: its mathematics is a set of claims in running text that justify the method, among them
that the square roots of the distances of any tree on `n` taxa are those of points in `ℝ^(n-1)`
(de Vienne et al.; Layer and Rhodes), that `n − 1` dimensions are needed, that the Jukes–Cantor
distance converges to the tree's distances, the choice of the embedding size, the subsample size of
its support values, and a bound used to measure horizontal gene transfer.

Every mathematical claim of the paper is stated and proved, and so are the results of other works
that the claims rest on: Layer and Rhodes' embedding, by their arguments, with their Theorem 2 from
lean4-layer2017, the collection's formalization of their paper; the Jukes–Cantor model on
a tree, with the relation of Jukes and Cantor (1969) between path length and the probability of a
difference; and the subsampling theorem of Politis, Romano and Wolf (1999), from its first
publication, Theorem 2.1 of Politis and Romano (1994). Part (iii) of Politis and Romano's theorem,
which DEPP does not use, is false as printed, and the formalization refutes it.

## Status

| Part of the paper | Status |
| --- | --- |
| Introduction: three quartet topologies | proved |
| Background: additive matrices, the uniqueness of their tree | proved; the tree is unique unrooted, not rooted (E2) |
| Background: the convergence of the JC distance | proved, with the minus sign and the proportion of differing sites (E1) |
| Learning objective: the square root embedding, embeddings of sequences, the losses | proved |
| Embedding size: `n − 1` dimensions needed, the query after insertion, inserting a leaf in an LR embedding, the default size | proved |
| Uncertainty: the subsample size, the correction `√(m/n)`, the rate `√n` | proved, reading `m` as the number of sites kept (E6) |
| Uncertainty: Theorem 2.2.1 of Politis, Romano, Wolf, and DEPP's subsampling from it | proved, from Theorem 2.1 of Politis and Romano (1994) |
| Evaluation: the HGT sum is at least 17 | proved; no balanced tree attains 17, and the paper's trees give at least 18 (E7) |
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
| p. 20, `rem:lr-insertion` | [`Depp.lr_insertion`](Depp/Embedding/Insertion.lean#L591) | Inserting a leaf on an edge of an LR embedding divides that edge's coordinate in two and leaves the other coordinates of the old taxa intact. |
| p. 19, `bg:additive-unique` | [`Depp.additive_unique`](Depp/Background.lean#L127), [`Depp.rooted_not_unique`](Depp/Background.lean#L153) ★ | An additive matrix determines its unrooted tree; two different rooted trees can have the same distances. |
| p. 19, `bg:jc-consistency` | [`Depp.jc_consistency`](Depp/Background.lean#L189) | For sequences of independent sites under the Jukes–Cantor model on a rooted tree with positive branch lengths, the JC distances converge almost surely to the tree's distances, which are additive. |
| p. 20, `eq:default-k` ★ | [`Depp.defaultEmbeddingSize_spec`](Depp/Embedding/Size.lean#L33) | `2^⌊½ log₂(100n)⌋` is `10√n` rounded down to a power of 2. |
| p. 21, `rem:subsample-rate` ★ | [`Depp.subsampleSize_tendsto_atTop`](Depp/Uncertainty.lean#L46), [`Depp.subsampleSize_div_tendsto_zero`](Depp/Uncertainty.lean#L67) | `m = n / log^{0.1}(n)` tends to infinity and `m/n` to `0`. |
| p. 22, `rem:subsample-rate` | [`Depp.subsampling_tendsto_sqrt`](Depp/Uncertainty.lean#L198) | With `τ_n = √n` and subsamples of `m` observations, the subsampling distribution converges to the law of `√n(θ̂_n − θ)` at its continuity points, under Assumption 2.2.1. |
| p. 23, `eval:hgt-17` ★ | [`Depp.hgt_sum_ge_seventeen`](Depp/Evaluation/HGT.lean#L91), [`Depp.hgt_sum_ge_seventeen_unrooted`](Depp/Evaluation/HGT.lean#L98) | In a binary species tree, the numbers of branches from a taxon to any five others sum to at least 17. |
| `eval:hgt-18` ★ | [`Depp.hgt_sum_ge_eighteen`](Depp/Evaluation/HGT.lean#L117), [`Depp.hgt_sum_ge_eighteen_unrooted`](Depp/Evaluation/HGT.lean#L124) | At least 18 in a rooted binary tree, and in an unrooted one with seven taxa or more; 17 and 18 are attained. |

The report, [`docs/Depp/REPORT.md`](docs/Depp/REPORT.md), lists every claim and its Lean statement (Section 8).

## What the audit found

| | Finding |
| --- | --- |
| E7 | The HGT sum is at least 17, but no balanced tree attains 17: on six taxa only a caterpillar does, and on the paper's rooted trees the minimum is 18, so the HGT level is at least 1/5 and never 0. |
| E8 | The Discussion says that Layer and Rhodes do not state that `n − 1` dimensions are necessary; their Theorem 2, with the remark after it, states it. |
| Cited source | Theorem 2.1(iii) of Politis and Romano (1994), on the coverage of subsampling intervals, is false as printed; DEPP does not use it. |
| E6 | The text masks `m` sites, while the theorem and the factor `√(m/n)` that motivate `m` make it the number of sites kept. |
| E2 | The paper's tree is rooted, but a distance matrix determines only the unrooted tree; and Buneman's note of 1974, cited for the uniqueness, does not state it. |
| E3 | The result credited to de Vienne et al. (2012) is in their 2011 paper. |
| E1 | The Jukes–Cantor distance is printed without its minus sign, with `h` called the Hamming distance where the proportion of differing sites is meant. |

The full list, with the evidence, is in [Section 3 of the report](docs/Depp/REPORT.md#3-errors-and-gaps-in-the-paper),
and the error of the cited source in [its Section 2](docs/Depp/REPORT.md#errors-of-the-cited-sources).
The paper gives no proofs; the cited results are proved by their sources' arguments, except where
[Section 7](docs/Depp/REPORT.md#7-departures-from-the-papers-proofs) says otherwise.

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge, which has them by design, and no
  `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and writes the routes of the proofs; [`scripts/route_check.py`](scripts/route_check.py)
  compares them with the results the paper's claims rest on.
- Comparator accepts the Solution under the Lean and nanoda kernels.
- Independent AI agents checked the statements against the paper, the statements of Politis and
  Romano's theorem against their paper, and the report against the paper, the cited sources and the
  literature. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | analysis, Euclidean spaces, affine independence, independence and product measures, the strong law of large numbers, the central limit theorem, Hoeffding's lemma, weak convergence |
| [Phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | rooted trees as hierarchies, unrooted trees as split families, tree metrics, Buneman's theorems, rerooting binary trees |
| [PhyloPlacement](https://github.com/formal-phylogenetics/lean4-phylo-placement) | the library of the hub of phylogenetic placement |
| [Layer2017](https://github.com/formal-phylogenetics/lean4-layer2017) | Layer and Rhodes (2017): the square root embedding of the nodes of a tree, their Theorem 2 and the remark after it, which give Theorem 2 for the taxa; lemmas on configurations of points in Euclidean space |
| [PhyloGeometry](https://github.com/formal-phylogenetics/lean4-phylo-geometry) | through lean4-layer2017: the library of the hub of phylogenetic geometry |

## Palomar

The submission is in [`palomar/Depp/`](palomar/Depp): [`Challenge.lean`](palomar/Depp/Challenge.lean) (the statements of record, in Mathlib's
vocabulary), [`Solution.lean`](palomar/Depp/Solution.lean) (their proofs from the library) and [`comparator.json`](palomar/Depp/comparator.json). Run Comparator
with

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
| [`Depp/External/`](Depp/External) | the cited results: Layer and Rhodes (2017), Buneman (1974), Jukes and Cantor (1969), Politis and Romano (1994), Politis, Romano and Wolf (1999) |
| [`Depp/Basic/`](Depp/Basic) | general lemmas: U-statistics and Hoeffding's inequality for them, distribution functions under weak convergence, convergence in measure |
| [`palomar/Depp/`](palomar/Depp) | the Palomar submission |
| [`docs/Depp/`](docs/Depp) | the report, the credits, the routes of the paper's claims |
| [`scripts/`](scripts) | the audit and the checks |

## Related work and credits

- The square root embedding of tree metrics is due to de Vienne, Aguileta and Ollier (2011), with a
  direct proof by Layer and Rhodes (2017), whose paper the collection's repository lean4-layer2017
  formalizes; this formalization requires it. H-DEPP (2022) and C-DEPP (2024) extend DEPP; Rachtman et al. (2022) and Hasan et al.
  (2022) use the same subsampling correction with subsamples of `n^{0.9}`. No other formalization of
  these results was found ([report, Section 10](docs/Depp/REPORT.md#10-the-paper-in-the-literature)).
- The formalization was written by Claude (Anthropic) in Claude Code, at the request of The-Anh
  Vu-Le, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill; how
  it was made is in [`docs/Depp/CREDITS.md`](docs/Depp/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
