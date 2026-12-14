# Layer, Rhodes 2017

M. Layer, J. A. Rhodes, *Phylogenetic trees and Euclidean embeddings*, J. Math. Biol. 74 (2017)
99-111, [doi:10.1007/s00285-016-1018-0](https://doi.org/10.1007/s00285-016-1018-0),
[arXiv:1605.01039](https://arxiv.org/abs/1605.01039). Results are numbered as in the published
version. Labels are those of the paper's routes in lean4-layer2017, prefixed `layer2017:`.

The paper is in the collection's catalogs (`layer2017`), and lean4-layer2017 formalizes all of it,
for every node of a tree. This repository does not require lean4-layer2017: it keeps its own proofs
of the results that DEPP uses, for the taxa, in the representation of trees by their splits that it
shares with the library `Phylogenetics`. The collection's conventions allow this
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 9: requiring the paper's repository is
optional).

## The statements

For a metric tree with positive edge lengths, Layer and Rhodes embed its nodes in `ℝ^E`, one
coordinate for each edge `e`: with a base node `v`, the `e`-coordinate of the image of `u` is
`√w(e)` when `e` lies on the path from `v` to `u` (Definition 1). Then:

- Lemma 1 (`lemma1`, `lemma1_ne_zero`): the coordinates of `Ψ(u₁) - Ψ(u₂)` are `±√w(e)` on the
  path between `u₁` and `u₂` and `0` elsewhere;
- Theorem 1 (`theorem1`), its last claim: `‖Ψ(u₁) - Ψ(u₂)‖ = √d(u₁, u₂)`;
- the end of Section 2 (`exists_configuration`): the images of the `n` taxa span at most `n - 1`
  dimensions, so there is a configuration of the taxa in `ℝ^(n-1)` with distances `√d`;
- Theorem 2 (`theorem2`, `theorem2_affineIndependent`): any `m` nodes have images spanning an
  affine space of dimension exactly `m - 1`;
- the remark after Theorem 2 (`card_le_of_configuration`): any configuration with the same
  distances is congruent to theirs; so a configuration of the `n` taxa in `ℝ^k` needs `n ≤ k + 1`.

The formalization states them for the taxa (the leaves), which is what DEPP uses, with a taxon as
base node. A tree is given, as in the library `Phylogenetics`, by the sides of its splits `T`, with
edge weights `w` that agree on the two sides of a split; the edge of the split `A | Aᶜ` is named by
its side `A` away from the base taxon `r`, and lies on the path from `r` to `x` exactly when
`x ∈ A`.

## How the paper uses it

DEPP, p. 20: "As de Vienne et al. (2012) showed and Layer and Rhodes (2017) elaborated, for any tree
T, there exists a collection of points P = {Φ(t_i)} in the R^{n−1} Euclidean space such that the
distance between the points Φ(t_i) and Φ(t_j) equals to √d_ij"
([`Depp.sqrt_embedding_unrooted`](../../Embedding/Existence.lean#L54), [`Depp.sqrt_embedding`](../../Embedding/Existence.lean#L62)); "The Layer and Rhodes (2017) (LR)
formulation requires n−1 dimensions" ([`Depp.card_sub_one_le_of_sqrt_embedding`](../../Embedding/Dimension.lean#L50)); and "in LR
embeddings, adding a leaf would require simply dividing one of the n−1 dimensions into two
dimensions, leaving the rest of the embeddings intact" ([`Depp.lr_insertion`](../../Embedding/Insertion.lean#L601), which uses the
embedding itself, `sqrtEmbedding` and `sqrtCoord`).

## The proofs

Layer and Rhodes' arguments. Theorem 1 follows from Lemma 1 by the Pythagorean theorem, and
the configuration in `ℝ^(n-1)` from the dimension of the affine span (a general lemma,
[`exists_euclideanSpace_fin_dist_eq`](../../Basic/Analysis/InnerProductSpace/Configuration.lean#L45), in [`Depp/Basic/`](../../Basic)). For Theorem 2 the coordinate of the
pendant edge of a taxon is nonzero at that taxon and constant on the others; Layer and Rhodes remove
the taxa one at a time, and the proof uses the same coordinates for all the taxa at once. The remark
after it transfers affine independence to any configuration with the same distances
([`AffineIndependent.of_forall_dist_eq`](../../Basic/Analysis/InnerProductSpace/Configuration.lean#L98), in [`Depp/Basic/`](../../Basic)).
