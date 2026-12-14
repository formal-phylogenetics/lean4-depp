# Layer, Rhodes 2017

M. Layer, J. A. Rhodes, *Phylogenetic trees and Euclidean embeddings*, J. Math. Biol. 74 (2017)
99-111, [doi:10.1007/s00285-016-1018-0](https://doi.org/10.1007/s00285-016-1018-0),
[arXiv:1605.01039](https://arxiv.org/abs/1605.01039). Results are numbered as in the published
version. The paper `layer2017` of the catalog of lean4-phylo-geometry, formalized in
[lean4-layer2017](https://github.com/formal-phylogenetics/lean4-layer2017), which this repository
requires. Labels are those of the paper's routes in lean4-layer2017, prefixed `layer2017:`.

## The statements

For a metric tree with positive edge lengths, Layer and Rhodes embed its nodes in `ℝ^E`, one
coordinate for each edge `e`: with a base node `v`, the `e`-coordinate of the image of `u` is
`√w(e)` when `e` lies on the path from `v` to `u` (Definition 1). Then:

- Lemma 1 ([`lemma1`](Embedding.lean#L81), [`lemma1_ne_zero`](Embedding.lean#L92)): the coordinates of `Ψ(u₁) - Ψ(u₂)` are `±√w(e)` on the
  path between `u₁` and `u₂` and `0` elsewhere;
- Theorem 1 ([`theorem1`](Embedding.lean#L162)), its last claim: `‖Ψ(u₁) - Ψ(u₂)‖ = √d(u₁, u₂)`;
- the end of Section 2 ([`exists_configuration`](Embedding.lean#L171)): the images of the `n` taxa span at most `n - 1`
  dimensions, so there is a configuration of the taxa in `ℝ^(n-1)` with distances `√d`;
- Theorem 2 ([`theorem2`](Embedding.lean#L399), [`theorem2_affineIndependent`](Embedding.lean#L377)): any `m` nodes have images spanning an
  affine space of dimension exactly `m - 1`;
- the remark after Theorem 2 ([`card_le_of_configuration`](Embedding.lean#L415)): any configuration with the same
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
embedding itself, [`sqrtEmbedding`](Embedding.lean#L68) and [`sqrtCoord`](Embedding.lean#L63)).

## The proofs

lean4-layer2017 states the paper for a tree given as a graph, a Mathlib `SimpleGraph` with a length
for each edge, and for all its nodes ([`Layer2017Challenge.sqrtEmbedding`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Defs.lean#L70)). Theorem 2 and the remark
after it are proved from its theorems:

| Lean | Statement | Proved from |
| --- | --- | --- |
| [`External.LayerRhodes2017.theorem2_affineIndependent`](Embedding.lean#L377) | Theorem 2, as the affine independence of the images of the taxa (`layer2017:thm:dimcor`) | [`Layer2017.theorem2_affineIndependent`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Features.lean#L148), Theorem 2 for any set of nodes, by Layer and Rhodes' induction |
| [`External.LayerRhodes2017.theorem2`](Embedding.lean#L399) | Theorem 2 (`layer2017:thm:dimcor`) | the affine independence above |
| [`External.LayerRhodes2017.card_le_of_configuration`](Embedding.lean#L415) | the remark after Theorem 2 (`layer2017:sec3:congruent`) | [`Layer2017.card_le_of_configuration`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Features.lean#L240), which lean4-layer2017 states with Figure 2 (`layer2017:fig:tet`), and [`Layer2017.dist_sqrtEmbedding`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Embedding.lean#L310) (Theorem 1) |

They are proved on the tree of the split family as a graph. Rooted at the base taxon `r`, the sides
of `T` away from `r` form a laminar family ([`isLaminar_awaySides`](Embedding.lean#L195)), whose graph
[`Phylogenetics.SplitsEquivalence.lamGraph`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/XTree.lean#L169), in the library `Phylogenetics`, is a tree
([`Phylogenetics.SplitsEquivalence.lamGraph_isTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/XTree.lean#L293)): its nodes are these sides and the set of all
taxa, and its edges join each side to the least node above it. It has one edge for each split
([`edgeEquiv`](Embedding.lean#L269)), which gets the length of the split ([`edgeWeight`](Embedding.lean#L273)), and each taxon is placed at its
label, the least node that contains it, distinct taxa at distinct labels ([`label_injective`](Embedding.lean#L332)). The
edge of the split with side `A` is on the path from the root to the label of `x` exactly when
`x ∈ A` ([`mem_pathEdges_toEdge`](Embedding.lean#L291), from [`Layer2017.mem_pathEdges_iff`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Tree/Path.lean#L77) and
[`Phylogenetics.SplitsEquivalence.lam_reachable_deleteEdges_iff`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/XTree.lean#L267)). So Layer and Rhodes' embedding of
the nodes, with the root as base node, is at the labels the embedding of the taxa with its
coordinates renamed ([`sqrtEmbedding_eq`](Embedding.lean#L321)), and the tree distances between the labels are the tree
metric of `T` ([`treeDist_label`](Embedding.lean#L356)).

Lemma 1, Theorem 1 and the configuration in `ℝ^(n-1)` are stated for any family `T` of sides closed
under complement, with nonnegative lengths. Such a family need not be a tree, and lean4-layer2017's
theorems ask for a tree with positive lengths, so these are proved here by Layer and Rhodes'
arguments: Lemma 1 from the definition, Theorem 1 from Lemma 1 by the Pythagorean theorem, and the
configuration from the dimension of the affine span, by lean4-layer2017's general lemma
[`exists_euclideanSpace_fin_dist_eq`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Basic/Analysis/InnerProductSpace/Configuration.lean#L48).
