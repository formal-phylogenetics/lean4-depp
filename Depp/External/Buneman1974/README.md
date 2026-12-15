# Buneman 1974

P. Buneman, *A note on the metric properties of trees*, J. Combin. Theory Ser. B 17 (1974) 48-50,
[doi:10.1016/0095-8956(74)90047-1](https://doi.org/10.1016/0095-8956(74)90047-1).

## The statements

- [`External.Buneman1974.four_point`](FourPoint.lean#L36) (`bn:four-point`, p. 49): the distance induced by a weighted
  tree satisfies the four-point condition.
- [`External.Buneman1974.theorem2`](FourPoint.lean#L42) (`bn:thm2`, Theorem 2): "Let d be a metric on a set S which
  satisfies the four-point condition. Then there is a weighted tree T which contains the members of
  S among its points and which induces d." A member of `S` that is an internal point of the tree is a
  taxon whose pendant edge has length `0`.

## How the paper uses it

DEPP, p. 19: "A distance matrix may or may not be equal to that of some tree, but when it does match
a tree, it matches a unique tree and is called additive (Buneman 1974)." The note characterizes the
matrices that match a tree; it does not state that the tree is unique. The uniqueness
([`Depp.additive_unique`](../../Background.lean#L127)) is proved from the library's theorem
[`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Metric.lean#L384), which attributes it to Buneman (1971).

## The proofs

The library `Phylogenetics`: [`Phylogenetics.FourPoint.isFourPoint_treeMetric`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/FourPoint.lean#L225) for the four-point
condition, and [`Phylogenetics.FourPoint.exists_tree_of_isFourPoint`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/FourPoint.lean#L802) for Theorem 2, which it proves
by joining neighbours rather than by Buneman's induction on the triple maximizing
`d(p,r) + d(q,r) − d(p,q)`.
