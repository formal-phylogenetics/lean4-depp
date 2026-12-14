# Buneman 1974

P. Buneman, *A note on the metric properties of trees*, J. Combin. Theory Ser. B 17 (1974) 48-50,
[doi:10.1016/0095-8956(74)90047-1](https://doi.org/10.1016/0095-8956(74)90047-1).

## The statement

[`External.Buneman1974.tree_unique`](Uniqueness.lean#L32) (`bn:unique`): on at least two taxa, two unrooted trees with
positive edge lengths and the same distances have the same splits and the same edge lengths.

## How the paper uses it

DEPP, p. 19: "A distance matrix may or may not be equal to that of some tree, but when it does match
a tree, it matches a unique tree and is called additive (Buneman 1974)" ([`Depp.additive_unique`](../../Background.lean#L114)).

## The proof

The theorem [`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Metric.lean#L386) of the library `Phylogenetics`, which
attributes it to Buneman (1971): the distances determine, by the four-point expression, which
quartet trees the tree displays, and these determine its splits and then its edge lengths. The
note of 1974 proves the four-point characterization of tree metrics
(`Phylogenetics.isFourPoint_iff` in the library); this statement has not been compared with it.
