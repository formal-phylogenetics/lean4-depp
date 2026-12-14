module

public import Phylogenetics.Tree.Metric

/-!
# Buneman (1974): an additive distance matrix determines its tree

P. Buneman, *A note on the metric properties of trees*, J. Combin. Theory Ser. B 17 (1974) 48–50.

DEPP (p. 19) cites this note for the statement that a distance matrix that matches a tree "matches a
unique tree". The tree is unrooted, and its edge lengths are positive (an edge of length `0` can be
contracted without changing the distances). The proof is that of the library `Phylogenetics`
(`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`): the distances determine, by the four-point
expression, which quartet trees the tree displays, and these determine its splits and then its
edge lengths.

* `tree_unique` (`bn:unique`): two unrooted trees with positive edge lengths and the same distances
  have the same splits and the same edge lengths.
-/

@[expose] public noncomputable section

namespace External.Buneman1974

open Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The tree of an additive matrix is unique** (`bn:unique`): on at least two taxa, two unrooted
trees with positive edge lengths and the same distances have the same splits and the same edge
lengths. -/
theorem tree_unique (hX : 2 ≤ Fintype.card X) {T T' : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hT' : IsUnrootedTree T') {w w' : Finset X → ℝ} (hw : ∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A)
    (hw' : ∀ A ∈ T', 0 < w' A ∧ w' Aᶜ = w' A) (h : treeMetric T w = treeMetric T' w') :
    T = T' ∧ ∀ A ∈ T, w A = w' A :=
  TreeMetric.eq_of_treeMetric_eq hX hT hT' hw hw' h

end External.Buneman1974
