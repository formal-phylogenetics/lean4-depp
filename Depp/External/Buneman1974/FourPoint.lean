module

public import Phylogenetics.Tree.FourPoint

/-!
# Buneman (1974): the four-point condition

P. Buneman, *A note on the metric properties of trees*, J. Combin. Theory Ser. B 17 (1974) 48–50.

The note proves that the distance induced by a tree with positive edge weights satisfies the
four-point condition `d(x,y) + d(z,t) ≤ max(d(x,z) + d(y,t), d(x,t) + d(y,z))` (p. 49), and,
conversely, its Theorem 2: "Let d be a metric on a set S which satisfies the four-point condition.
Then there is a weighted tree T which contains the members of S among its points and which induces
d." Here a tree is given, as in the library `Phylogenetics`, by the sides of its splits; a member of
`S` that is an internal point of Buneman's tree is a taxon whose pendant edge has length `0`. The
proofs are those of `Phylogenetics` (`Phylogenetics.FourPoint.isFourPoint_treeMetric`,
`Phylogenetics.FourPoint.exists_tree_of_isFourPoint`); the library proves Theorem 2 by joining
neighbours, not by Buneman's induction on a triple.

The note does not state that the tree is unique; DEPP cites it for that too (`Depp.additive_unique`).

* `four_point` (`bn:four-point`): the distance of a tree satisfies the four-point condition.
* `theorem2` (`bn:thm2`): a metric with the four-point condition is the distance of a tree.
-/

@[expose] public noncomputable section

namespace External.Buneman1974

open Phylogenetics Phylogenetics.FourPoint

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The four-point condition** (`bn:four-point`, Buneman 1974, p. 49): the distance induced by a
weighted tree satisfies it. -/
theorem four_point {T : Finset (Finset X)} {w : Finset X → ℝ} (hT : IsUnrootedTree T)
    (hw : ∀ A ∈ T, 0 ≤ w A ∧ w Aᶜ = w A) : IsFourPoint (treeMetric T w) :=
  isFourPoint_treeMetric hT hw

/-- **Theorem 2** (`bn:thm2`, Buneman 1974): a metric on a nonempty finite set with the four-point
condition is the distance of a tree with nonnegative edge weights. -/
theorem theorem2 [Nonempty X] {δ : X → X → ℝ} (h0 : ∀ x, δ x x = 0) (hs : ∀ x y, δ x y = δ y x)
    (h4 : IsFourPoint δ) :
    ∃ (T : Finset (Finset X)) (w : Finset X → ℝ), IsUnrootedTree T ∧
      (∀ A ∈ T, 0 ≤ w A ∧ w Aᶜ = w A) ∧ treeMetric T w = δ := by
  obtain ⟨T, w, hT, hw, -, h⟩ := exists_tree_of_isFourPoint h0 hs h4
  exact ⟨T, w, hT, hw, h⟩

end External.Buneman1974
