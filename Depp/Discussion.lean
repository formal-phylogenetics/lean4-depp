module

public import Mathlib.Data.Nat.Choose.Basic
public import Depp.Embedding.Dimension

/-!
# Discussion

* `pairs_200` (`disc:pairs-200`, p. 31): "with 200 species, we have (200 choose 2) = 19,900
  observed pairwise distances for training".
* `lr_necessity` (`disc:lr-necessity`, p. 31): "Note that LR embedding states that n−1 dimensions
  are sufficient, but it does not state that n−1 dimensions are necessary." Layer and Rhodes'
  Theorem 3.1 states that the images of the taxa span an affine space of dimension exactly `n − 1`,
  and the remark after it that any configuration with the same distances is congruent to theirs;
  so `n − 1` dimensions are necessary, for any tree with positive branch lengths. This is the
  statement below, proved from them (`card_sub_one_le_of_sqrt_embedding`).
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics
open DeppChallenge (rootedMetric)
open scoped Classical

/-- **The number of pairs** (`disc:pairs-200`, p. 31). -/
theorem pairs_200 : Nat.choose 200 2 = 19900 := by
  simp [Nat.choose_two_right]

/-- **`n − 1` dimensions are necessary** (`disc:lr-necessity`, p. 31): for a rooted tree with
positive branch lengths on `n` taxa, no embedding in fewer than `n − 1` dimensions has distances
`√d_ij`. -/
theorem lr_necessity {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    {ℓ : Finset X → ℝ} (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {k : ℕ}
    (hk : k < Fintype.card X - 1) :
    ¬ ∃ φ : X → EuclideanSpace ℝ (Fin k), ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) :=
  fun ⟨φ, hφ⟩ => absurd (card_sub_one_le_of_sqrt_embedding hH hℓ φ hφ) (not_le.2 hk)

end Depp
