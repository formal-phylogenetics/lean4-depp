module

public import Depp.Embedding.Existence

/-!
# The embedding needs `n − 1` dimensions

DEPP, *Embedding size* (p. 20): "The Layer and Rhodes (2017) (LR) formulation requires n−1
dimensions, which introduces some challenges. According to the theory, the number of dimensions
needs to increase by one after inserting the query. Our supervised learning formulation does not
allow that (the embedding size is fixed after training). Thus, there is no guarantee that the
embeddings remain correct after addition, even if they are before addition."

With positive branch lengths, every embedding of the `n` taxa whose distances are the square roots
of the tree distances spans `n − 1` dimensions (Layer and Rhodes, Theorem 3.1 and the remark after
it).

* `card_sub_one_le_of_sqrt_embedding_unrooted`, `card_sub_one_le_of_sqrt_embedding`
  (`rem:lr-needs-n-1`): an embedding in `ℝ^k` needs `n − 1 ≤ k`.
* `exists_sqrt_embedding_iff` (`rem:lr-needs-n-1`): an embedding in `ℝ^k` exists exactly when
  `n − 1 ≤ k`.
* `not_sqrt_embedding_after_insertion` (`rem:lr-needs-n-1`): after a query is inserted into a tree
  on `n` taxa, the `n` reference taxa still embed in `ℝ^(n-1)`, and the `n + 1` taxa do not.
* `exists_loss_eq_zero_iff` (`rem:lr-needs-n-1`): with the sequences embedded in `ℝ^k`, the loss
  of Eq. (1) can be made `0` exactly when the sequences of distinct taxa differ and `n − 1 ≤ k`; so
  with DEPP's `k < n − 1` it never is.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics
open DeppChallenge (rootedMetric weightedLoss)
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The embedding needs `n − 1` dimensions** (`rem:lr-needs-n-1`, p. 20), for an unrooted tree
with positive edge lengths. -/
theorem card_sub_one_le_of_sqrt_embedding_unrooted {T : Finset (Finset X)} {w : Finset X → ℝ}
    (hT : IsUnrootedTree T) (hw : ∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) {k : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin k)) (hφ : ∀ x y, dist (φ x) (φ y) = √(treeMetric T w x y)) :
    Fintype.card X - 1 ≤ k := by
  have := External.LayerRhodes2017.card_le_of_configuration hT hw φ hφ
  omega

/-- **The embedding needs `n − 1` dimensions** (`rem:lr-needs-n-1`, p. 20), for the paper's rooted
tree with positive branch lengths. -/
theorem card_sub_one_le_of_sqrt_embedding {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {k : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin k)) (hφ : ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y)) :
    Fintype.card X - 1 ≤ k :=
  card_sub_one_le_of_sqrt_embedding_unrooted (T := unroot H) (w := unrootWeight H ℓ)
    ⟨H, hH, rfl⟩ (fun A hA => ⟨unrootWeight_pos hℓ hA, unrootWeight_compl H ℓ A⟩) φ
    fun x y => by rw [hφ, rootedMetric_eq_treeMetric]

/-- **`n − 1` dimensions are needed and enough** (`rem:lr-needs-n-1`, p. 20): for the paper's rooted
tree with positive branch lengths, an embedding of the taxa in `ℝ^k` with distances `√d_ij` exists
exactly when `n − 1 ≤ k`. -/
theorem exists_sqrt_embedding_iff {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) (k : ℕ) :
    (∃ φ : X → EuclideanSpace ℝ (Fin k), ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y)) ↔
      Fintype.card X - 1 ≤ k := by
  refine ⟨fun ⟨φ, hφ⟩ => card_sub_one_le_of_sqrt_embedding hH hℓ φ hφ, fun hk => ?_⟩
  obtain ⟨φ, hφ⟩ := sqrt_embedding hH fun C hC hCu => (hℓ C hC hCu).le
  obtain ⟨L⟩ := EuclideanSpace.exists_linearIsometry_fin hk
  exact ⟨fun x => L (φ x), fun x y => by rw [dist_eq_norm, ← map_sub, L.norm_map, ← dist_eq_norm, hφ]⟩

/-- **No guarantee after the query is inserted** (`rem:lr-needs-n-1`, p. 20): for a rooted tree on
the `n ≥ 1` reference taxa and an inserted query (`none`), with positive branch lengths, the
reference taxa embed in `ℝ^(n-1)` with distances `√d_ij`, and the `n + 1` taxa do not. -/
theorem not_sqrt_embedding_after_insertion [Nonempty X] {H : Finset (Finset (Option X))}
    {ℓ : Finset (Option X) → ℝ} (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) :
    (∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ (some x) (some y))) ∧
      ¬ ∃ φ : Option X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) := by
  refine ⟨?_, fun ⟨φ, hφ⟩ => ?_⟩
  · obtain ⟨φ, hφ⟩ := sqrt_embedding hH fun C hC hCu => (hℓ C hC hCu).le
    obtain ⟨q, hq⟩ := exists_euclideanSpace_fin_dist_eq fun x : X => φ (some x)
    exact ⟨q, fun x y => by rw [hq, hφ]⟩
  · have h := card_sub_one_le_of_sqrt_embedding hH hℓ φ hφ
    have hpos := Fintype.card_pos (α := X)
    rw [Fintype.card_option] at h
    omega

/-- **The loss of Eq. (1) can vanish only with `n − 1` dimensions** (`rem:lr-needs-n-1`, p. 20):
for the paper's rooted tree with positive branch lengths and sequences `s i` embedded in `ℝ^k`,
some embedding makes the loss `0` exactly when the sequences of distinct taxa differ and
`n − 1 ≤ k`. -/
theorem exists_loss_eq_zero_iff {α : Type*} {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) (s : X → α) (k : ℕ) :
    (∃ Φ : α → EuclideanSpace ℝ (Fin k), weightedLoss (rootedMetric H ℓ) s Φ = 0) ↔
      Function.Injective s ∧ Fintype.card X - 1 ≤ k := by
  have hd : ∀ i j, i ≠ j → 0 < rootedMetric H ℓ i j := fun i j h => rootedMetric_pos hH hℓ h
  constructor
  · rintro ⟨Φ, hΦ⟩
    have hnorm := (weightedLoss_eq_zero_iff hd (rootedMetric_self H ℓ) s Φ).1 hΦ
    refine ⟨fun i j hij => ?_, card_sub_one_le_of_sqrt_embedding hH hℓ (fun x => Φ (s x))
      fun x y => by rw [dist_eq_norm, hnorm]⟩
    by_contra hne
    have h := hnorm i j
    rw [hij, sub_self, norm_zero, eq_comm, Real.sqrt_eq_zero'] at h
    exact absurd h (not_le.2 (hd i j hne))
  · rintro ⟨hs, hk⟩
    obtain ⟨Φ, -, hΦ, -⟩ := exists_loss_eq_zero hH hℓ hs
    obtain ⟨L⟩ := EuclideanSpace.exists_linearIsometry_fin hk
    refine ⟨fun a => L (Φ a), ?_⟩
    have hnorm := (weightedLoss_eq_zero_iff hd (rootedMetric_self H ℓ) s Φ).1 hΦ
    exact (weightedLoss_eq_zero_iff hd (rootedMetric_self H ℓ) s _).2 fun i j => by
      rw [← map_sub, L.norm_map, hnorm]

end Depp
