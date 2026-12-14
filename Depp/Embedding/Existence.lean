module

public import Depp.Trees.Rooted
public import Depp.External.LayerRhodes2017.Embedding

/-!
# The learning objective: an embedding that matches the tree exists

DEPP, *Placement as Supervised Learning*, *Learning objective* (p. 20): "As de Vienne et al. (2012)
showed and Layer and Rhodes (2017) elaborated, for any tree T, there exists a collection of points
P = {Φ(t_i)} in the R^{n−1} Euclidean space such that the distance between the points Φ(t_i) and
Φ(t_j) equals to √d_ij. Thus, if sequences are a function of the tree, there must exist an
embedding that corresponds to the tree, and we use machine learning to find an embedding that
minimizes the divergence between embedding distances and (the square root of) distances on the
given reference tree."

* `sqrt_embedding_unrooted`, `sqrt_embedding` (`thm:sqrt-embedding`): the points exist, for an
  unrooted tree and for the paper's rooted tree. DEPP credits the result to de Vienne et al.
  (2012), whose paper of that year (Phylo-MCOA) uses it and cites their earlier paper, de Vienne,
  Aguileta, Ollier (2011), for it; the proof is that of Layer and Rhodes (2017), in
  `External.LayerRhodes2017`.
* `exists_sequence_embedding_iff` (`rem:function-of-tree`): an embedding `Φ` of the sequences with
  `‖Φ(s_i) − Φ(s_j)‖ = √d_ij` exists exactly when taxa with the same sequence are at distance `0`.
  `distances_function_of_sequences_iff`: this condition says that the tree distances are a function
  of the sequences, which is the reading of "if sequences are a function of the tree": the
  embedding is a function of the sequences, so it can give two taxa different points only if their
  sequences differ.
* `loss_eq_zero_iff`, `weightedLoss_eq_zero_iff`: the losses vanish exactly at
  the embeddings that match the tree; `exists_loss_eq_zero` (`rem:function-of-tree`): when the
  sequences of distinct taxa differ, the minimum of both losses is `0`, attained in `ℝ^(n-1)`.
* `estimated_distance` (`obj:estimated-distance`): at such an embedding, the estimated distance
  `‖Φ(s_i) − Φ(s_j)‖²` is the tree distance.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics
open DeppChallenge (rootedMetric weightedLoss)
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The unweighted loss of DEPP's training (the display before Eq. (1)): the squared differences
between the Euclidean distances of the embedded sequences and the square roots of the tree
distances, over all ordered pairs of taxa. -/
def loss {α : Type*} {k : ℕ} (d : X → X → ℝ) (s : X → α)
    (Φ : α → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i, ∑ j, (‖Φ (s i) - Φ (s j)‖ - √(d i j)) ^ 2

/-- **The square root embedding** (`thm:sqrt-embedding`, p. 20), for an unrooted tree with nonnegative edge lengths: there are points in `ℝ^(n-1)`
whose distances are the square roots of the tree distances. -/
theorem sqrt_embedding_unrooted {T : Finset (Finset X)} {w : Finset X → ℝ}
    (hT : IsUnrootedTree T) (hw : ∀ A ∈ T, 0 ≤ w A ∧ w Aᶜ = w A) :
    ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
      ∀ x y, dist (φ x) (φ y) = √(treeMetric T w x y) :=
  External.LayerRhodes2017.exists_configuration (fun _ hA => hT.compl_mem hA) hw

/-- **The square root embedding** (`thm:sqrt-embedding`, p. 20), for the paper's rooted tree `T` with nonnegative branch lengths: there are points
`Φ(t_i)` in `ℝ^(n-1)` with `‖Φ(t_i) − Φ(t_j)‖ = √d_ij`. -/
theorem sqrt_embedding {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) :
    ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
      ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) := by
  obtain ⟨φ, hφ⟩ := sqrt_embedding_unrooted (T := unroot H) (w := unrootWeight H ℓ) ⟨H, hH, rfl⟩
    fun A _ => ⟨unrootWeight_nonneg hℓ A, unrootWeight_compl H ℓ A⟩
  exact ⟨φ, fun x y => by rw [hφ, rootedMetric_eq_treeMetric]⟩

/-- **Sequences that are a function of the tree** (`rem:function-of-tree`, p. 20): an embedding of
the sequences `s i` of the taxa in `ℝ^(n-1)` whose distances are the square roots of the tree
distances exists exactly when taxa with the same sequence are at distance `0`. -/
theorem exists_sequence_embedding_iff {α : Type*} {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) (s : X → α) :
    (∃ Φ : α → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ i j, dist (Φ (s i)) (Φ (s j)) = √(rootedMetric H ℓ i j)) ↔
      ∀ i j, s i = s j → rootedMetric H ℓ i j = 0 := by
  constructor
  · rintro ⟨Φ, hΦ⟩ i j hij
    have h := hΦ i j
    rw [hij, dist_self, eq_comm, Real.sqrt_eq_zero'] at h
    exact le_antisymm h (rootedMetric_nonneg hℓ i j)
  · intro hs
    obtain ⟨φ, hφ⟩ := sqrt_embedding hH hℓ
    classical
    let Φ : α → EuclideanSpace ℝ (Fin (Fintype.card X - 1)) := fun a =>
      if h : ∃ i, s i = a then φ h.choose else 0
    have hΦ : ∀ i, Φ (s i) = φ i := by
      intro i
      have h : ∃ i', s i' = s i := ⟨i, rfl⟩
      simp only [Φ, dite_eq_left h]
      have := hφ h.choose i
      rw [hs _ _ h.choose_spec, Real.sqrt_zero, dist_eq_zero] at this
      exact this
    exact ⟨Φ, fun i j => by rw [hΦ, hΦ, hφ]⟩

/-- **The reading of "sequences are a function of the tree"** (`rem:function-of-tree`, p. 20): taxa
with the same sequence are at distance `0` exactly when the tree distances are a function of the
sequences. -/
theorem distances_function_of_sequences_iff {α : Type*} {H : Finset (Finset X)}
    {ℓ : Finset X → ℝ} (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) (s : X → α) :
    (∃ g : α → α → ℝ, ∀ i j, rootedMetric H ℓ i j = g (s i) (s j)) ↔
      ∀ i j, s i = s j → rootedMetric H ℓ i j = 0 := by
  constructor
  · rintro ⟨g, hg⟩ i j hij
    rw [hg, ← hij, ← hg, rootedMetric_self]
  · intro hs
    obtain ⟨Φ, hΦ⟩ := (exists_sequence_embedding_iff hH hℓ s).2 hs
    refine ⟨fun a b => dist (Φ a) (Φ b) ^ 2, fun i j => ?_⟩
    show _ = dist (Φ (s i)) (Φ (s j)) ^ 2
    rw [hΦ, Real.sq_sqrt (rootedMetric_nonneg hℓ i j)]

omit [DecidableEq X] in
/-- The unweighted loss vanishes exactly at the embeddings that match the tree
. -/
theorem loss_eq_zero_iff {α : Type*} {k : ℕ} (d : X → X → ℝ) (s : X → α)
    (Φ : α → EuclideanSpace ℝ (Fin k)) :
    loss d s Φ = 0 ↔ ∀ i j, ‖Φ (s i) - Φ (s j)‖ = √(d i j) := by
  unfold loss
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

omit [DecidableEq X] in
/-- The loss of Eq. (1) vanishes exactly at the embeddings that match the tree, when distinct taxa
are at positive distance . -/
theorem weightedLoss_eq_zero_iff {α : Type*} {k : ℕ} {d : X → X → ℝ}
    (hd : ∀ i j, i ≠ j → 0 < d i j) (hd0 : ∀ i, d i i = 0) (s : X → α)
    (Φ : α → EuclideanSpace ℝ (Fin k)) :
    weightedLoss d s Φ = 0 ↔ ∀ i j, ‖Φ (s i) - Φ (s j)‖ = √(d i j) := by
  have hw : ∀ i j, 0 ≤ 1 / d i j := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rw [hd0, div_zero]
    · exact (one_div_pos.2 (hd i j h)).le
  unfold weightedLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun j => ?_
  rcases eq_or_ne i j with rfl | h
  · simp [hd0]
  · rw [mul_eq_zero, or_iff_right (one_div_pos.2 (hd i j h)).ne', pow_eq_zero_iff two_ne_zero,
      sub_eq_zero]

/-- **The minimum of the losses is `0`** (`rem:function-of-tree`, p. 20): for the paper's rooted
tree with positive branch lengths, and sequences of distinct taxa that differ, an embedding in
`ℝ^(n-1)` makes both losses `0`, their least possible value. -/
theorem exists_loss_eq_zero {α : Type*} {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {s : X → α}
    (hs : Function.Injective s) :
    ∃ Φ : α → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
      loss (rootedMetric H ℓ) s Φ = 0 ∧ weightedLoss (rootedMetric H ℓ) s Φ = 0 ∧
        ∀ Ψ : α → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
          0 ≤ loss (rootedMetric H ℓ) s Ψ ∧ 0 ≤ weightedLoss (rootedMetric H ℓ) s Ψ := by
  have hℓ' : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C := fun C hC hCu => (hℓ C hC hCu).le
  obtain ⟨Φ, hΦ⟩ := (exists_sequence_embedding_iff hH hℓ' s).2 fun i j hij => by
    rw [hs hij, rootedMetric_self]
  have hd : ∀ i j, i ≠ j → 0 < rootedMetric H ℓ i j := fun i j h => rootedMetric_pos hH hℓ h
  have hnorm : ∀ i j, ‖Φ (s i) - Φ (s j)‖ = √(rootedMetric H ℓ i j) := fun i j => by
    rw [← dist_eq_norm, hΦ]
  refine ⟨Φ, (loss_eq_zero_iff _ s Φ).2 hnorm,
    (weightedLoss_eq_zero_iff hd (rootedMetric_self H ℓ) s Φ).2 hnorm, fun Ψ => ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    exact one_div_nonneg.2 (rootedMetric_nonneg hℓ' i j)

omit [Fintype X] [DecidableEq X] in
/-- **The estimated distance** (`obj:estimated-distance`, p. 20): "the estimated distance of i and
j is `(‖Φ(s_i) − Φ(s_j)‖₂)²`"; at an embedding that matches the tree it is the tree distance. -/
theorem estimated_distance {α : Type*} {k : ℕ} {d : X → X → ℝ} (hd : ∀ i j, 0 ≤ d i j)
    (s : X → α) (Φ : α → EuclideanSpace ℝ (Fin k))
    (hΦ : ∀ i j, ‖Φ (s i) - Φ (s j)‖ = √(d i j)) (i j : X) :
    ‖Φ (s i) - Φ (s j)‖ ^ 2 = d i j := by
  rw [hΦ, Real.sq_sqrt (hd i j)]

end Depp
