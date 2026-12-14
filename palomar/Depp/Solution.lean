module

public import Depp.Bridge
public import Depp.Embedding.Dimension
public import Depp.Embedding.Size
public import Depp.Uncertainty
public import Depp.Evaluation.HGT
public import Depp.Background

/-!
# DEPP (Jiang, Balaban, Zhu, Mirarab 2023): the proofs of the statements of record

Restates each theorem of `Depp.Challenge` word for word, in the namespace `DeppChallenge`, and
proves it from the library. The Challenge's definitions are those of `Depp.Defs`, which the library
uses directly, or whose agreement with those of `Phylogenetics` is proved in `Depp.Bridge` by
`Iff.rfl`. It is the entry point of the library.
-/

@[expose] public noncomputable section

namespace DeppChallenge

open Finset Filter Topology
open scoped Classical

/-- **The square root embedding** (de Vienne et al. 2011; Layer, Rhodes 2017; DEPP p. 20). -/
theorem sqrt_embedding {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    {ℓ : Finset X → ℝ} (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) :
    ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
      ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) :=
  Depp.sqrt_embedding hH hℓ

/-- **An embedding of the sequences** (DEPP p. 20): it exists exactly when taxa with equal sequences
are at distance `0`. -/
theorem exists_sequence_embedding_iff {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}
    {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) (s : X → α) :
    (∃ Φ : α → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ i j, dist (Φ (s i)) (Φ (s j)) = √(rootedMetric H ℓ i j)) ↔
      ∀ i j, s i = s j → rootedMetric H ℓ i j = 0 :=
  Depp.exists_sequence_embedding_iff hH hℓ s

/-- **The embedding needs `n − 1` dimensions** (DEPP p. 20; Layer, Rhodes 2017, Theorem 3.1). -/
theorem card_sub_one_le_of_sqrt_embedding {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {k : ℕ} (φ : X → EuclideanSpace ℝ (Fin k))
    (hφ : ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y)) : Fintype.card X - 1 ≤ k :=
  Depp.card_sub_one_le_of_sqrt_embedding hH hℓ φ hφ

/-- **No guarantee after the query is inserted** (DEPP p. 20): the reference taxa embed in
`ℝ^(n-1)`, the reference taxa and the query (`none`) do not. -/
theorem not_sqrt_embedding_after_insertion {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {H : Finset (Finset (Option X))} {ℓ : Finset (Option X) → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) :
    (∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ (some x) (some y))) ∧
      ¬ ∃ φ : Option X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) :=
  Depp.not_sqrt_embedding_after_insertion hH hℓ

/-- **When the loss of Eq. (1) can vanish** (DEPP p. 20). -/
theorem exists_loss_eq_zero_iff {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}
    {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) (s : X → α) (k : ℕ) :
    (∃ Φ : α → EuclideanSpace ℝ (Fin k), weightedLoss (rootedMetric H ℓ) s Φ = 0) ↔
      Function.Injective s ∧ Fintype.card X - 1 ≤ k :=
  Depp.exists_loss_eq_zero_iff hH hℓ s k

/-- **The rooted tree is not determined by its distances** (DEPP p. 19): `((0,1),2)` and
`(0,(1,2))`, with positive branch lengths, have the same distances. -/
theorem rooted_not_unique : ∃ (H H' : Finset (Finset (Fin 3))) (ℓ ℓ' : Finset (Fin 3) → ℝ),
    IsHierarchy H ∧ IsHierarchy H' ∧ (∀ C ∈ H, C ≠ univ → 0 < ℓ C) ∧
      (∀ C ∈ H', C ≠ univ → 0 < ℓ' C) ∧ H ≠ H' ∧ rootedMetric H ℓ = rootedMetric H' ℓ' :=
  Depp.rooted_not_unique

/-- **The default embedding size** (DEPP p. 20): `2^⌊½ log₂(100n)⌋` is `10√n` rounded down to a
power of `2`. -/
theorem defaultEmbeddingSize_spec {n : ℕ} (hn : 1 ≤ n) :
    (defaultEmbeddingSize n : ℝ) ≤ 10 * √n ∧ 10 * √n < 2 * defaultEmbeddingSize n :=
  Depp.defaultEmbeddingSize_spec hn

/-- **The subsample size** (DEPP pp. 21–22): `m = n / log^{0.1}(n)` tends to infinity and is a
vanishing fraction of `n`, as Theorem 2.2.1 of Politis, Romano, Wolf (1999) requires of the size of
a subsample. -/
theorem subsampleSize_tendsto :
    Tendsto (fun n : ℕ => subsampleSize n) atTop atTop ∧
      Tendsto (fun n : ℕ => subsampleSize n / n) atTop (𝓝 0) :=
  ⟨Depp.subsampleSize_tendsto_atTop, Depp.subsampleSize_div_tendsto_zero⟩

/-- **The sum is at least 17** (DEPP p. 23), in a rooted binary species tree. -/
theorem hgt_sum_ge_seventeen {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    (hH : IsBinaryHierarchy H) {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) :
    17 ≤ ∑ i ∈ N, branchCount H q i :=
  Depp.hgt_sum_ge_seventeen hH hq hN

/-- **The sum is at least 17** (DEPP p. 23), in an unrooted binary species tree. -/
theorem hgt_sum_ge_seventeen_unrooted {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset (Finset X)} (hT : IsBinaryTree T) {q : X} {N : Finset X} (hq : q ∉ N)
    (hN : N.card = 5) : 17 ≤ ∑ i ∈ N, splitCount T q i :=
  Depp.hgt_sum_ge_seventeen_unrooted hT hq hN

/-- The value `17` is attained, by an unrooted binary tree on six taxa. -/
theorem hgt_sum_eq_seventeen : ∃ T : Finset (Finset (Fin 6)), IsBinaryTree T ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), splitCount T 0 i = 17 :=
  Depp.hgt_sum_eq_seventeen

/-- In a rooted binary tree the sum is at least 18. -/
theorem hgt_sum_ge_eighteen {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    (hH : IsBinaryHierarchy H) {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) :
    18 ≤ ∑ i ∈ N, branchCount H q i :=
  Depp.hgt_sum_ge_eighteen hH hq hN

/-- In an unrooted binary tree with seven taxa or more the sum is at least 18. -/
theorem hgt_sum_ge_eighteen_unrooted {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (hX : 7 ≤ Fintype.card X) {q : X}
    {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 18 ≤ ∑ i ∈ N, splitCount T q i :=
  Depp.hgt_sum_ge_eighteen_unrooted hT hX hq hN

/-- The value `18` is attained, by a rooted binary tree on six taxa. -/
theorem hgt_sum_eq_eighteen : ∃ H : Finset (Finset (Fin 6)), IsBinaryHierarchy H ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), branchCount H 0 i = 18 :=
  Depp.hgt_sum_eq_eighteen

/-- The value `18` is attained, by an unrooted binary tree on seven taxa. -/
theorem hgt_sum_eq_eighteen_unrooted : ∃ T : Finset (Finset (Fin 7)), IsBinaryTree T ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)), splitCount T 0 i = 18 :=
  Depp.hgt_sum_eq_eighteen_unrooted

end DeppChallenge
