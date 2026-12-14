module

public import Mathlib

/-!
# DEPP (Jiang, Balaban, Zhu, Mirarab 2023): the statements of record

Y. Jiang, M. Balaban, Q. Zhu, S. Mirarab, *DEPP: Deep Learning Enables Extending Species Trees
using Single Genes*, Systematic Biology 72(1) (2023) 17–34, <https://doi.org/10.1093/sysbio/syac031>.

DEPP trains a neural network `Φ` that embeds the sequences of the taxa of a reference tree in `ℝ^k`
so that Euclidean distances match the square roots of tree distances, and places queries with the
distances it computes. The paper has no numbered results; its mathematical claims are statements in
running text. The main ones are stated here, with `sorry` proofs, in Mathlib's vocabulary (the
definitions are in the block below, copied from `Depp/Defs.lean`); the library states and proves
the others, and the report, `docs/Depp/REPORT.md`, lists them all.

* `sqrt_embedding`: for any rooted tree with nonnegative branch lengths on `n` taxa there are points
  in `ℝ^(n-1)` whose distances are the square roots of the tree distances (de Vienne, Aguileta,
  Ollier 2011, which DEPP cites through their 2012 paper; Layer, Rhodes 2017).
* `exists_sequence_embedding_iff`: an embedding of the taxa's sequences with these distances exists
  exactly when taxa with equal sequences are at distance `0`.
* `card_sub_one_le_of_sqrt_embedding`, `not_sqrt_embedding_after_insertion`: with positive branch
  lengths the embedding needs `n − 1` dimensions, so after a query is inserted the `n + 1` taxa no
  longer embed in `ℝ^(n-1)`, while the `n` reference taxa do.
* `exists_loss_eq_zero_iff`: DEPP's loss, Eq. (1), can be made `0` in `ℝ^k` exactly when the
  sequences of distinct taxa differ and `k ≥ n − 1`.
* `rooted_not_unique`: two different rooted trees with positive branch lengths can have the same
  distances (the paper says a matching tree is unique; that holds for the unrooted tree only).
* `defaultEmbeddingSize_spec`: the default size `2^⌊½ log₂(100n)⌋` is `10√n` rounded down to a power
  of `2`.
* `subsampleSize_tendsto`: the number `m = n / log^{0.1}(n)` satisfies `m → ∞` and `m/n → 0`.
* `hgt_sum_ge_seventeen`, `hgt_sum_ge_seventeen_unrooted`: in a binary species tree, the numbers of
  branches from a taxon to any five others sum to at least `17`; `hgt_sum_eq_seventeen`: an unrooted
  binary tree on six taxa attains `17`. `hgt_sum_ge_eighteen`, `hgt_sum_ge_eighteen_unrooted`: the
  sum is at least `18` in a rooted binary tree, and in an unrooted binary tree with seven taxa or
  more; `hgt_sum_eq_eighteen`, `hgt_sum_eq_eighteen_unrooted`: both bounds are attained.

## Conventions

* The taxa form a finite type `X`, with `n = Fintype.card X`.
* A rooted tree is the set `H` of its clusters (`IsHierarchy`), with the length `ℓ C` of the branch
  above each cluster `C ≠ X`; `rootedMetric H ℓ x y` is the length of the path between `x` and `y`,
  and `branchCount H x y` its number of branches. An unrooted tree is the set `T` of the sides of its
  splits; `splitCount T x y` is the number of its edges between `x` and `y`.
* The sequence of taxon `i` is `s i`, in any type `α`; `Φ : α → ℝ^k` is the embedding. `weightedLoss`
  is Eq. (1), `Σ_{i,j} (1/d_ij)(‖Φ(s_i) − Φ(s_j)‖ − √d_ij)²`, with Lean's `1/0 = 0` on the diagonal.
* `subsampleSize` uses the natural logarithm; the paper says that `m` sites are masked, and the
  theorem of Politis, Romano, Wolf (1999) that motivates `m` makes it the number of sites kept.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DeppChallenge

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A rooted binary tree on `X`, given by its clusters: a hierarchy in which every cluster with at
least two taxa is the union of two disjoint clusters. -/
def IsBinaryHierarchy (H : Finset (Finset X)) : Prop :=
  IsHierarchy H ∧ ∀ A ∈ H, 2 ≤ #A → ∃ B ∈ H, ∃ C ∈ H, Disjoint B C ∧ B ∪ C = A

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H` strictly
contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The unrooted tree of a rooted tree `H`: the sides of the splits induced by its non-root
clusters. -/
def unroot (H : Finset (Finset X)) : Finset (Finset X) :=
  H.erase univ ∪ (H.erase univ).image compl

/-- A binary unrooted tree on `X`, given by the sides of its splits: it has a binary rooting, in
which every cluster with at least two taxa has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- The path length between the taxa `x` and `y` in the rooted tree `H` with branch lengths `ℓ`:
the total length of the branches above the clusters that contain exactly one of them. -/
def rootedMetric (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (x y : X) : ℝ :=
  ∑ C ∈ H with C ≠ univ ∧ ((x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)), ℓ C

/-- The number of branches between the taxa `x` and `y` in the rooted tree `H`: the clusters
`C ≠ X` that contain exactly one of them. -/
def branchCount (H : Finset (Finset X)) (x y : X) : ℕ :=
  #{C ∈ H | C ≠ univ ∧ ((x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C))}

/-- The number of branches between the taxa `x` and `y` in the unrooted tree `T`, given by the sides
of its splits: the sides that contain `x` and not `y`, one for each split separating them. -/
def splitCount (T : Finset (Finset X)) (x y : X) : ℕ :=
  #{A ∈ T | x ∈ A ∧ y ∉ A}

/-- DEPP's loss, Eq. (1): the squared differences between the Euclidean distances of the embedded
sequences and the square roots of the tree distances, over all ordered pairs of taxa, the pair
`(i, j)` weighted by `1 / d i j`. -/
def weightedLoss {α : Type*} {k : ℕ} (d : X → X → ℝ) (s : X → α)
    (Φ : α → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i, ∑ j, 1 / d i j * (‖Φ (s i) - Φ (s j)‖ - √(d i j)) ^ 2

/-- DEPP's default embedding size for a reference tree with `n` taxa: `2 ^ ⌊½ log₂ (100 n)⌋`. -/
def defaultEmbeddingSize (n : ℕ) : ℕ :=
  2 ^ ⌊(1 / 2 : ℝ) * Real.logb 2 (100 * n)⌋₊

/-- The number `m = n / log^{0.1}(n)` that DEPP sets for its subsampling of a sequence of `n` sites
(p. 21), with the natural logarithm (the paper names no base; the limits below hold in any base).
The paper says that `m` sites are masked; Theorem 2.2.1 of Politis, Romano, Wolf (1999), which
motivates the choice, and the factor `√(m/n)` take `m` to be the number of sites kept, the size of
the subsample, which is the reading here. -/
def subsampleSize (n : ℝ) : ℝ :=
  n / Real.log n ^ (0.1 : ℝ)

end DeppChallenge
-- END SHARED DEFINITIONS

namespace DeppChallenge

open Finset Filter Topology
open scoped Classical

/-- **The square root embedding** (de Vienne et al. 2011; Layer, Rhodes 2017; DEPP p. 20). -/
theorem sqrt_embedding {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    {ℓ : Finset X → ℝ} (hH : IsHierarchy H) (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) :
    ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
      ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) := by
  sorry

/-- **An embedding of the sequences** (DEPP p. 20): it exists exactly when taxa with equal sequences
are at distance `0`. -/
theorem exists_sequence_embedding_iff {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}
    {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) (s : X → α) :
    (∃ Φ : α → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ i j, dist (Φ (s i)) (Φ (s j)) = √(rootedMetric H ℓ i j)) ↔
      ∀ i j, s i = s j → rootedMetric H ℓ i j = 0 := by
  sorry

/-- **The embedding needs `n − 1` dimensions** (DEPP p. 20; Layer, Rhodes 2017, Theorem 3.1). -/
theorem card_sub_one_le_of_sqrt_embedding {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {k : ℕ} (φ : X → EuclideanSpace ℝ (Fin k))
    (hφ : ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y)) : Fintype.card X - 1 ≤ k := by
  sorry

/-- **No guarantee after the query is inserted** (DEPP p. 20): the reference taxa embed in
`ℝ^(n-1)`, the reference taxa and the query (`none`) do not. -/
theorem not_sqrt_embedding_after_insertion {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {H : Finset (Finset (Option X))} {ℓ : Finset (Option X) → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) :
    (∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ (some x) (some y))) ∧
      ¬ ∃ φ : Option X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
        ∀ x y, dist (φ x) (φ y) = √(rootedMetric H ℓ x y) := by
  sorry

/-- **When the loss of Eq. (1) can vanish** (DEPP p. 20). -/
theorem exists_loss_eq_zero_iff {X : Type*} [Fintype X] [DecidableEq X] {α : Type*}
    {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) (s : X → α) (k : ℕ) :
    (∃ Φ : α → EuclideanSpace ℝ (Fin k), weightedLoss (rootedMetric H ℓ) s Φ = 0) ↔
      Function.Injective s ∧ Fintype.card X - 1 ≤ k := by
  sorry

/-- **The rooted tree is not determined by its distances** (DEPP p. 19): `((0,1),2)` and
`(0,(1,2))`, with positive branch lengths, have the same distances. -/
theorem rooted_not_unique : ∃ (H H' : Finset (Finset (Fin 3))) (ℓ ℓ' : Finset (Fin 3) → ℝ),
    IsHierarchy H ∧ IsHierarchy H' ∧ (∀ C ∈ H, C ≠ univ → 0 < ℓ C) ∧
      (∀ C ∈ H', C ≠ univ → 0 < ℓ' C) ∧ H ≠ H' ∧ rootedMetric H ℓ = rootedMetric H' ℓ' := by
  sorry

/-- **The default embedding size** (DEPP p. 20): `2^⌊½ log₂(100n)⌋` is `10√n` rounded down to a
power of `2`. -/
theorem defaultEmbeddingSize_spec {n : ℕ} (hn : 1 ≤ n) :
    (defaultEmbeddingSize n : ℝ) ≤ 10 * √n ∧ 10 * √n < 2 * defaultEmbeddingSize n := by
  sorry

/-- **The subsample size** (DEPP pp. 21–22): `m = n / log^{0.1}(n)` tends to infinity and is a
vanishing fraction of `n`, as Theorem 2.2.1 of Politis, Romano, Wolf (1999) requires of the size of
a subsample. -/
theorem subsampleSize_tendsto :
    Tendsto (fun n : ℕ => subsampleSize n) atTop atTop ∧
      Tendsto (fun n : ℕ => subsampleSize n / n) atTop (𝓝 0) := by
  sorry

/-- **The sum is at least 17** (DEPP p. 23), in a rooted binary species tree. -/
theorem hgt_sum_ge_seventeen {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    (hH : IsBinaryHierarchy H) {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) :
    17 ≤ ∑ i ∈ N, branchCount H q i := by
  sorry

/-- **The sum is at least 17** (DEPP p. 23), in an unrooted binary species tree. -/
theorem hgt_sum_ge_seventeen_unrooted {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset (Finset X)} (hT : IsBinaryTree T) {q : X} {N : Finset X} (hq : q ∉ N)
    (hN : N.card = 5) : 17 ≤ ∑ i ∈ N, splitCount T q i := by
  sorry

/-- The value `17` is attained, by an unrooted binary tree on six taxa. -/
theorem hgt_sum_eq_seventeen : ∃ T : Finset (Finset (Fin 6)), IsBinaryTree T ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), splitCount T 0 i = 17 := by
  sorry

/-- In a rooted binary tree the sum is at least 18. -/
theorem hgt_sum_ge_eighteen {X : Type*} [Fintype X] [DecidableEq X] {H : Finset (Finset X)}
    (hH : IsBinaryHierarchy H) {q : X} {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) :
    18 ≤ ∑ i ∈ N, branchCount H q i := by
  sorry

/-- In an unrooted binary tree with seven taxa or more the sum is at least 18. -/
theorem hgt_sum_ge_eighteen_unrooted {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (hX : 7 ≤ Fintype.card X) {q : X}
    {N : Finset X} (hq : q ∉ N) (hN : N.card = 5) : 18 ≤ ∑ i ∈ N, splitCount T q i := by
  sorry

/-- The value `18` is attained, by a rooted binary tree on six taxa. -/
theorem hgt_sum_eq_eighteen : ∃ H : Finset (Finset (Fin 6)), IsBinaryHierarchy H ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), branchCount H 0 i = 18 := by
  sorry

/-- The value `18` is attained, by an unrooted binary tree on seven taxa. -/
theorem hgt_sum_eq_eighteen_unrooted : ∃ T : Finset (Finset (Fin 7)), IsBinaryTree T ∧
    ∑ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)), splitCount T 0 i = 18 := by
  sorry

end DeppChallenge
