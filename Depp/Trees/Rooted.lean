module

public import Depp.Defs
public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Metric

/-!
# The paper's rooted tree and its distances

DEPP's reference tree `T` is "a rooted phylogenetic tree on a set of n taxa represented as leaves
and each branch labeled with its length", and `d_ij` is "the path length between leaves i and j"
(p. 19). Here the rooted tree is a hierarchy `H` of `Phylogenetics` with branch lengths `ℓ` on its
non-root clusters, and its distances are `DeppChallenge.rootedMetric H ℓ`. The distances of a
rooted tree are those of its unrooted tree, in which the two branches below the root, if the root
has two children, merge into one edge.

* `unrootWeight H ℓ`: the lengths of the edges of the unrooted tree `unroot H`.
* `rootedMetric_eq_treeMetric`: the distances of the rooted tree are those of its unrooted tree.
* `unrootWeight_nonneg`, `unrootWeight_pos`, `unrootWeight_compl`: the lengths of the unrooted
  tree are nonnegative (positive) when the branch lengths are, and agree on the two sides of a
  split.
* `rootedMetric_pos`: with positive branch lengths, distinct taxa are at positive distance.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics
open DeppChallenge (rootedMetric)
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The length of the edge of the unrooted tree `unroot H` with side `A`: the length of the branch
above `A`, if `A` is a non-root cluster, plus that of the branch above `Aᶜ`, if `Aᶜ` is one. Both
are clusters only for the two clusters below a root with two children, whose branches merge into
one edge when the root is removed. -/
def unrootWeight (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (A : Finset X) : ℝ :=
  (if A ∈ H ∧ A ≠ univ then ℓ A else 0) + (if Aᶜ ∈ H ∧ Aᶜ ≠ univ then ℓ Aᶜ else 0)

theorem unrootWeight_compl (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (A : Finset X) :
    unrootWeight H ℓ Aᶜ = unrootWeight H ℓ A := by
  rw [unrootWeight, unrootWeight, compl_compl, add_comm]

theorem unrootWeight_nonneg {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) (A : Finset X) : 0 ≤ unrootWeight H ℓ A := by
  unfold unrootWeight
  refine add_nonneg ?_ ?_ <;> split_ifs with h <;> first | exact le_refl 0 | exact hℓ _ h.1 h.2

theorem unrootWeight_pos {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {A : Finset X} (hA : A ∈ unroot H) :
    0 < unrootWeight H ℓ A := by
  have h0 : ∀ B, 0 ≤ (if B ∈ H ∧ B ≠ univ then ℓ B else 0) := fun B => by
    split_ifs with h
    · exact (hℓ B h.1 h.2).le
    · exact le_rfl
  unfold unrootWeight
  rcases mem_unroot.1 hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left ⟨h1, h2⟩]
    exact add_pos_of_pos_of_nonneg (hℓ A h1 h2) (h0 _)
  · rw [ite_eq_left (show Aᶜ ∈ H ∧ Aᶜ ≠ univ from ⟨h1, h2⟩)]
    exact add_pos_of_nonneg_of_pos (h0 _) (hℓ _ h1 h2)

/-- Summing the first part of `unrootWeight` over sides of `unroot H` with a property is summing
the branch lengths over the non-root clusters with that property. -/
theorem sum_unroot_ite (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (Q : Finset X → Prop)
    [DecidablePred Q] :
    ∑ A ∈ unroot H with Q A, (if A ∈ H ∧ A ≠ univ then ℓ A else 0) =
      ∑ C ∈ H with C ≠ univ ∧ Q C, ℓ C := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_unroot]
  tauto

/-- The distances of a rooted tree are those of its unrooted tree. -/
theorem rootedMetric_eq_treeMetric (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (x y : X) :
    rootedMetric H ℓ x y = treeMetric (unroot H) (unrootWeight H ℓ) x y := by
  unfold treeMetric unrootWeight
  rw [Finset.sum_add_distrib, sum_unroot_ite H ℓ (fun A => x ∈ A ∧ y ∉ A)]
  have h2 : ∑ A ∈ unroot H with x ∈ A ∧ y ∉ A, (if Aᶜ ∈ H ∧ Aᶜ ≠ univ then ℓ Aᶜ else 0) =
      ∑ A ∈ unroot H with y ∈ A ∧ x ∉ A, (if A ∈ H ∧ A ≠ univ then ℓ A else 0) := by
    refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter] at hA ⊢
      exact ⟨compl_mem_unroot.2 hA.1, by simpa using hA.2.2, by simpa using hA.2.1⟩
    · intro A hA
      simp only [mem_filter] at hA ⊢
      exact ⟨compl_mem_unroot.2 hA.1, by simpa using hA.2.2, by simpa using hA.2.1⟩
    · intro A _; exact compl_compl A
    · intro A _; exact compl_compl A
    · intro A _; rfl
  rw [h2, sum_unroot_ite H ℓ (fun A => y ∈ A ∧ x ∉ A), rootedMetric, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [mem_filter, mem_union]
    tauto
  · rw [Finset.disjoint_filter]
    intro C _ h1 h2
    exact h1.2.2 h2.2.1

/-- With positive branch lengths, distinct taxa of a rooted tree are at positive distance: the
pendant branch of either separates them. -/
theorem rootedMetric_pos {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C) {x y : X} (hxy : x ≠ y) : 0 < rootedMetric H ℓ x y := by
  have hx : ({x} : Finset X) ∈ H := hH.2.1 x
  have hxu : ({x} : Finset X) ≠ univ := fun h => hxy (Finset.mem_singleton.1 (h ▸ mem_univ y)).symm
  have hmem : ({x} : Finset X) ∈ H.filter fun C =>
      C ≠ univ ∧ ((x ∈ C ∧ y ∉ C) ∨ (y ∈ C ∧ x ∉ C)) := by
    simp [hx, hxu, Ne.symm hxy]
  calc 0 < ℓ {x} := hℓ _ hx hxu
    _ ≤ rootedMetric H ℓ x y :=
      Finset.single_le_sum (fun C hC => (hℓ C (mem_filter.1 hC).1 (mem_filter.1 hC).2.1).le) hmem

theorem rootedMetric_nonneg {H : Finset (Finset X)} {ℓ : Finset X → ℝ}
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 ≤ ℓ C) (x y : X) : 0 ≤ rootedMetric H ℓ x y :=
  Finset.sum_nonneg fun C hC => hℓ C (Finset.mem_filter.1 hC).1 (Finset.mem_filter.1 hC).2.1

theorem rootedMetric_self (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (x : X) :
    rootedMetric H ℓ x x = 0 := by
  unfold rootedMetric
  exact Finset.sum_eq_zero fun C hC => by simp only [mem_filter] at hC; tauto

end Depp
