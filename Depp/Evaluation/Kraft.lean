module

public import Depp.Defs
public import Phylogenetics.Hierarchy.Counts
public import Phylogenetics.Tree.Splits

/-!
# Kraft's equality for binary trees

In a rooted binary tree, the leaves at depth `d` (the number of branches from the root) carry the
weights `2^{-d}`, which sum to `1`. Seen from a taxon `q` of an unrooted binary tree, the other taxa,
at `e` branches from `q`, carry the weights `2^{-e}`, which sum to `1/2`; in a rooted binary tree,
whose root adds a branch to the paths through it, they sum to less than `1/2`.

* `sum_half_pow_depth`: Kraft's equality for a binary hierarchy.
* `sum_half_pow_splitCount`: the sum seen from a taxon of an unrooted binary tree.
* `sum_half_pow_branchCount_lt`: the sum seen from a taxon of a rooted binary tree.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics
open DeppChallenge (branchCount splitCount)
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The number of clusters of `H` that contain `x` and lie inside `A`: one more than the depth of
`x` in the subtree below `A`. -/
def depthIn (H : Finset (Finset X)) (A : Finset X) (x : X) : ℕ :=
  #{D ∈ H | x ∈ D ∧ D ⊆ A}

/-- Below a cluster `A = B ∪ C` of a hierarchy, the union of the disjoint clusters `B` and `C`, the
clusters containing a taxon `x ∈ B` are `A` and those below `B`. -/
theorem depthIn_eq_succ {H : Finset (Finset X)} (hH : IsHierarchy H) {A B C : Finset X}
    (hA : A ∈ H) (hB : B ∈ H) (hC : C ∈ H) (hBC : Disjoint B C) (hBCA : B ∪ C = A) {x : X}
    (hx : x ∈ B) : depthIn H A x = depthIn H B x + 1 := by
  have hCne := hH.2.2.1 C hC
  have hBA : B ⊆ A := hBCA ▸ subset_union_left
  have hAB : ¬ A ⊆ B := fun h => by
    obtain ⟨y, hy⟩ := hCne
    exact disjoint_left.1 hBC (h (hBCA ▸ mem_union_right _ hy)) hy
  have hset : H.filter (fun D => x ∈ D ∧ D ⊆ A) = insert A (H.filter fun D => x ∈ D ∧ D ⊆ B) := by
    ext D
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hD, hxD, hDA⟩
      by_cases hDA' : D = A
      · exact Or.inl hDA'
      refine Or.inr ⟨hD, hxD, ?_⟩
      rcases hH.2.2.2 D hD B hB with h | h | h
      · exact h
      · by_contra hDB
        obtain ⟨y, hyD, hyB⟩ := not_subset.1 hDB
        have hyC : y ∈ C := by
          have := hDA hyD
          rw [← hBCA, mem_union] at this
          exact this.resolve_left hyB
        rcases hH.2.2.2 D hD C hC with h' | h' | h'
        · obtain ⟨z, hz⟩ := hH.2.2.1 B hB
          exact disjoint_left.1 hBC hz (h' (h hz))
        · exact hDA' (subset_antisymm hDA (hBCA ▸ union_subset h h'))
        · exact disjoint_left.1 h' hyD hyC
      · exact absurd (disjoint_left.1 h hxD) (not_not.2 hx)
    · rintro (rfl | ⟨hD, hxD, hDB⟩)
      · exact ⟨hA, hBA hx, subset_refl _⟩
      · exact ⟨hD, hxD, hDB.trans hBA⟩
  unfold depthIn
  rw [hset, card_insert_of_notMem]
  simp only [mem_filter, not_and]
  exact fun _ _ => hAB

omit [Fintype X] in
theorem one_le_depthIn {H : Finset (Finset X)} {B : Finset X} (hB : B ∈ H) {x : X} (hx : x ∈ B) :
    1 ≤ depthIn H B x :=
  card_pos.2 ⟨B, mem_filter.2 ⟨hB, hx, subset_refl _⟩⟩

/-- **Kraft's equality** below a cluster `A` of a binary hierarchy. -/
theorem sum_half_pow_depthIn {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H) :
    ∀ n, ∀ A ∈ H, #A = n → ∑ x ∈ A, (1 / 2 : ℝ) ^ (depthIn H A x - 1) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hAn
  obtain ⟨a, ha⟩ := hH.1.2.2.1 A hA
  by_cases h1 : #A ≤ 1
  · have hAa : A = {a} :=
      eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => card_le_one.1 h1 b hb a ha⟩
    subst hAa
    have hd : depthIn H {a} a = 1 := by
      unfold depthIn
      rw [card_eq_one]
      refine ⟨{a}, ?_⟩
      ext D
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, hxD, hDa⟩
        exact subset_antisymm hDa (singleton_subset_iff.2 hxD)
      · rintro rfl
        exact ⟨hA, mem_singleton_self a, subset_refl _⟩
    rw [sum_singleton, hd]
    norm_num
  · obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := hH.2 A hA (by omega)
    have hBne := hH.1.2.2.1 B hB
    have hCne := hH.1.2.2.1 C hC
    have hcard : #B + #C = #A := by rw [← hBCA, card_union_of_disjoint hBC]
    have hBlt : #B < n := by have := hCne.card_pos; omega
    have hClt : #C < n := by have := hBne.card_pos; omega
    have hpart : ∀ (D : Finset X), D ∈ H → (∀ x ∈ D, depthIn H A x = depthIn H D x + 1) →
        #D < n → ∑ x ∈ D, (1 / 2 : ℝ) ^ (depthIn H A x - 1) = 1 / 2 := by
      intro D hD hkey hDlt
      calc ∑ x ∈ D, (1 / 2 : ℝ) ^ (depthIn H A x - 1)
          = ∑ x ∈ D, 1 / 2 * (1 / 2 : ℝ) ^ (depthIn H D x - 1) := sum_congr rfl fun x hx => by
            have := one_le_depthIn hD hx
            have hd : depthIn H A x - 1 = (depthIn H D x - 1) + 1 := by rw [hkey x hx]; omega
            rw [hd, pow_succ]
            ring
        _ = 1 / 2 * ∑ x ∈ D, (1 / 2 : ℝ) ^ (depthIn H D x - 1) := by rw [mul_sum]
        _ = 1 / 2 := by rw [ih _ hDlt D hD rfl, mul_one]
    have hsplit : ∑ x ∈ A, (1 / 2 : ℝ) ^ (depthIn H A x - 1) =
        ∑ x ∈ B, (1 / 2 : ℝ) ^ (depthIn H A x - 1) + ∑ x ∈ C, (1 / 2 : ℝ) ^ (depthIn H A x - 1) := by
      rw [← sum_union hBC, hBCA]
    rw [hsplit,
      hpart B hB (fun x hx => depthIn_eq_succ hH.1 hA hB hC hBC hBCA hx) hBlt,
      hpart C hC (fun x hx => depthIn_eq_succ hH.1 hA hC hB hBC.symm
        ((union_comm C B).trans hBCA) hx) hClt]
    norm_num

/-- **Kraft's equality** for a rooted binary tree: the leaves at depth `d` carry `2^{-d}`, where
the depth of `x` is the number of clusters containing `x` other than `X`. -/
theorem sum_half_pow_depth {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H) :
    ∑ x, (1 / 2 : ℝ) ^ (#{C ∈ H | x ∈ C} - 1) = 1 := by
  have h := sum_half_pow_depthIn hH (#(univ : Finset X)) univ hH.1.1 rfl
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  unfold depthIn
  congr 3
  ext D
  simp

/-- Seen from a taxon `q` of an unrooted binary tree on at least two taxa, the other taxa carry the
weights `2^{-e}`, `e` the number of edges between them and `q`, which sum to `1/2`. -/
theorem sum_half_pow_splitCount {T : Finset (Finset X)} (hT : Phylogenetics.IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (q : X) :
    ∑ i ∈ univ.erase q, (1 / 2 : ℝ) ^ splitCount T q i = 1 / 2 := by
  obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
  have hqu : ({q} : Finset X) ≠ univ := fun h => by
    have := congrArg card h; rw [card_singleton, card_univ] at this; omega
  have hq : ({q} : Finset X) ∈ unroot H := mem_unroot.2 (Or.inl ⟨hH.1.2.1 q, hqu⟩)
  obtain ⟨hG, hGu⟩ := counts_reroot_spec hH hX hq
  set G := counts_reroot (unroot H) {q} with hGdef
  have hK := sum_half_pow_depth hG
  have huniv : univ ∉ unroot H := fun h => (counts_nonempty_of_mem_unroot hH.1 h).2 rfl
  -- the clusters of `G` containing `q` are `X` and `{q}`
  have hdq : #{C ∈ G | q ∈ C} = 2 := by
    have : G.filter (fun C => q ∈ C) = {univ, {q}} := by
      ext C
      simp only [mem_filter, hGdef, counts_mem_reroot, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | ⟨-, h | h⟩, hqC⟩
        · exact Or.inl h
        · exact Or.inr (subset_antisymm h (singleton_subset_iff.2 hqC))
        · exact absurd (h hqC) (by simp)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, mem_univ q⟩
        · exact ⟨Or.inr ⟨hq, Or.inl (subset_refl _)⟩, mem_singleton_self q⟩
    rw [this, card_pair hqu.symm]
  -- the clusters of `G` containing `x ≠ q` are `X` and the sides of `T` containing `x` but not `q`
  have hdx : ∀ x, x ≠ q → #{C ∈ G | x ∈ C} - 1 = splitCount (unroot H) q x := by
    intro x hxq
    have hset : G.filter (fun C => x ∈ C) = insert univ ((unroot H).filter fun C => q ∉ C ∧ x ∈ C) := by
      ext C
      simp only [mem_filter, hGdef, counts_mem_reroot, mem_insert]
      constructor
      · rintro ⟨h | ⟨hC, h | h⟩, hxC⟩
        · exact Or.inl h
        · exact absurd (mem_singleton.1 (h hxC)) hxq
        · exact Or.inr ⟨hC, fun hqC => by simpa using h hqC, hxC⟩
      · rintro (rfl | ⟨hC, hqC, hxC⟩)
        · exact ⟨Or.inl rfl, mem_univ x⟩
        · refine ⟨Or.inr ⟨hC, Or.inr fun y hy => ?_⟩, hxC⟩
          simp only [mem_compl, mem_singleton]
          rintro rfl; exact hqC hy
    rw [hset, card_insert_of_notMem (fun h => huniv (mem_filter.1 h).1), Nat.add_sub_cancel,
      splitCount]
    refine card_nbij' compl compl ?_ ?_ ?_ ?_
    · intro C hC
      simp only [coe_filter, Set.mem_ofPred_eq] at hC ⊢
      exact ⟨compl_mem_unroot.2 hC.1, by simpa using hC.2.1, by simpa using hC.2.2⟩
    · intro C hC
      simp only [coe_filter, Set.mem_ofPred_eq] at hC ⊢
      exact ⟨compl_mem_unroot.2 hC.1, by simpa using hC.2.1, by simpa using hC.2.2⟩
    · intro C _; exact compl_compl C
    · intro C _; exact compl_compl C
  rw [← Finset.add_sum_erase _ _ (mem_univ q), hdq] at hK
  have : ∑ x ∈ univ.erase q, (1 / 2 : ℝ) ^ (#{C ∈ G | x ∈ C} - 1) =
      ∑ i ∈ univ.erase q, (1 / 2 : ℝ) ^ splitCount (unroot H) q i :=
    sum_congr rfl fun x hx => by rw [hdx x (ne_of_mem_erase hx)]
  rw [this] at hK
  linarith

/-- Seen from a taxon `q` of a rooted binary tree on at least two taxa, the other taxa carry the
weights `2^{-e}`, `e` the number of branches between them and `q`, which sum to less than `1/2`. -/
theorem sum_half_pow_branchCount_lt {H : Finset (Finset X)} (hH : Phylogenetics.IsBinaryHierarchy H)
    (hX : 2 ≤ Fintype.card X) (q : X) :
    ∑ i ∈ univ.erase q, (1 / 2 : ℝ) ^ branchCount H q i < 1 / 2 := by
  -- the branches between `q` and `i` map onto the edges of the unrooted tree between them; the two
  -- branches below the root map to one edge
  let f : Finset X → Finset X := fun C => if q ∈ C then C else Cᶜ
  have himage : ∀ i, (unroot H).filter (fun A => q ∈ A ∧ i ∉ A) =
      (H.filter fun C => C ≠ univ ∧ ((q ∈ C ∧ i ∉ C) ∨ (i ∈ C ∧ q ∉ C))).image f := by
    intro i
    ext A
    simp only [mem_filter, mem_image, f]
    constructor
    · rintro ⟨hA, hqA, hiA⟩
      rcases mem_unroot.1 hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨A, ⟨h1, h2, Or.inl ⟨hqA, hiA⟩⟩, by simp [hqA]⟩
      · refine ⟨Aᶜ, ⟨h1, h2, Or.inr ⟨by simpa using hiA, by simpa using hqA⟩⟩, ?_⟩
        simp [hqA]
    · rintro ⟨C, ⟨hC, hCu, hsep⟩, rfl⟩
      have hCmem : C ∈ unroot H := mem_unroot.2 (Or.inl ⟨hC, hCu⟩)
      by_cases hqC : q ∈ C
      · rw [ite_eq_left hqC]
        exact ⟨hCmem, hqC, hsep.elim (·.2) fun h => absurd hqC h.2⟩
      · rw [ite_eq_right hqC]
        exact ⟨compl_mem_unroot.2 hCmem, by simpa using hqC,
          by simpa using hsep.elim (fun h => absurd h.1 hqC) (·.1)⟩
  have hle : ∀ i, splitCount (unroot H) q i ≤ branchCount H q i := fun i => by
    rw [splitCount, branchCount, himage]
    exact card_image_le
  -- the two clusters below the root
  obtain ⟨B, hB, C, hC, hBC, hBCu⟩ := hH.2 univ hH.1.1 (by rwa [card_univ])
  have hBne := hH.1.2.2.1 B hB
  have hCne := hH.1.2.2.1 C hC
  have hBc : C = Bᶜ := by
    ext y
    simp only [mem_compl]
    constructor
    · intro hy hyB; exact disjoint_left.1 hBC hyB hy
    · intro hyB
      have := hBCu ▸ mem_univ y
      rw [mem_union] at this
      exact this.resolve_left hyB
  wlog hqB : q ∈ B generalizing B C
  · have hqC : q ∈ C := by rw [hBc]; simpa using hqB
    exact this C hC B hB hBC.symm (by rwa [union_comm]) hCne hBne
      (by rw [hBc, compl_compl]) hqC
  obtain ⟨i, hiC⟩ := hCne
  have hiB : i ∉ B := fun h => disjoint_left.1 hBC h hiC
  have hiq : i ≠ q := fun h => hiB (h ▸ hqB)
  have hlt : splitCount (unroot H) q i < branchCount H q i := by
    rw [splitCount, branchCount, himage]
    refine lt_of_le_of_ne card_image_le fun h => ?_
    have hinj := card_image_iff.1 h
    have hqC : q ∉ C := fun h => disjoint_left.1 hBC hqB h
    have hBu : B ≠ univ := fun h => hiB (h ▸ mem_univ i)
    have hCu : C ≠ univ := fun h => hqC (h ▸ mem_univ q)
    have hBmem : B ∈ (H.filter fun C => C ≠ univ ∧ ((q ∈ C ∧ i ∉ C) ∨ (i ∈ C ∧ q ∉ C))) :=
      mem_filter.2 ⟨hB, hBu, Or.inl ⟨hqB, hiB⟩⟩
    have hCmem : C ∈ (H.filter fun C => C ≠ univ ∧ ((q ∈ C ∧ i ∉ C) ∨ (i ∈ C ∧ q ∉ C))) :=
      mem_filter.2 ⟨hC, hCu, Or.inr ⟨hiC, hqC⟩⟩
    have hfeq : f B = f C := by
      simp only [f]
      rw [ite_eq_left hqB, ite_eq_right hqC, hBc, compl_compl]
    have hBC' : B = C := hinj hBmem hCmem hfeq
    exact hqC (hBC' ▸ hqB)
  have hT : Phylogenetics.IsBinaryTree (unroot H) := isBinaryTree_iff.2 ⟨H, hH, rfl⟩
  refine lt_of_lt_of_eq ?_ (sum_half_pow_splitCount hT hX q)
  refine Finset.sum_lt_sum (fun j _ => pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num) (hle j)) ⟨i, mem_erase.2 ⟨hiq, mem_univ i⟩,
      pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hlt⟩

end Depp
