module

public import Depp.Trees.Rooted
public import Depp.External.Buneman1974.FourPoint
public import Depp.External.JukesCantor1969.Consistency
public import Phylogenetics.Hierarchy.Counts

/-!
# Background on distance-based estimation

DEPP, *Background on Distance-Based Estimation* (p. 19): "Let T denote a rooted phylogenetic tree on
a set of n taxa {t_i} represented as leaves and each branch labeled with its length. The tree T
defines a distance matrix where each entry d_ij ∈ R+ is the path length between leaves i and j. A
distance matrix may or may not be equal to that of some tree, but when it does match a tree, it
matches a unique tree and is called additive (Buneman 1974)."

* `IsAdditive`: a distance matrix is additive when it is the matrix of an unrooted tree with
  positive edge lengths; `isAdditive_iff_rooted`: equivalently, of a rooted tree with positive
  branch lengths, like the paper's `T`.
* `exists_not_isAdditive` (`bg:not-all-additive`): a distance matrix need not be additive.
* `additive_unique` (`bg:additive-unique`): an additive matrix matches a unique unrooted tree with
  positive edge lengths. DEPP cites Buneman (1974), whose note proves the four-point
  characterization of the metrics of trees (`External.Buneman1974.theorem2`) but not the uniqueness;
  the proof is the library's (`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`, which it attributes to
  Buneman 1971).
* `rooted_not_unique` (`bg:rooted-not-unique`): the rooted tree is not unique: two rooted trees on three
  taxa, with different clusters and positive branch lengths, have the same distances. The distances
  determine the tree without its root.
* `jc_consistency` (`bg:jc-consistency`): "These distances can converge to additivity if computed
  under the correct statistical model. For example, under the Jukes and Cantor (1969) (JC) model,
  3/4 ln(1 − 4/3 h) [sic] asymptotically converges to additivity where h is the hamming distance
  between sequences." For sequences of independent sites that evolve under the Jukes–Cantor model on
  a rooted tree with positive branch lengths, the Jukes–Cantor distances `−3/4 ln(1 − 4/3 p)` of the
  proportions `p` of differing sites converge almost surely to the distances of the tree, which are
  additive. The formula as printed lacks the minus sign, and its `h` is the proportion of differing
  sites (the Hamming distance divided by the length of the sequences): of the Hamming distance itself,
  a count, the logarithm is undefined as soon as two sequences differ at a site.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics MeasureTheory ProbabilityTheory Filter Topology
open DeppChallenge (rootedMetric)
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A distance matrix is *additive* (p. 19) when it is the matrix of path lengths of an unrooted
tree with positive edge lengths. -/
def IsAdditive (δ : X → X → ℝ) : Prop :=
  ∃ (T : Finset (Finset X)) (w : Finset X → ℝ), IsUnrootedTree T ∧
    (∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) ∧ treeMetric T w = δ

/-- The matrices of the rooted trees with positive branch lengths are the additive ones. -/
theorem isAdditive_iff_rooted (δ : X → X → ℝ) :
    IsAdditive δ ↔ ∃ (H : Finset (Finset X)) (ℓ : Finset X → ℝ), IsHierarchy H ∧
      (∀ C ∈ H, C ≠ univ → 0 < ℓ C) ∧ rootedMetric H ℓ = δ := by
  constructor
  · rintro ⟨T, w, ⟨H, hH, rfl⟩, hw, rfl⟩
    -- the two branches below a root with two children share the length of their edge
    refine ⟨H, fun C => if Cᶜ ∈ H then w C / 2 else w C, hH, fun C hC hCu => ?_, ?_⟩
    · have hCT : C ∈ unroot H := mem_unroot.2 (Or.inl ⟨hC, hCu⟩)
      have := (hw C hCT).1
      dsimp only; split_ifs <;> positivity
    · funext x y
      rw [rootedMetric_eq_treeMetric]
      unfold treeMetric
      refine Finset.sum_congr rfl fun A hA => ?_
      have hAT := (mem_filter.1 hA).1
      have hAne : A ≠ univ := (counts_nonempty_of_mem_unroot hH hAT).2
      have hAcne : Aᶜ ≠ univ := by
        rw [Ne, compl_eq_univ_iff]; exact (counts_nonempty_of_mem_unroot hH hAT).1.ne_empty
      unfold unrootWeight
      have hwc := (hw A hAT).2
      rcases mem_unroot.1 hAT with ⟨h1, -⟩ | ⟨h1, -⟩
      · by_cases h2 : Aᶜ ∈ H
        · simp only [h1, h2, hAne, hAcne, compl_compl, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte, hwc]
          ring
        · simp [h1, h2, hAne]
      · by_cases h2 : A ∈ H
        · simp only [h1, h2, hAne, hAcne, compl_compl, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte, hwc]
          ring
        · simp [h1, h2, hAcne, hwc]
  · rintro ⟨H, ℓ, hH, hℓ, rfl⟩
    refine ⟨unroot H, unrootWeight H ℓ, ⟨H, hH, rfl⟩,
      fun A hA => ⟨unrootWeight_pos hℓ hA, unrootWeight_compl H ℓ A⟩, ?_⟩
    funext x y
    rw [rootedMetric_eq_treeMetric]

omit [Fintype X] in
/-- The tree distances satisfy the triangle inequality. -/
theorem treeMetric_triangle {T : Finset (Finset X)} {w : Finset X → ℝ} (hw : ∀ A ∈ T, 0 ≤ w A)
    (x y z : X) : treeMetric T w x z ≤ treeMetric T w x y + treeMetric T w y z := by
  unfold treeMetric
  calc ∑ A ∈ T with x ∈ A ∧ z ∉ A, w A
      ≤ ∑ A ∈ (T.filter fun A => x ∈ A ∧ y ∉ A) ∪ (T.filter fun A => y ∈ A ∧ z ∉ A), w A := by
        refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A hA _ => ?_
        · simp only [mem_filter, mem_union] at hA ⊢
          by_cases hy : y ∈ A
          · exact Or.inr ⟨hA.1, hy, hA.2.2⟩
          · exact Or.inl ⟨hA.1, hA.2.1, hy⟩
        · simp only [mem_union, mem_filter] at hA
          exact hw A (hA.elim (·.1) (·.1))
    _ ≤ _ := by
        rw [← sum_union_inter]
        refine le_add_of_nonneg_right (sum_nonneg fun A hA => ?_)
        simp only [mem_inter, mem_filter] at hA
        exact hw A hA.1.1

/-- **A distance matrix need not be additive** (`bg:not-all-additive`, p. 19: "A distance matrix may
or may not be equal to that of some tree"): on three taxa, the distances `d(0,1) = 3`,
`d(0,2) = d(1,2) = 1` violate the triangle inequality. -/
theorem exists_not_isAdditive : ∃ δ : Fin 3 → Fin 3 → ℝ, ¬ IsAdditive δ := by
  refine ⟨fun i j => if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3 else 1, ?_⟩
  rintro ⟨T, w, -, hw, h⟩
  have := treeMetric_triangle (T := T) (w := w) (fun A hA => (hw A hA).1.le) 0 2 1
  rw [h] at this
  norm_num at this

/-- **An additive matrix matches a unique tree** (`bg:additive-unique`, p. 19): an additive matrix is
the matrix of exactly one unrooted tree with positive edge lengths, and determines its edge
lengths. The proof is the library's theorem of uniqueness (attributed there to Buneman 1971). -/
theorem additive_unique {δ : X → X → ℝ} (hδ : IsAdditive δ) :
    ∃ T : Finset (Finset X), IsUnrootedTree T ∧
      (∃ w : Finset X → ℝ, (∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) ∧ treeMetric T w = δ) ∧
      ∀ (T' : Finset (Finset X)) (w' : Finset X → ℝ), IsUnrootedTree T' →
        (∀ A ∈ T', 0 < w' A ∧ w' Aᶜ = w' A) → treeMetric T' w' = δ →
          T' = T ∧ ∀ w : Finset X → ℝ, treeMetric T w = δ → (∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) →
            ∀ A ∈ T, w' A = w A := by
  obtain ⟨T, w, hT, hw, rfl⟩ := hδ
  refine ⟨T, hT, ⟨w, hw, rfl⟩, fun T' w' hT' hw' h => ?_⟩
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨rfl, -⟩ := Phylogenetics.TreeMetric.eq_of_treeMetric_eq hX hT hT' hw hw' h.symm
    refine ⟨rfl, fun w'' h'' hw'' A hA => ?_⟩
    exact ((Phylogenetics.TreeMetric.eq_of_treeMetric_eq hX hT hT hw' hw'' (h.trans h''.symm)).2 A hA)
  · -- with at most one taxon, a side and its complement cannot both be nonempty: the trees are empty
    have hempty : ∀ T₀ : Finset (Finset X), IsUnrootedTree T₀ → T₀ = ∅ := by
      intro T₀ hT₀
      refine eq_empty_of_forall_notMem fun A hA => hX ?_
      obtain ⟨a, ha⟩ := hT₀.nonempty_of_mem hA
      obtain ⟨b, hb⟩ := hT₀.nonempty_of_mem (hT₀.compl_mem hA)
      exact Fintype.one_lt_card_iff.2 ⟨a, b, fun h => mem_compl.1 hb (h ▸ ha)⟩
    rw [hempty T hT, hempty T' hT']
    exact ⟨rfl, fun _ _ _ A hA => absurd hA (notMem_empty A)⟩

/-- **The rooted tree is not unique** (`bg:rooted-not-unique`, on `bg:additive-unique`, p. 19): the
rooted trees `((0,1),2)` and `(0,(1,2))` on three taxa, with positive branch lengths, have the same
distances. -/
theorem rooted_not_unique : ∃ (H H' : Finset (Finset (Fin 3))) (ℓ ℓ' : Finset (Fin 3) → ℝ),
    IsHierarchy H ∧ IsHierarchy H' ∧ (∀ C ∈ H, C ≠ univ → 0 < ℓ C) ∧
      (∀ C ∈ H', C ≠ univ → 0 < ℓ' C) ∧ H ≠ H' ∧ rootedMetric H ℓ = rootedMetric H' ℓ' := by
  -- `((0,1),2)` with all branches of length 1, and `(0,(1,2))` with branches 1/2 above `0` and `12`
  refine ⟨{univ, {0}, {1}, {2}, {0, 1}}, {univ, {0}, {1}, {2}, {1, 2}}, fun _ => 1,
    fun C => if C = {0} ∨ C = {1, 2} then 1 / 2 else if C = {2} then 2 else 1,
    by unfold IsHierarchy; decide, by unfold IsHierarchy; decide, fun _ _ _ => one_pos,
    fun C _ _ => by dsimp only; split_ifs <;> norm_num, by decide, ?_⟩
  funext x y
  fin_cases x <;> fin_cases y <;>
    simp (config := {decide := true}) [rootedMetric, Finset.filter_insert,
      Finset.filter_singleton] <;> norm_num

/-- The length of the path between two taxa in the Jukes–Cantor model on a rooted tree is their
distance in the tree. -/
theorem pathLength_eq_rootedMetric (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (i j : X) :
    External.JukesCantor1969.pathLength H ℓ i j = rootedMetric H ℓ i j := by
  unfold External.JukesCantor1969.pathLength rootedMetric
  refine sum_bij' (fun e _ => e.1) (fun C hC => ⟨C, (mem_filter.1 hC).1, (mem_filter.1 hC).2.1⟩)
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨e.2.1, e.2.2, he⟩
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    exact hC.2.2

/-- **Claim** (`bg:jc-consistency`, p. 19): under the Jukes–Cantor model, the Jukes–Cantor distances
converge to additivity. For sequences of independent sites, each with the law of the Jukes–Cantor
model on the rooted tree `H` with positive branch lengths `ℓ`, the matrix of the tree is additive,
and almost surely, for every pair of taxa, the Jukes–Cantor distance `−3/4 ln(1 − 4/3 p_L)` of the
proportion `p_L` of the first `L` sites at which their sequences differ converges to their distance
in the tree as `L → ∞`.

Reading of the paper: the paper prints `3/4 ln(1 − 4/3 h)` with `h` the Hamming distance; the
statement has the minus sign, and `h` the proportion of differing sites. -/
theorem jc_consistency {H : Finset (Finset X)} {ℓ : Finset X → ℝ} (hH : IsHierarchy H)
    (hℓ : ∀ C ∈ H, C ≠ univ → 0 < ℓ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → X → Fin 4} (hσ : ∀ k, Measurable (σ k)) (hindep : iIndepFun σ P)
    (hlaw : ∀ k, P.map (σ k) = External.JukesCantor1969.siteLaw H ℓ) :
    IsAdditive (rootedMetric H ℓ) ∧ ∀ᵐ ω ∂P, ∀ i j,
      Tendsto (fun L => External.JukesCantor1969.jcDistance
        (External.JukesCantor1969.pDistance σ i j L ω)) atTop (𝓝 (rootedMetric H ℓ i j)) := by
  refine ⟨(isAdditive_iff_rooted _).2 ⟨H, ℓ, hH, hℓ, rfl⟩, ?_⟩
  filter_upwards [External.JukesCantor1969.jcDistance_tendsto hH
    (fun e => (hℓ e.1 e.2.1 e.2.2).le) hσ hindep hlaw] with ω hω i j
  rw [← pathLength_eq_rootedMetric]
  exact hω i j

end Depp
