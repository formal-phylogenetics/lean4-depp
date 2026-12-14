module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Metric
public import Depp.Basic.Analysis.InnerProductSpace.Configuration

/-!
# Layer and Rhodes (2017): the square root embedding of a metric tree

M. Layer, J. A. Rhodes, *Phylogenetic trees and Euclidean embeddings*, J. Math. Biol. 74 (2017)
99–111 (arXiv:1605.01039). Results are numbered as in the published version. Labels are those of the
paper's routes in lean4-layer2017, prefixed `layer2017:`.

Layer and Rhodes embed the nodes of a metric tree in `ℝ^E`, one coordinate for each edge `e`: with a
base node `v`, the `e`-coordinate of the image of a node `u` is `√w(e)` when `e` lies on the path
from `v` to `u`, and `0` otherwise (their Definition 1). DEPP uses the embedding of the taxa (the
leaves). Here a tree is given, as in `Phylogenetics`, by the sides of its splits (`T`, with edge
weights `w` that agree on the two sides of a split); the base node is a taxon `r`, and the edge of
the split `A | Aᶜ` is named by its side `A` away from `r`. That edge lies on the path from `r` to
`x` exactly when `x ∈ A`.

* `sqrtEmbedding T w r`: the square root embedding `Ψ_r` of the taxa (Definition 1).
* `lemma1`, `lemma1_ne_zero` (`layer2017:lem:posneglemma`): the coordinates of `Ψ(x) - Ψ(y)`.
* `theorem1` (`layer2017:thm:subpath`, its last claim): `‖Ψ(x) - Ψ(y)‖ = √d(x, y)`.
* `exists_configuration` (`layer2017:sec2:config`, the end of Section 2): there is a configuration
  of the taxa in `ℝ^(n-1)` with distances `√d(x, y)`.
* `theorem2` (`layer2017:thm:dimcor`): with positive edge lengths, the images of any `m` taxa span
  an affine space of dimension exactly `m - 1`.
* `card_le_of_configuration` (`layer2017:sec3:congruent`, the remark after Theorem 2): any
  configuration of the taxa in `ℝ^k` with these distances has `n ≤ k + 1`.

Layer and Rhodes state Lemma 1, Theorem 1 and Theorem 2 for all the nodes of the tree, internal ones
included; DEPP uses them for its taxa, which is what is formalized.
-/

@[expose] public noncomputable section

namespace External.LayerRhodes2017

open Finset Phylogenetics Module
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The edges of the tree `T`, each named by its side away from the base taxon `r`. -/
abbrev Edge (T : Finset (Finset X)) (r : X) : Type _ := {A : Finset X // A ∈ T ∧ r ∉ A}

/-- The `A`-coordinate of the square root embedding with base taxon `r` of the taxon `x`: `√w(A)`
when the edge `A` (named by its side away from `r`) lies on the path from `r` to `x`, and `0`
otherwise, including when `A` names no edge. -/
def sqrtCoord (T : Finset (Finset X)) (w : Finset X → ℝ) (r x : X) (A : Finset X) : ℝ :=
  if A ∈ T ∧ r ∉ A ∧ x ∈ A then √(w A) else 0

/-- **Definition 1** (Layer, Rhodes 2017): the square root embedding `Ψ_r` of the taxa of the tree
`T` with edge weights `w`, with base taxon `r`, in `ℝ^E`, one coordinate for each edge. -/
def sqrtEmbedding (T : Finset (Finset X)) (w : Finset X → ℝ) (r x : X) :
    EuclideanSpace ℝ (Edge T r) :=
  WithLp.toLp 2 fun e => sqrtCoord T w r x e.1

omit [Fintype X] in
theorem sqrtEmbedding_apply (T : Finset (Finset X)) (w : Finset X → ℝ) (r x : X) (e : Edge T r) :
    sqrtEmbedding T w r x e = if x ∈ e.1 then √(w e.1) else 0 := by
  simp [sqrtEmbedding, sqrtCoord, e.2.1, e.2.2]

omit [Fintype X] in
/-- **Lemma 1** (`layer2017:lem:posneglemma`), for taxa: the `e`-coordinate of `Ψ(x) - Ψ(y)` is
`√w(e)` when `e` is on the path from the base to `x` and not to `y`, `-√w(e)` in the opposite case,
and `0` otherwise. -/
theorem lemma1 (T : Finset (Finset X)) (w : Finset X → ℝ) (r x y : X) (e : Edge T r) :
    (sqrtEmbedding T w r x - sqrtEmbedding T w r y) e =
      (if x ∈ e.1 ∧ y ∉ e.1 then √(w e.1) else 0) -
        (if y ∈ e.1 ∧ x ∉ e.1 then √(w e.1) else 0) := by
  rw [PiLp.sub_apply, sqrtEmbedding_apply, sqrtEmbedding_apply]
  by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;> simp [hx, hy]

omit [Fintype X] in
/-- **Lemma 1** (`layer2017:lem:posneglemma`), its last claim, for taxa: with a positive length, the
`e`-coordinate of `Ψ(x) - Ψ(y)` is nonzero exactly when `e` lies on the path between `x` and
`y`. -/
theorem lemma1_ne_zero (T : Finset (Finset X)) (w : Finset X → ℝ) (r x y : X) (e : Edge T r)
    (he : 0 < w e.1) :
    (sqrtEmbedding T w r x - sqrtEmbedding T w r y) e ≠ 0 ↔
      (x ∈ e.1 ∧ y ∉ e.1) ∨ (y ∈ e.1 ∧ x ∉ e.1) := by
  rw [lemma1]
  have hs : 0 < √(w e.1) := Real.sqrt_pos.2 he
  by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;> simp [hx, hy, hs.ne']

/-- Summing over the sides of a tree closed under complement, with weights that agree on the two
sides of a split, the sides with a property are exchanged with their complements. -/
theorem sum_filter_compl {T : Finset (Finset X)} {w : Finset X → ℝ} (hT : ∀ A ∈ T, Aᶜ ∈ T)
    (hw : ∀ A ∈ T, w Aᶜ = w A) (P : Finset X → Prop) [DecidablePred P] :
    ∑ A ∈ T with P A, w A = ∑ A ∈ T with P Aᶜ, w A := by
  refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter] at hA ⊢
    exact ⟨hT A hA.1, by rw [compl_compl]; exact hA.2⟩
  · intro A hA
    simp only [mem_filter] at hA ⊢
    exact ⟨hT A hA.1, hA.2⟩
  · intro A _
    exact compl_compl A
  · intro A _
    exact compl_compl A
  · intro A hA
    simp only [mem_filter] at hA
    exact (hw A hA.1).symm

/-- The squared distance between `Ψ(x)` and `Ψ(y)`: the total length of the edges on the path
between `x` and `y`. -/
theorem dist_sq_sqrtEmbedding {T : Finset (Finset X)} {w : Finset X → ℝ} (hT : ∀ A ∈ T, Aᶜ ∈ T)
    (hw : ∀ A ∈ T, 0 ≤ w A ∧ w Aᶜ = w A) (r x y : X) :
    dist (sqrtEmbedding T w r x) (sqrtEmbedding T w r y) ^ 2 = treeMetric T w x y := by
  rw [EuclideanSpace.dist_sq_eq]
  -- by Lemma 1, the coordinates of `Ψ(x) - Ψ(y)` are `±√w(e)` on the path and `0` elsewhere
  have h1 : ∀ e : Edge T r, dist (sqrtEmbedding T w r x e) (sqrtEmbedding T w r y e) ^ 2 =
      if (x ∈ e.1 ∧ y ∉ e.1) ∨ (y ∈ e.1 ∧ x ∉ e.1) then w e.1 else 0 := by
    intro e
    rw [Real.dist_eq, sq_abs, ← PiLp.sub_apply, lemma1]
    have hw0 := (hw e.1 e.2.1).1
    by_cases hx : x ∈ e.1 <;> by_cases hy : y ∈ e.1 <;> simp [hx, hy, Real.sq_sqrt hw0]
  simp_rw [h1]
  rw [← Finset.sum_subtype (T.filter fun A => r ∉ A) (p := fun A => A ∈ T ∧ r ∉ A)
    (fun A => by simp) (fun A => if (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) then w A else 0)]
  rw [← Finset.sum_filter, Finset.filter_filter]
  -- split the separating sides away from `r` by which taxon they contain
  have hsplit : ∑ A ∈ T with r ∉ A ∧ ((x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)), w A =
      ∑ A ∈ T with (x ∈ A ∧ y ∉ A) ∧ r ∉ A, w A + ∑ A ∈ T with (y ∈ A ∧ x ∉ A) ∧ r ∉ A, w A := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext A
      simp only [mem_filter, mem_union]
      tauto
    · rw [Finset.disjoint_filter]
      intro A _ h1 h2
      exact h1.1.2 h2.1.1
  have htm : treeMetric T w x y = ∑ A ∈ T with (x ∈ A ∧ y ∉ A) ∧ r ∉ A, w A +
      ∑ A ∈ T with (x ∈ A ∧ y ∉ A) ∧ ¬ r ∉ A, w A := by
    rw [treeMetric, ← Finset.sum_filter_add_sum_filter_not (T.filter fun A => x ∈ A ∧ y ∉ A)
      (fun A => r ∉ A), Finset.filter_filter, Finset.filter_filter]
  rw [hsplit, htm]
  congr 1
  rw [sum_filter_compl hT (fun A hA => (hw A hA).2) (fun A => (y ∈ A ∧ x ∉ A) ∧ r ∉ A)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_compl, not_not]
  tauto

/-- **Theorem 1** (`layer2017:thm:subpath`), its last claim, for taxa: the distance between the images
of two taxa is the square root of their distance in the tree. -/
theorem theorem1 {T : Finset (Finset X)} {w : Finset X → ℝ} (hT : ∀ A ∈ T, Aᶜ ∈ T)
    (hw : ∀ A ∈ T, 0 ≤ w A ∧ w Aᶜ = w A) (r x y : X) :
    dist (sqrtEmbedding T w r x) (sqrtEmbedding T w r y) = √(treeMetric T w x y) := by
  rw [← dist_sq_sqrtEmbedding hT hw r x y, Real.sqrt_sq dist_nonneg]

/-- **The configuration in `ℝ^(n-1)`** (`layer2017:sec2:config`, the end of Section 2 of Layer and
Rhodes): the affine span of the images of the `n` taxa has dimension at most `n - 1`, so there is a
configuration of the taxa in `ℝ^(n-1)` whose distances are the square roots of the tree distances.
This is the configuration of de Vienne, Aguileta, Ollier (2011). -/
theorem exists_configuration {T : Finset (Finset X)} {w : Finset X → ℝ} (hT : ∀ A ∈ T, Aᶜ ∈ T)
    (hw : ∀ A ∈ T, 0 ≤ w A ∧ w Aᶜ = w A) :
    ∃ φ : X → EuclideanSpace ℝ (Fin (Fintype.card X - 1)),
      ∀ x y, dist (φ x) (φ y) = √(treeMetric T w x y) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨r⟩ := h
    obtain ⟨φ, hφ⟩ := exists_euclideanSpace_fin_dist_eq (sqrtEmbedding T w r)
    exact ⟨φ, fun x y => by rw [hφ, theorem1 hT hw]⟩

/-- A family of vectors of `ℝ^κ` in which each vector has a coordinate that is nonzero on it and
zero on the others is linearly independent. -/
theorem linearIndependent_of_private_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (k : ι → κ) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i j, v j (k i) = if j = i then c i else 0) : LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun u : EuclideanSpace ℝ κ => u (k i)) hg
  simp only [PiLp.zero_apply] at h
  rw [show (∑ j, g j • v j) (k i) = ∑ j, g j * v j (k i) by simp [Finset.sum_apply]] at h
  simp only [hv i, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact (mul_eq_zero.1 h).resolve_right (hc i)

/-- **Theorem 2** (`layer2017:thm:dimcor`), for taxa, as affine independence: with positive edge
lengths, the images of the taxa are affinely independent.

The argument is Layer and Rhodes': the coordinate of the pendant edge of a taxon `x` is nonzero at
`x` and constant on the other taxa, so `Ψ(x)` is not in the affine span of their images. Layer and
Rhodes remove the taxa one at a time, by induction; the same coordinates are used here for all the
taxa at once, in the vectors `Ψ(x) - Ψ(x₀)` from a fixed taxon `x₀`. -/
theorem theorem2_affineIndependent {T : Finset (Finset X)} {w : Finset X → ℝ}
    (hT : IsUnrootedTree T) (hw : ∀ A ∈ T, 0 < w A) (r : X) :
    AffineIndependent ℝ (sqrtEmbedding T w r) := by
  cases subsingleton_or_nontrivial X with
  | inl _ => exact affineIndependent_of_subsingleton ℝ _
  | inr hX =>
    have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff_nontrivial.2 hX
    have hS := (isUnrootedTree_iff h2 T).1 hT
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ x₀]
    -- the pendant edge of each taxon, named by its side away from `r`
    have hmem : ∀ x : X, (if x = r then ({x}ᶜ : Finset X) else {x}) ∈ T ∧
        r ∉ (if x = r then ({x}ᶜ : Finset X) else {x}) := by
      intro x
      split_ifs with h
      · subst h; exact ⟨hS.compl_mem _ (hS.singleton_mem x), by simp⟩
      · exact ⟨hS.singleton_mem x, by simpa [eq_comm] using h⟩
    refine linearIndependent_of_private_coord _ (fun i => ⟨_, hmem i⟩)
      (fun i => if (i : X) = r then -√(w {(i : X)}ᶜ) else √(w {(i : X)})) ?_ ?_
    · intro i
      split_ifs with h
      · exact neg_ne_zero.2 (Real.sqrt_pos.2 (hw _ (hS.compl_mem _ (hS.singleton_mem _)))).ne'
      · exact (Real.sqrt_pos.2 (hw _ (hS.singleton_mem _))).ne'
    · intro i j
      have hi := i.2
      simp only [vsub_eq_sub, PiLp.sub_apply, sqrtEmbedding_apply]
      by_cases hir : (i : X) = r
      · have hx₀ : x₀ ≠ r := fun h => hi (hir.trans h.symm)
        simp only [hir, ↓reduceIte, Finset.mem_compl, Finset.mem_singleton]
        by_cases hj : j = i
        · subst hj; simp [hir, hx₀]
        · have hjr : (j : X) ≠ r := fun h => hj (Subtype.ext (h.trans hir.symm))
          simp [hjr, hx₀, hj]
      · simp only [hir, ↓reduceIte, Finset.mem_singleton]
        by_cases hj : j = i
        · subst hj; simp [Ne.symm hi]
        · have hji : (j : X) ≠ i := fun h => hj (Subtype.ext h)
          simp [hji, Ne.symm hi, hj]

/-- **Theorem 2** (`layer2017:thm:dimcor`), for taxa: with positive edge lengths, the images of any `m`
taxa span an affine space of dimension exactly `m - 1`. -/
theorem theorem2 {T : Finset (Finset X)} {w : Finset X → ℝ} (hT : IsUnrootedTree T)
    (hw : ∀ A ∈ T, 0 < w A) (r : X) (L : Finset X) (hL : L.Nonempty) :
    finrank ℝ (vectorSpan ℝ (Set.range fun x : L => sqrtEmbedding T w r x)) = L.card - 1 := by
  have hai := (theorem2_affineIndependent hT hw r).comp_embedding
    (Function.Embedding.subtype (· ∈ L))
  have := hL.card_pos
  exact hai.finrank_vectorSpan (by simp; omega)

/-- **The configuration is essentially unique** (`layer2017:sec3:congruent`, the remark after Theorem 2
of Layer and Rhodes): any configuration of the taxa with these distances is the image of theirs by
an isometry, so it spans an affine space of dimension `n - 1` too. Hence a configuration in `ℝ^k`
needs `n ≤ k + 1`. -/
theorem card_le_of_configuration {T : Finset (Finset X)} {w : Finset X → ℝ}
    (hT : IsUnrootedTree T) (hw : ∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) {k : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin k)) (hφ : ∀ x y, dist (φ x) (φ y) = √(treeMetric T w x y)) :
    Fintype.card X ≤ k + 1 := by
  cases isEmpty_or_nonempty X with
  | inl _ => simp
  | inr h =>
    obtain ⟨r⟩ := h
    have hai := (theorem2_affineIndependent hT (fun A hA => (hw A hA).1) r).of_forall_dist_eq
      (q := φ) fun x y => by
        rw [hφ, theorem1 (fun A hA => hT.compl_mem hA)
          (fun A hA => ⟨(hw A hA).1.le, (hw A hA).2⟩)]
    calc Fintype.card X ≤ finrank ℝ (vectorSpan ℝ (Set.range φ)) + 1 := hai.card_le_finrank_succ
      _ ≤ finrank ℝ (EuclideanSpace ℝ (Fin k)) + 1 := by
          gcongr; exact Submodule.finrank_le _
      _ = k + 1 := by rw [finrank_euclideanSpace_fin]

end External.LayerRhodes2017
