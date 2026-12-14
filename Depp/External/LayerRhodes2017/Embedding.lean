module

public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Metric
public import Layer2017.Features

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
included; DEPP uses them for its taxa, which is what is stated here.

lean4-layer2017, which this repository requires, formalizes the paper for a tree given as a graph,
for all its nodes (`Layer2017Challenge.sqrtEmbedding`). Theorem 2 and the remark after it are proved
from its theorems (`Layer2017.theorem2_affineIndependent`, `Layer2017.card_le_of_configuration`) on
the tree of `T` as a graph: rooted at `r`, the sides of `T` away from `r` form a laminar family,
whose graph (`Phylogenetics.SplitsEquivalence.lamGraph`) is a tree with one edge for each split
(`edgeEquiv`), and Layer and Rhodes' embedding of its nodes, at the labels of the taxa, is
`sqrtEmbedding T w r` with its coordinates renamed (`sqrtEmbedding_eq`). Lemma 1, Theorem 1 and the
configuration are stated for any family `T` of sides closed under complement, with nonnegative
lengths, which need not be a tree, and are proved by Layer and Rhodes' arguments.
-/

@[expose] public noncomputable section

namespace External.LayerRhodes2017

open Finset Phylogenetics Module
open Phylogenetics.SplitsEquivalence (IsLaminar LamNode lamRoot lamGraph lamGraph_adj
  lamGraph_isTree lam_reachable_deleteEdges_iff exists_covBy_of_ne_root le_lamRoot)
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

/-! ### The tree of a split family, as a graph

Rooted at the taxon `r`, the sides of the splits of `T` that avoid `r` form a laminar family. Its
graph (`Phylogenetics.SplitsEquivalence.lamGraph`), whose nodes are these sides and `X` and whose
edges join each side to the least node above it, is a tree, with one edge for each of these sides
(`edgeEquiv`). With the length of each split on its edge, Layer and Rhodes' embedding of the nodes
of this tree, with the root `X` as base node, is at the label of a taxon `x` the embedding
`sqrtEmbedding T w r x`, its coordinates renamed (`sqrtEmbedding_eq`). -/

/-- The sides of the splits of `T` that avoid the taxon `r`, as sets. -/
def awaySides (T : Finset (Finset X)) (r : X) : Set (Set X) :=
  {S | ∃ A ∈ T, r ∉ A ∧ (A : Set X) = S}

theorem isLaminar_awaySides {T : Finset (Finset X)} (hT : IsUnrootedTree T) (r : X) :
    IsLaminar (awaySides T r) where
  nonempty := by
    rintro _ ⟨A, hA, -, rfl⟩
    exact Finset.coe_nonempty.2 (hT.nonempty_of_mem hA)
  comparable := by
    rintro _ ⟨A, hA, hrA, rfl⟩ _ ⟨B, hB, hrB, rfl⟩
    rcases hT.compatible hA hB with h | h | h | h
    · exact Or.inr (Or.inl (Finset.coe_subset.2 h))
    · exact Or.inr (Or.inr (Finset.coe_subset.2 h))
    · exact Or.inl (Finset.disjoint_coe.2 h)
    · have hr := h ▸ Finset.mem_univ r
      rw [Finset.mem_union] at hr
      exact absurd hr (by tauto)

variable {T : Finset (Finset X)} {r : X}

/-- The node of the tree of `T` for the edge `A`: the side `A`. -/
def edgeNode (A : Edge T r) : LamNode (awaySides T r) :=
  ⟨A.1, Or.inl ⟨A.1, A.2.1, A.2.2, rfl⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem edgeNode_ne_root (A : Edge T r) : edgeNode A ≠ lamRoot _ := fun h => by
  have h' : ((A.1 : Finset X) : Set X) = Set.univ := congrArg Subtype.val h
  exact A.2.2 (Finset.mem_coe.1 (h' ▸ Set.mem_univ r))

/-- The node just above the node `a` of the tree of `T`, when `a` is not the root. -/
def parent (a : LamNode (awaySides T r)) : LamNode (awaySides T r) :=
  if h : a = lamRoot _ then a else (exists_covBy_of_ne_root h).choose

omit [DecidableEq X] in
theorem covBy_parent {a : LamNode (awaySides T r)} (h : a ≠ lamRoot _) : a ⋖ parent a := by
  simp only [parent, h, ↓reduceDIte]
  exact (exists_covBy_of_ne_root h).choose_spec

/-- The edge of the tree of `T` for the split with side `A` away from `r`: from the node `A` to the
node just above it. -/
def toEdge (A : Edge T r) : (lamGraph (awaySides T r)).edgeSet :=
  ⟨s(edgeNode A, parent (edgeNode A)),
    (SimpleGraph.mem_edgeSet _).2 (lamGraph_adj.2 (Or.inl (covBy_parent (edgeNode_ne_root A))))⟩

/-- The tree of `T` has one edge for each split. -/
theorem toEdge_bijective (hT : IsUnrootedTree T) :
    Function.Bijective (toEdge (T := T) (r := r)) := by
  have hL := isLaminar_awaySides hT r
  have : Nonempty X := ⟨r⟩
  refine ⟨fun A B h => ?_, fun e => ?_⟩
  · have hA := covBy_parent (edgeNode_ne_root A)
    have hB := covBy_parent (edgeNode_ne_root B)
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Finset.coe_injective (congrArg Subtype.val h₁))
    · have k₁ : edgeNode A < edgeNode B := by rw [← h₂]; exact hA.lt
      have k₂ : edgeNode B < edgeNode A := by rw [h₁]; exact hB.lt
      exact absurd k₁ k₂.not_gt
  · -- an edge joins a node `a` to the node `b` just above it, and `a` is a side avoiding `r`
    suffices key : ∀ a b : LamNode (awaySides T r), a ⋖ b →
        ∃ A : Edge T r, (toEdge A : Sym2 (LamNode (awaySides T r))) = s(a, b) by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        rcases lamGraph_adj.1 ((SimpleGraph.mem_edgeSet _).1 he) with hab | hba
        · obtain ⟨A, hA⟩ := key a b hab
          exact ⟨A, Subtype.ext hA⟩
        · obtain ⟨A, hA⟩ := key b a hba
          exact ⟨A, Subtype.ext (hA.trans Sym2.eq_swap)⟩
    intro a b hab
    have ha : a ≠ lamRoot _ := fun h => hab.lt.not_ge (h ▸ le_lamRoot b)
    obtain ⟨A, hA, hrA, hAa⟩ : a.1 ∈ awaySides T r := a.2.resolve_right fun h => ha (Subtype.ext h)
    have hnode : edgeNode ⟨A, hA, hrA⟩ = a := Subtype.ext hAa
    refine ⟨⟨A, hA, hrA⟩, ?_⟩
    change s(edgeNode _, parent (edgeNode _)) = _
    rw [hnode, hL.covBy_unique (covBy_parent ha) hab]

/-- The edges of the tree of `T`, named by the sides of their splits away from `r`. -/
def edgeEquiv (hT : IsUnrootedTree T) : Edge T r ≃ (lamGraph (awaySides T r)).edgeSet :=
  Equiv.ofBijective toEdge (toEdge_bijective hT)

/-- The length of an edge of the tree of `T`: the length of its split. -/
def edgeWeight (hT : IsUnrootedTree T) (w : Finset X → ℝ) (e : Sym2 (LamNode (awaySides T r))) :
    ℝ :=
  if h : e ∈ (lamGraph (awaySides T r)).edgeSet then w ((edgeEquiv hT).symm ⟨e, h⟩).1 else 0

theorem edgeWeight_toEdge (hT : IsUnrootedTree T) (w : Finset X → ℝ) (A : Edge T r) :
    edgeWeight hT w (toEdge A).1 = w A.1 := by
  simp only [edgeWeight, (toEdge A).2, ↓reduceDIte, Subtype.coe_eta]
  congr 2
  exact (edgeEquiv hT).symm_apply_apply A

theorem edgeWeight_pos (hT : IsUnrootedTree T) {w : Finset X → ℝ} (hw : ∀ A ∈ T, 0 < w A) :
    ∀ e ∈ (lamGraph (awaySides T r)).edgeSet, 0 < edgeWeight hT w e := by
  intro e he
  simp only [edgeWeight, he, ↓reduceDIte]
  exact hw _ ((edgeEquiv hT).symm ⟨e, he⟩).2.1

/-- The edge of the split with side `A` away from `r` is on the path from the root to the label of
the taxon `x` exactly when `x ∈ A`. -/
theorem mem_pathEdges_toEdge (hT : IsUnrootedTree T) (A : Edge T r) (x : X) :
    (toEdge A : Sym2 (LamNode (awaySides T r))) ∈ Layer2017Challenge.pathEdges
      (lamGraph (awaySides T r)) (lamRoot _) ((isLaminar_awaySides hT r).label x) ↔ x ∈ A.1 := by
  have hL := isLaminar_awaySides hT r
  have : Nonempty X := ⟨r⟩
  have hroot : ¬ lamRoot _ ≤ edgeNode A := fun h =>
    edgeNode_ne_root A (le_antisymm (le_lamRoot _) h)
  rw [Layer2017.mem_pathEdges_iff (lamGraph_isTree hL), and_iff_right (toEdge A).2]
  change ¬ ((lamGraph _).deleteEdges {s(edgeNode A, parent (edgeNode A))}).Reachable _ _ ↔ _
  rw [lam_reachable_deleteEdges_iff hL (covBy_parent (edgeNode_ne_root A)), hL.label_le_iff]
  simp only [hroot, false_iff, not_not]
  exact Finset.mem_coe

/-- Layer and Rhodes' embedding of the nodes of the tree of `T`, with the root as base node, at the
label of a taxon: its coordinate at the edge of the split with side `A` is that of
`sqrtEmbedding T w r`. -/
theorem sqrtEmbedding_apply_toEdge (hT : IsUnrootedTree T) (w : Finset X → ℝ) (x : X)
    (A : Edge T r) :
    Layer2017Challenge.sqrtEmbedding (lamGraph (awaySides T r)) (edgeWeight hT w) (lamRoot _)
      ((isLaminar_awaySides hT r).label x) (toEdge A) = sqrtEmbedding T w r x A := by
  rw [Layer2017.sqrtEmbedding_apply, sqrtEmbedding_apply, edgeWeight_toEdge]
  have h := mem_pathEdges_toEdge hT A x
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (h.1 h₁) h₂
  · exact absurd (h.2 h₂) h₁
  · rfl

/-- `sqrtEmbedding T w r` is Layer and Rhodes' embedding of the nodes of the tree of `T`, with the
root as base node, at the labels of the taxa, with its coordinates renamed by `edgeEquiv`. -/
theorem sqrtEmbedding_eq (hT : IsUnrootedTree T) (w : Finset X → ℝ) (x : X) :
    sqrtEmbedding T w r x = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (edgeEquiv hT).symm
      (Layer2017Challenge.sqrtEmbedding (lamGraph (awaySides T r)) (edgeWeight hT w) (lamRoot _)
        ((isLaminar_awaySides hT r).label x)) := by
  ext A
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp only [Equiv.piCongrLeft', Equiv.symm_symm, Equiv.coe_fn_mk]
  exact (sqrtEmbedding_apply_toEdge hT w x A).symm

/-- On at least two taxa, distinct taxa have distinct labels in the tree of `T`: the label of a
taxon `y ≠ r` is the side `{y}`, and that of `r` is the root. -/
theorem label_injective (hT : IsUnrootedTree T) (h2 : 2 ≤ Fintype.card X) :
    Function.Injective (isLaminar_awaySides hT r).label := by
  have hL := isLaminar_awaySides hT r
  have hS := hT.isSplitFamily h2
  have : Nonempty X := ⟨r⟩
  have key : ∀ y, y ≠ r → (hL.label y).1 = {y} := by
    intro y hy
    let s : LamNode (awaySides T r) :=
      ⟨{y}, Or.inl ⟨{y}, hS.singleton_mem y, by simpa [eq_comm] using hy, by simp⟩⟩
    have hle : hL.label y ≤ s := hL.label_le_iff.2 (Set.mem_singleton y)
    exact (hL.node_nonempty _).subset_singleton_iff.1 (Subtype.coe_le_coe.2 hle)
  intro x y hxy
  by_cases hy : y = r
  · by_cases hx : x = r
    · rw [hx, hy]
    · have hm := hL.mem_label y
      rw [← hxy, key x hx] at hm
      exact hm.symm
  · have hm := hL.mem_label x
    rw [hxy, key y hy] at hm
    exact hm

/-- The tree distance between the labels of two taxa in the tree of `T` is the tree metric of
`T`. -/
theorem treeDist_label (hT : IsUnrootedTree T) {w : Finset X → ℝ}
    (hw : ∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) (x y : X) :
    Layer2017Challenge.treeDist (lamGraph (awaySides T r)) (edgeWeight hT w)
      ((isLaminar_awaySides hT r).label x) ((isLaminar_awaySides hT r).label y) =
      treeMetric T w x y := by
  have hL := isLaminar_awaySides hT r
  have : Nonempty X := ⟨r⟩
  have hwG := edgeWeight_pos hT (r := r) fun A hA => (hw A hA).1
  have h := Layer2017.dist_sqrtEmbedding (lamGraph_isTree hL) hwG (lamRoot _) (hL.label x)
    (hL.label y)
  rw [← Real.sq_sqrt (Layer2017.treeDist_nonneg hwG _ _), ← h,
    ← dist_sq_sqrtEmbedding (fun A hA => hT.compl_mem hA)
      (fun A hA => ⟨(hw A hA).1.le, (hw A hA).2⟩) r,
    sqrtEmbedding_eq hT w x, sqrtEmbedding_eq hT w y, LinearIsometryEquiv.dist_map]

/-- **Theorem 2** (`layer2017:thm:dimcor`), for taxa, as affine independence: with positive edge
lengths, the images of the taxa are affinely independent.

Proved from lean4-layer2017's Theorem 2 for the nodes of a tree
(`Layer2017.theorem2_affineIndependent`), on the tree of `T`, at the labels of the taxa
(`sqrtEmbedding_eq`). -/
theorem theorem2_affineIndependent {T : Finset (Finset X)} {w : Finset X → ℝ}
    (hT : IsUnrootedTree T) (hw : ∀ A ∈ T, 0 < w A) (r : X) :
    AffineIndependent ℝ (sqrtEmbedding T w r) := by
  cases subsingleton_or_nontrivial X with
  | inl _ => exact affineIndependent_of_subsingleton ℝ _
  | inr hX =>
    have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff_nontrivial.2 hX
    have hL := isLaminar_awaySides hT r
    -- Layer and Rhodes' Theorem 2 for the nodes of the tree of `T`, at the labels of the taxa
    have h := (Layer2017.theorem2_affineIndependent (lamGraph_isTree hL) (edgeWeight_pos hT hw)
      (lamRoot _) univ).comp_embedding
        ⟨fun x => ⟨hL.label x, mem_univ _⟩,
          fun x y h => label_injective hT h2 (congrArg Subtype.val h)⟩
    -- with its coordinates renamed, this is the embedding of the taxa
    let f := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (edgeEquiv (r := r) hT).symm
    have h' := h.map' f.toLinearEquiv.toLinearMap.toAffineMap f.injective
    convert h' using 1
    funext x
    exact sqrtEmbedding_eq hT w x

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
needs `n ≤ k + 1`.

Proved from lean4-layer2017's statement for the nodes of a tree
(`Layer2017.card_le_of_configuration`), on the tree of `T`, at the labels of the taxa, whose tree
distances are the tree metric of `T` (`treeDist_label`). -/
theorem card_le_of_configuration {T : Finset (Finset X)} {w : Finset X → ℝ}
    (hT : IsUnrootedTree T) (hw : ∀ A ∈ T, 0 < w A ∧ w Aᶜ = w A) {k : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin k)) (hφ : ∀ x y, dist (φ x) (φ y) = √(treeMetric T w x y)) :
    Fintype.card X ≤ k + 1 := by
  cases subsingleton_or_nontrivial X with
  | inl _ =>
    have := Fintype.card_le_one_iff_subsingleton.2 ‹Subsingleton X›
    omega
  | inr hX =>
    obtain ⟨r⟩ : Nonempty X := inferInstance
    have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff_nontrivial.2 hX
    have hL := isLaminar_awaySides hT r
    -- the labels of the taxa, and the configuration that `φ` gives them
    let L := univ.map ⟨hL.label, label_injective hT h2⟩
    have hpre : ∀ a : L, ∃ x, hL.label x = a := fun a => by
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 a.2
      exact ⟨x, hx⟩
    have h := Layer2017.card_le_of_configuration (lamGraph_isTree hL)
      (edgeWeight_pos hT fun A hA => (hw A hA).1) L (fun a => φ (hpre a).choose) fun a b => by
        rw [hφ, ← treeDist_label hT hw, (hpre a).choose_spec, (hpre b).choose_spec]
    simpa [L] using h

end External.LayerRhodes2017
