module

public import Depp.External.LayerRhodes2017.Embedding

/-!
# Inserting a leaf into a Layer–Rhodes embedding

DEPP, *Embedding size* (p. 20): "However, we note that, in LR embeddings, adding a leaf would
require simply dividing one of the n−1 dimensions into two dimensions, leaving the rest of the
embeddings intact."

Layer and Rhodes' embedding has one coordinate for each edge of the tree
(`External.LayerRhodes2017.sqrtEmbedding`). Inserting a new taxon `q` on the edge `e` of a tree
with positive edge lengths divides `e` into two edges, of lengths `a` and `b` with
`a + b = w(e)`, and adds the pendant edge of `q`, of length `c`. In the embedding of the new tree,
with the same base taxon `r`, the old taxa keep their coordinate on every other edge; their
coordinate `√w(e)` or `0` on `e` becomes the pair `(√a, √b)` or `(0, 0)`, a fixed unit vector of
the plane of the two halves times the old coordinate; and their coordinate on the new pendant edge
is `0`. So the `e`-dimension is divided into two, the rest of the embedding is intact, and one
more dimension, on which the old taxa are `0`, is added for the pendant edge of `q`.

The taxa of the new tree are `Option X`, with the new taxon `none`. The tree `T` is given by the
sides of its splits, and the edge `e` by its side `A` away from the base taxon `r`.

* `liftSide A B`: the side `B` of an old split, with `none` added when the edge `A` is on that side.
* `insertLeaf T A`, `insertWeight w A a b c`: the new tree and its edge lengths.
* `insertLeaf_isUnrootedTree`, `insertWeight_pos`, `insertWeight_compl`: the new tree is a tree,
  with positive edge lengths that agree on the two sides of a split.
* `edges_insertLeaf`: the edges of the new tree, named by their sides away from `r`.
* `lr_insertion` (`rem:lr-insertion`): the coordinates of the old taxa in the new embedding.
-/

@[expose] public noncomputable section

namespace Depp

open Finset Phylogenetics External.LayerRhodes2017
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The side `B` of a split of `T`, after the new taxon `none` is inserted on the edge with side
`A`: it gets `none` when the edge `A` lies on its side, that is, when `A ⊆ B` or `Aᶜ ⊆ B`. -/
def liftSide (A B : Finset X) : Finset (Option X) :=
  if A ⊆ B ∨ Aᶜ ⊆ B then insert none (B.map Function.Embedding.some)
  else B.map Function.Embedding.some

/-- The tree `T` with the new taxon `none` inserted on the edge with side `A`: the other splits of
`T`, lifted; the two halves of the edge `A`, with sides `A` (the half next to the taxa of `A`) and
`A ∪ {none}`; and the pendant edge of `none`. -/
def insertLeaf (T : Finset (Finset X)) (A : Finset X) : Finset (Finset (Option X)) :=
  (T.filter fun B => B ≠ A ∧ B ≠ Aᶜ).image (liftSide A) ∪
    {A.map Function.Embedding.some, (A.map Function.Embedding.some)ᶜ,
      insert none (A.map Function.Embedding.some), (insert none (A.map Function.Embedding.some))ᶜ,
      {none}, {none}ᶜ}

/-- The edge lengths of `insertLeaf T A`: `a` for the half of the edge `A` next to the taxa of `A`,
`b` for the other half, `c` for the pendant edge of `none`, and the length in `T` for the other
edges. -/
def insertWeight (w : Finset X → ℝ) (A : Finset X) (a b c : ℝ) (S : Finset (Option X)) : ℝ :=
  if S = A.map Function.Embedding.some ∨ S = (A.map Function.Embedding.some)ᶜ then a
  else if S = insert none (A.map Function.Embedding.some) ∨
      S = (insert none (A.map Function.Embedding.some))ᶜ then b
  else if S = {none} ∨ S = {none}ᶜ then c
  else w (univ.filter fun x => some x ∈ S)

/-! ### Sides of splits on the taxa with the new one -/

/-- The old taxa in a set of taxa of the new tree. -/
def oldPart (S : Finset (Option X)) : Finset X :=
  univ.filter fun x => some x ∈ S

theorem mem_oldPart {S : Finset (Option X)} {x : X} : x ∈ oldPart S ↔ some x ∈ S := by
  simp [oldPart]

omit [Fintype X] in
theorem some_mem_map_some {B : Finset X} {x : X} :
    some x ∈ B.map Function.Embedding.some ↔ x ∈ B := by
  simp

omit [Fintype X] in
theorem none_notMem_map_some (B : Finset X) : none ∉ B.map Function.Embedding.some := by
  simp

theorem some_mem_liftSide {A B : Finset X} {x : X} : some x ∈ liftSide A B ↔ x ∈ B := by
  unfold liftSide; split_ifs <;> simp

theorem none_mem_liftSide {A B : Finset X} : none ∈ liftSide A B ↔ (A ⊆ B ∨ Aᶜ ⊆ B) := by
  unfold liftSide; split_ifs with h <;> simp [h]

/-- Two sets are *compatible* when they are nested, disjoint or cover everything; that is, when one
of the four patterns (in the first and not the second, in the second and not the first, in both, in
neither) does not occur. -/
theorem compatible_iff {α : Type*} [Fintype α] [DecidableEq α] {S S' : Finset α} :
    (S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S' ∨ S ∪ S' = univ) ↔
      ¬ ((∃ o ∈ S, o ∉ S') ∧ (∃ o ∈ S', o ∉ S) ∧ (∃ o ∈ S, o ∈ S') ∧ (∃ o, o ∉ S ∧ o ∉ S')) := by
  constructor
  · rintro (h | h | h | h) ⟨⟨o1, h1, h1'⟩, ⟨o2, h2, h2'⟩, ⟨o3, h3, h3'⟩, ⟨o4, h4, h4'⟩⟩
    · exact h1' (h h1)
    · exact h2' (h h2)
    · exact disjoint_left.1 h h3 h3'
    · have := h ▸ mem_univ o4
      rw [mem_union] at this
      exact this.elim h4 h4'
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    refine h ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨o, ho, ho'⟩ := not_subset.1 h1; exact ⟨o, ho, ho'⟩
    · obtain ⟨o, ho, ho'⟩ := not_subset.1 h2; exact ⟨o, ho, ho'⟩
    · obtain ⟨o, ho, ho'⟩ := not_disjoint_iff.1 h3; exact ⟨o, ho, ho'⟩
    · obtain ⟨o, ho⟩ := (Finset.eq_univ_iff_forall.not.1 h4) |> not_forall.1
      rw [mem_union, not_or] at ho
      exact ⟨o, ho⟩

/-- Two sets whose membership depends only on the class of a point, among three classes, are
compatible: the four patterns would need four classes. -/
theorem compatible_of_classes {α : Type*} [Fintype α] [DecidableEq α] {S S' : Finset α}
    (κ : α → Fin 3) (h : ∀ o o', κ o = κ o' → ((o ∈ S ↔ o' ∈ S) ∧ (o ∈ S' ↔ o' ∈ S'))) :
    S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S' ∨ S ∪ S' = univ := by
  rw [compatible_iff]
  rintro ⟨⟨o1, h1, h1'⟩, ⟨o2, h2, h2'⟩, ⟨o3, h3, h3'⟩, ⟨o4, h4, h4'⟩⟩
  have ne : ∀ o o', (o ∈ S ↔ o' ∉ S) ∨ (o ∈ S' ↔ o' ∉ S') → κ o ≠ κ o' := fun o o' hne heq => by
    have := h o o' heq; tauto
  have h12 := ne o1 o2 (by tauto)
  have h13 := ne o1 o3 (by tauto)
  have h14 := ne o1 o4 (by tauto)
  have h23 := ne o2 o3 (by tauto)
  have h24 := ne o2 o4 (by tauto)
  have h34 := ne o3 o4 (by tauto)
  have := (κ o1).isLt; have := (κ o2).isLt; have := (κ o3).isLt; have := (κ o4).isLt
  rw [Ne, Fin.ext_iff] at h12 h13 h14 h23 h24 h34
  omega

/-- The sides of the two halves of the edge `A` and of the new pendant edge: their membership depends
only on whether a taxon is new, in `A`, or in `Aᶜ`. -/
def IsSpecial (A : Finset X) (S : Finset (Option X)) : Prop :=
  ∀ x y : X, (x ∈ A ↔ y ∈ A) → (some x ∈ S ↔ some y ∈ S)

theorem compatible_of_isSpecial {A : Finset X} {S S' : Finset (Option X)} (hS : IsSpecial A S)
    (hS' : IsSpecial A S') : S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S' ∨ S ∪ S' = univ := by
  classical
  refine compatible_of_classes (fun o => match o with
    | none => 0
    | some x => if x ∈ A then 1 else 2) fun o o' hoo' => ?_
  cases o with
  | none =>
    cases o' with
    | none => exact ⟨Iff.rfl, Iff.rfl⟩
    | some y => simp only at hoo'; split_ifs at hoo' <;> simp at hoo'
  | some x =>
    cases o' with
    | none => simp only at hoo'; split_ifs at hoo' <;> simp at hoo'
    | some y =>
      have hxy : x ∈ A ↔ y ∈ A := by
        simp only at hoo'
        split_ifs at hoo' with hx hy hy <;> simp_all
      exact ⟨hS x y hxy, hS' x y hxy⟩


/-! ### The new tree is a tree -/

section Facts

variable {T : Finset (Finset X)} {A : Finset X}

/-- The sides of the new tree: the lifted sides of the other splits of `T`, and the six sides of the
two halves of `A` and of the new pendant edge. -/
theorem mem_insertLeaf {S : Finset (Option X)} :
    S ∈ insertLeaf T A ↔ (∃ B ∈ T, (B ≠ A ∧ B ≠ Aᶜ) ∧ liftSide A B = S) ∨
      S = A.map Function.Embedding.some ∨ S = (A.map Function.Embedding.some)ᶜ ∨
      S = insert none (A.map Function.Embedding.some) ∨
      S = (insert none (A.map Function.Embedding.some))ᶜ ∨ S = {none} ∨ S = {none}ᶜ := by
  simp only [insertLeaf, mem_union, mem_image, mem_filter, mem_insert, mem_singleton, and_assoc]

theorem oldPart_liftSide (B : Finset X) : oldPart (liftSide A B) = B := by
  ext x; rw [mem_oldPart, some_mem_liftSide]

theorem oldPart_lower : oldPart (A.map Function.Embedding.some) = A := by
  ext x; simp [oldPart]

theorem oldPart_lower_compl : oldPart (A.map Function.Embedding.some)ᶜ = Aᶜ := by
  ext x; simp [oldPart]

theorem oldPart_upper : oldPart (insert none (A.map Function.Embedding.some)) = A := by
  ext x; simp [oldPart]

theorem oldPart_upper_compl : oldPart (insert none (A.map Function.Embedding.some))ᶜ = Aᶜ := by
  ext x; simp [oldPart]

theorem oldPart_none : oldPart ({none} : Finset (Option X)) = ∅ := by
  ext x; simp [oldPart]

theorem oldPart_none_compl : oldPart ({none} : Finset (Option X))ᶜ = univ := by
  ext x; simp [oldPart]

/-- Sets of taxa of the new tree are related as their old parts are, when the new taxon allows. -/
theorem compatible_of_oldPart {S S' : Finset (Option X)}
    (h : (oldPart S ⊆ oldPart S' ∧ (none ∈ S → none ∈ S')) ∨
      (oldPart S' ⊆ oldPart S ∧ (none ∈ S' → none ∈ S)) ∨
      (Disjoint (oldPart S) (oldPart S') ∧ ¬ (none ∈ S ∧ none ∈ S')) ∨
      (oldPart S ∪ oldPart S' = univ ∧ (none ∈ S ∨ none ∈ S'))) :
    S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S' ∨ S ∪ S' = univ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl fun o ho => ?_
    cases o with
    | none => exact h2 ho
    | some x => exact mem_oldPart.1 (h1 (mem_oldPart.2 ho))
  · refine Or.inr (Or.inl fun o ho => ?_)
    cases o with
    | none => exact h2 ho
    | some x => exact mem_oldPart.1 (h1 (mem_oldPart.2 ho))
  · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun o ho ho' => ?_)))
    cases o with
    | none => exact h2 ⟨ho, ho'⟩
    | some x => exact disjoint_left.1 h1 (mem_oldPart.2 ho) (mem_oldPart.2 ho')
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun o => ?_)))
    rw [mem_union]
    cases o with
    | none => exact h2
    | some x =>
      have := h1 ▸ mem_univ x
      rw [mem_union, mem_oldPart, mem_oldPart] at this
      exact this

variable (hS : IsSplitFamily T) (hA : A ∈ T)
include hS hA

theorem not_lift_of_subset {B : Finset X} (hBA' : B ≠ A) (hBA : B ⊆ A) : ¬ (A ⊆ B ∨ Aᶜ ⊆ B) := by
  rintro (h | h)
  · exact hBA' (subset_antisymm hBA h)
  · obtain ⟨y, hy⟩ := hS.compl_nonempty A hA
    exact mem_compl.1 hy (hBA (h hy))

theorem not_lift_of_disjoint {B : Finset X} (hBA' : B ≠ Aᶜ) (hBA : Disjoint B A) :
    ¬ (A ⊆ B ∨ Aᶜ ⊆ B) := by
  rintro (h | h)
  · obtain ⟨y, hy⟩ := hS.nonempty A hA
    exact disjoint_left.1 hBA (h hy) hy
  · exact hBA' (subset_antisymm (fun y hy => mem_compl.2 fun hyA => disjoint_left.1 hBA hy hyA) h)

theorem liftSide_compl {B : Finset X} (hB : B ∈ T) (hBA : B ≠ A) (hBAc : B ≠ Aᶜ) :
    (liftSide A B)ᶜ = liftSide A Bᶜ := by
  ext o
  cases o with
  | none =>
    rw [mem_compl, none_mem_liftSide, none_mem_liftSide]
    constructor
    · intro h
      rcases hS.compatible A hA B hB with h' | h' | h' | h'
      · exact absurd (Or.inl h') h
      · exact Or.inr (compl_subset_compl.2 h')
      · exact Or.inl (subset_compl_iff_disjoint_right.2 h')
      · exact absurd (Or.inr fun y hy => by
          have := h' ▸ mem_univ y; rw [mem_union] at this
          exact this.resolve_left (mem_compl.1 hy)) h
    · rintro (h | h)
      · exact not_lift_of_disjoint hS hA hBAc
          (disjoint_comm.1 (subset_compl_iff_disjoint_right.1 h))
      · exact not_lift_of_subset hS hA hBA (compl_subset_compl.1 h)
  | some x => simp [some_mem_liftSide]

/-- A lifted side is compatible with any set whose old part is `A`, `Aᶜ`, `∅` or `X`. -/
theorem compatible_liftSide_special {B : Finset X} (hB : B ∈ T) (hBA : B ≠ A) (hBAc : B ≠ Aᶜ)
    {S : Finset (Option X)} (hS' : oldPart S = A ∨ oldPart S = Aᶜ ∨ oldPart S = ∅ ∨
      oldPart S = univ) :
    liftSide A B ⊆ S ∨ S ⊆ liftSide A B ∨ Disjoint (liftSide A B) S ∨ liftSide A B ∪ S = univ := by
  apply compatible_of_oldPart
  rw [oldPart_liftSide, none_mem_liftSide]
  have hc := hS.compatible B hB A hA
  rcases hS' with h | h | h | h <;> rw [h]
  · rcases hc with h' | h' | h' | h'
    · exact Or.inl ⟨h', fun hc' => absurd hc' (not_lift_of_subset hS hA hBA h')⟩
    · exact Or.inr (Or.inl ⟨h', fun _ => Or.inl h'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h', fun hc' => not_lift_of_disjoint hS hA hBAc h' hc'.1⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨by rw [union_comm] at h' ⊢; exact h', Or.inl (Or.inr fun y hy => ?_)⟩))
      have := h' ▸ mem_univ y; rw [mem_union] at this
      exact this.resolve_right (mem_compl.1 hy)
  · rcases hc with h' | h' | h' | h'
    · refine Or.inr (Or.inr (Or.inl ⟨disjoint_left.2 fun y hy hy' => mem_compl.1 hy' (h' hy),
        fun hc' => not_lift_of_subset hS hA hBA h' hc'.1⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨eq_univ_of_forall fun y => ?_, Or.inl (Or.inl h')⟩))
      rw [mem_union, mem_compl]; by_cases hy : y ∈ A
      · exact Or.inl (h' hy)
      · exact Or.inr hy
    · exact Or.inl ⟨fun y hy => mem_compl.2 fun hyA => disjoint_left.1 h' hy hyA,
        fun hc' => absurd hc' (not_lift_of_disjoint hS hA hBAc h')⟩
    · refine Or.inr (Or.inl ⟨fun y hy => ?_, fun _ => Or.inr fun z hz => ?_⟩)
      · have := h' ▸ mem_univ y; rw [mem_union] at this
        exact this.resolve_right (mem_compl.1 hy)
      · have := h' ▸ mem_univ z; rw [mem_union] at this
        exact this.resolve_right (mem_compl.1 hz)
  · by_cases hc' : A ⊆ B ∨ Aᶜ ⊆ B
    · exact Or.inr (Or.inl ⟨empty_subset _, fun _ => hc'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨disjoint_empty_right _, fun h => hc' h.1⟩))
  · by_cases hc' : A ⊆ B ∨ Aᶜ ⊆ B
    · exact Or.inr (Or.inr (Or.inr ⟨by simp, Or.inl hc'⟩))
    · exact Or.inl ⟨subset_univ _, fun h => absurd h hc'⟩

/-- Two lifted sides are compatible. -/
theorem compatible_liftSide_liftSide {B B' : Finset X} (hB : B ∈ T) (hBA : B ≠ A)
    (hB' : B' ∈ T) (hB'A : B' ≠ A) :
    liftSide A B ⊆ liftSide A B' ∨ liftSide A B' ⊆ liftSide A B ∨
      Disjoint (liftSide A B) (liftSide A B') ∨ liftSide A B ∪ liftSide A B' = univ := by
  apply compatible_of_oldPart
  rw [oldPart_liftSide, oldPart_liftSide, none_mem_liftSide, none_mem_liftSide]
  -- a side `D ≠ A, Aᶜ` without the new taxon lies in `A` or is disjoint from it
  have hside : ∀ D ∈ T, ¬ (A ⊆ D ∨ Aᶜ ⊆ D) → D ⊆ A ∨ Disjoint D A := by
    intro D hD hn
    rcases hS.compatible D hD A hA with h | h | h | h
    · exact Or.inl h
    · exact absurd (Or.inl h) hn
    · exact Or.inr h
    · refine absurd (Or.inr fun y hy => ?_) hn
      have := h ▸ mem_univ y; rw [mem_union] at this
      exact this.resolve_right (mem_compl.1 hy)
  obtain ⟨a, ha⟩ := hS.nonempty A hA
  obtain ⟨a', ha'⟩ := hS.compl_nonempty A hA
  rcases hS.compatible B hB B' hB' with h | h | h | h
  · exact Or.inl ⟨h, fun hc => hc.elim (fun h' => Or.inl (h'.trans h)) fun h' => Or.inr (h'.trans h)⟩
  · exact Or.inr (Or.inl ⟨h, fun hc => hc.elim (fun h' => Or.inl (h'.trans h))
      fun h' => Or.inr (h'.trans h)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact disjoint_left.1 h (h1 ha) (h2 ha)
    · exact hBA (subset_antisymm (fun y hy => by
        by_contra hyA; exact disjoint_left.1 h hy (h2 (mem_compl.2 hyA))) h1)
    · exact hB'A (subset_antisymm (fun y hy => by
        by_contra hyA; exact disjoint_left.1 h (h1 (mem_compl.2 hyA)) hy) h2)
    · exact disjoint_left.1 h (h1 ha') (h2 ha')
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
    by_contra hn
    push Not at hn
    have cover : ∀ y, y ∈ B ∨ y ∈ B' := fun y => by
      have := h ▸ mem_univ y; rwa [mem_union] at this
    rcases hside B hB (by tauto) with h1 | h1 <;> rcases hside B' hB' (by tauto) with h2 | h2
    · exact mem_compl.1 ha' ((cover a').elim (fun hy => h1 hy) fun hy => h2 hy)
    · exact hBA (subset_antisymm h1 fun y hy => (cover y).resolve_right fun hy' =>
        disjoint_left.1 h2 hy' hy)
    · exact hB'A (subset_antisymm h2 fun y hy => (cover y).resolve_left fun hy' =>
        disjoint_left.1 h1 hy' hy)
    · exact (cover a).elim (fun hy => disjoint_left.1 h1 hy ha) fun hy => disjoint_left.1 h2 hy ha

end Facts

/-! ### The new tree, its edge lengths and its edges -/

section Main

variable {T : Finset (Finset X)} {A : Finset X}

/-- The tree has two taxa or more, and is a split family. -/
theorem splitFamily_of (hT : IsUnrootedTree T) (hA : A ∈ T) :
    2 ≤ Fintype.card X ∧ IsSplitFamily T := by
  obtain ⟨a, ha⟩ := hT.nonempty_of_mem hA
  obtain ⟨a', ha'⟩ := hT.nonempty_of_mem (hT.compl_mem hA)
  have h2 : 2 ≤ Fintype.card X :=
    Fintype.one_lt_card_iff.2 ⟨a, a', fun h => mem_compl.1 ha' (h ▸ ha)⟩
  exact ⟨h2, (isUnrootedTree_iff h2 T).1 hT⟩

theorem oldPart_special {S : Finset (Option X)}
    (h : S = A.map Function.Embedding.some ∨ S = (A.map Function.Embedding.some)ᶜ ∨
      S = insert none (A.map Function.Embedding.some) ∨
      S = (insert none (A.map Function.Embedding.some))ᶜ ∨ S = {none} ∨ S = {none}ᶜ) :
    oldPart S = A ∨ oldPart S = Aᶜ ∨ oldPart S = ∅ ∨ oldPart S = univ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl oldPart_lower
  · exact Or.inr (Or.inl oldPart_lower_compl)
  · exact Or.inl oldPart_upper
  · exact Or.inr (Or.inl oldPart_upper_compl)
  · exact Or.inr (Or.inr (Or.inl oldPart_none))
  · exact Or.inr (Or.inr (Or.inr oldPart_none_compl))

theorem isSpecial_of_oldPart {S : Finset (Option X)}
    (h : oldPart S = A ∨ oldPart S = Aᶜ ∨ oldPart S = ∅ ∨ oldPart S = univ) : IsSpecial A S := by
  intro x y hxy
  rw [← mem_oldPart, ← mem_oldPart]
  rcases h with h | h | h | h <;> rw [h] <;> simp [hxy]

omit [Fintype X] [DecidableEq X] in
theorem compatible_swap {α : Type*} [Fintype α] [DecidableEq α] {S S' : Finset α}
    (h : S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S' ∨ S ∪ S' = univ) :
    S' ⊆ S ∨ S ⊆ S' ∨ Disjoint S' S ∨ S' ∪ S = univ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (by rw [union_comm]; exact h)))

/-- The new tree is an unrooted tree. -/
theorem insertLeaf_isUnrootedTree (hT : IsUnrootedTree T) (hA : A ∈ T) :
    IsUnrootedTree (insertLeaf T A) := by
  obtain ⟨h2, hS⟩ := splitFamily_of hT hA
  obtain ⟨a, ha⟩ := hS.nonempty A hA
  obtain ⟨a', ha'⟩ := hS.compl_nonempty A hA
  have h2' : 2 ≤ Fintype.card (Option X) := by rw [Fintype.card_option]; omega
  rw [isUnrootedTree_iff h2']
  have hspec : ∀ S ∈ insertLeaf T A, (∃ B ∈ T, (B ≠ A ∧ B ≠ Aᶜ) ∧ liftSide A B = S) ∨
      (oldPart S = A ∨ oldPart S = Aᶜ ∨ oldPart S = ∅ ∨ oldPart S = univ) := by
    intro S hS'
    rcases mem_insertLeaf.1 hS' with h | h
    · exact Or.inl h
    · exact Or.inr (oldPart_special h)
  have hcompl : ∀ S ∈ insertLeaf T A, Sᶜ ∈ insertLeaf T A := by
    intro S hS'
    rw [mem_insertLeaf] at hS' ⊢
    rcases hS' with ⟨B, hB, ⟨hBA, hBAc⟩, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨Bᶜ, hS.compl_mem B hB,
        ⟨fun h => hBAc (by rw [← h, compl_compl]), fun h => hBA (compl_injective h)⟩,
        (liftSide_compl hS hA hB hBA hBAc).symm⟩
    all_goals simp
  have hne : ∀ S ∈ insertLeaf T A, S.Nonempty := by
    intro S hS'
    rcases mem_insertLeaf.1 hS' with ⟨B, hB, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, hb⟩ := hS.nonempty B hB
      exact ⟨some b, some_mem_liftSide.2 hb⟩
    · exact ⟨some a, by simpa using ha⟩
    · exact ⟨none, by simp⟩
    · exact ⟨none, by simp⟩
    · exact ⟨some a', by simpa using ha'⟩
    · exact ⟨none, by simp⟩
    · exact ⟨some a, by simp⟩
  have hsing : ∀ o : Option X, {o} ∈ insertLeaf T A := by
    intro o
    rw [mem_insertLeaf]
    cases o with
    | none => simp
    | some x =>
      by_cases hxA : ({x} : Finset X) = A
      · refine Or.inr (Or.inl ?_)
        ext o; cases o <;> simp [← hxA]
      · by_cases hxAc : ({x} : Finset X) = Aᶜ
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
          ext o
          cases o with
          | none => simp
          | some y =>
            have := Finset.ext_iff.1 hxAc y
            simp only [mem_singleton, mem_compl] at this
            simp [this]
        · refine Or.inl ⟨{x}, hS.singleton_mem x, ⟨hxA, hxAc⟩, ?_⟩
          ext o
          cases o with
          | none =>
            rw [none_mem_liftSide]
            simp only [mem_singleton, reduceCtorEq, iff_false, not_or]
            refine ⟨fun h => hxA ?_, fun h => hxAc ?_⟩
            · rcases subset_singleton_iff.1 h with h' | h'
              · exact absurd ha (h' ▸ notMem_empty a)
              · exact h'.symm
            · rcases subset_singleton_iff.1 h with h' | h'
              · exact absurd ha' (h' ▸ notMem_empty a')
              · exact h'.symm
          | some y => simp [some_mem_liftSide]
  have hcompat : ∀ S ∈ insertLeaf T A, ∀ S' ∈ insertLeaf T A,
      S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S' ∨ S ∪ S' = univ := by
    intro S hS1 S' hS2
    rcases hspec S hS1 with ⟨B, hB, ⟨hBA, hBAc⟩, rfl⟩ | h1 <;>
      rcases hspec S' hS2 with ⟨B', hB', ⟨hB'A, hB'Ac⟩, rfl⟩ | h2
    · exact compatible_liftSide_liftSide hS hA hB hBA hB' hB'A
    · exact compatible_liftSide_special hS hA hB hBA hBAc h2
    · exact compatible_swap (compatible_liftSide_special hS hA hB' hB'A hB'Ac h1)
    · exact compatible_of_isSpecial (isSpecial_of_oldPart h1) (isSpecial_of_oldPart h2)
  exact ⟨hne, fun S h => hne _ (hcompl S h), hcompl, hsing, hcompat⟩

section Weights

variable {w : Finset X → ℝ} {a b c : ℝ} {a₀ a₁ : X}

theorem insertWeight_lower : insertWeight w A a b c (A.map Function.Embedding.some) = a := by
  simp [insertWeight]

theorem insertWeight_lower_compl :
    insertWeight w A a b c (A.map Function.Embedding.some)ᶜ = a := by
  simp [insertWeight]

theorem insertWeight_upper (ha₀ : a₀ ∈ A) :
    insertWeight w A a b c (insert none (A.map Function.Embedding.some)) = b := by
  rw [insertWeight, ite_eq_right, ite_eq_left (Or.inl rfl)]
  rintro (h | h)
  · exact none_notMem_map_some A (h ▸ mem_insert_self _ _)
  · have := h ▸ (mem_insert_of_mem ((some_mem_map_some).2 ha₀) :
      some a₀ ∈ insert none (A.map Function.Embedding.some))
    simp [ha₀] at this

theorem insertWeight_upper_compl (ha₁ : a₁ ∉ A) :
    insertWeight w A a b c (insert none (A.map Function.Embedding.some))ᶜ = b := by
  rw [insertWeight, ite_eq_right, ite_eq_left (Or.inr rfl)]
  rintro (h | h)
  · have := h ▸ (show some a₁ ∈ (insert none (A.map Function.Embedding.some))ᶜ by simp [ha₁])
    simp [ha₁] at this
  · have := h ▸ (show none ∉ (insert none (A.map Function.Embedding.some))ᶜ by simp)
    simp at this

theorem insertWeight_none (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∉ A) :
    insertWeight w A a b c {none} = c := by
  rw [insertWeight, ite_eq_right, ite_eq_right, ite_eq_left (Or.inl rfl)]
  · rintro (h | h)
    · have := h ▸ mem_insert_of_mem ((some_mem_map_some).2 ha₀)
      simp at this
    · have := h ▸ (show none ∉ (insert none (A.map Function.Embedding.some))ᶜ by simp)
      simp at this
  · rintro (h | h)
    · exact none_notMem_map_some A (h ▸ mem_singleton_self _)
    · have := h ▸ (show some a₁ ∈ (A.map Function.Embedding.some)ᶜ by simp [ha₁])
      simp at this

theorem insertWeight_none_compl (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∉ A) :
    insertWeight w A a b c ({none} : Finset (Option X))ᶜ = c := by
  rw [insertWeight, ite_eq_right, ite_eq_right, ite_eq_left (Or.inr rfl)]
  · rintro (h | h)
    · have := h ▸ (show none ∈ insert none (A.map Function.Embedding.some) by simp)
      simp at this
    · have := h ▸ (show some a₀ ∈ ({none} : Finset (Option X))ᶜ by simp)
      simp [ha₀] at this
  · rintro (h | h)
    · have := h ▸ (show some a₁ ∈ ({none} : Finset (Option X))ᶜ by simp)
      simp [ha₁] at this
    · have := h ▸ (show none ∈ (A.map Function.Embedding.some)ᶜ by simp)
      simp at this

theorem insertWeight_liftSide {B : Finset X} (hBne : B.Nonempty) (hBu : Bᶜ.Nonempty)
    (hBA : B ≠ A) (hBAc : B ≠ Aᶜ) : insertWeight w A a b c (liftSide A B) = w B := by
  have hne : ∀ S, oldPart S ≠ B → liftSide A B ≠ S := fun S h h' => h (h' ▸ oldPart_liftSide B)
  rw [insertWeight, ite_eq_right, ite_eq_right, ite_eq_right]
  · exact congrArg w (oldPart_liftSide B)
  · have hBu' : (univ : Finset X) ≠ B := fun h' => by
      obtain ⟨y, hy⟩ := hBu
      exact mem_compl.1 hy (h' ▸ mem_univ y)
    rintro (h | h)
    · exact hne _ (by rw [oldPart_none]; exact hBne.ne_empty.symm) h
    · exact hne _ (by rw [oldPart_none_compl]; exact hBu') h
  · rintro (h | h)
    · exact hne _ (by rw [oldPart_upper]; exact Ne.symm hBA) h
    · exact hne _ (by rw [oldPart_upper_compl]; exact Ne.symm hBAc) h
  · rintro (h | h)
    · exact hne _ (by rw [oldPart_lower]; exact Ne.symm hBA) h
    · exact hne _ (by rw [oldPart_lower_compl]; exact Ne.symm hBAc) h

end Weights

/-- The edge lengths of the new tree are positive and agree on the two sides of a split. -/
theorem insertWeight_pos (hT : IsUnrootedTree T) {w : Finset X → ℝ}
    (hw : ∀ B ∈ T, 0 < w B ∧ w Bᶜ = w B) (hA : A ∈ T) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    ∀ S ∈ insertLeaf T A, 0 < insertWeight w A a b c S ∧
      insertWeight w A a b c Sᶜ = insertWeight w A a b c S := by
  obtain ⟨-, hS⟩ := splitFamily_of hT hA
  obtain ⟨a₀, ha₀⟩ := hS.nonempty A hA
  obtain ⟨a₁, ha₁⟩ := hS.compl_nonempty A hA
  rw [mem_compl] at ha₁
  intro S hS'
  rcases mem_insertLeaf.1 hS' with ⟨B, hB, ⟨hBA, hBAc⟩, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBc : Bᶜ ∈ T := hS.compl_mem B hB
    rw [liftSide_compl hS hA hB hBA hBAc,
      insertWeight_liftSide (hS.nonempty B hB) (hS.compl_nonempty B hB) hBA hBAc,
      insertWeight_liftSide (hS.nonempty _ hBc) (by rw [compl_compl]; exact hS.nonempty B hB)
        (fun h => hBAc (by rw [← h, compl_compl])) (fun h => hBA (compl_injective h))]
    exact ⟨(hw B hB).1, (hw B hB).2⟩
  · rw [insertWeight_lower, insertWeight_lower_compl]; exact ⟨ha, rfl⟩
  · rw [compl_compl, insertWeight_lower, insertWeight_lower_compl]; exact ⟨ha, rfl⟩
  · rw [insertWeight_upper ha₀, insertWeight_upper_compl ha₁]; exact ⟨hb, rfl⟩
  · rw [compl_compl, insertWeight_upper ha₀, insertWeight_upper_compl ha₁]; exact ⟨hb, rfl⟩
  · rw [insertWeight_none ha₀ ha₁, insertWeight_none_compl ha₀ ha₁]; exact ⟨hc, rfl⟩
  · rw [compl_compl, insertWeight_none ha₀ ha₁, insertWeight_none_compl ha₀ ha₁]; exact ⟨hc, rfl⟩

/-- The edges of the new tree, named by their sides away from the base taxon `r`: the edges of `T`
other than `A`, lifted, the two halves of `A`, and the pendant edge of the new taxon. -/
theorem edges_insertLeaf (hT : IsUnrootedTree T) (hA : A ∈ T) {r : X} (hr : r ∉ A) :
    (insertLeaf T A).filter (fun S => some r ∉ S) =
      (T.filter fun B => r ∉ B ∧ B ≠ A).image (liftSide A) ∪
        {A.map Function.Embedding.some, insert none (A.map Function.Embedding.some), {none}} := by
  have hBAc : ∀ B : Finset X, r ∉ B → B ≠ Aᶜ := fun B hrB h => hrB (h ▸ mem_compl.2 hr)
  ext S
  simp only [mem_filter, mem_union, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hS', hrS⟩
    rcases mem_insertLeaf.1 hS' with ⟨B, hB, ⟨hBA, -⟩, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨B, ⟨hB, fun h => hrS (some_mem_liftSide.2 h), hBA⟩, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact absurd (by simp [hr]) hrS
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (by simp [hr]) hrS
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd (by simp) hrS
  · rintro (⟨B, ⟨hB, hrB, hBA⟩, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨mem_insertLeaf.2 (Or.inl ⟨B, hB, ⟨hBA, hBAc B hrB⟩, rfl⟩),
        fun h => hrB (some_mem_liftSide.1 h)⟩
    · exact ⟨mem_insertLeaf.2 (by simp), by simp [hr]⟩
    · exact ⟨mem_insertLeaf.2 (by simp), by simp [hr]⟩
    · exact ⟨mem_insertLeaf.2 (by simp), by simp⟩

/-- **Inserting a leaf into an LR embedding** (`rem:lr-insertion`, p. 20). Insert a new taxon on the
edge `A` (named by its side away from the base taxon `r`) of a tree with positive edge lengths,
dividing it into halves of lengths `a` and `b`, `a + b = w(A)`. In the Layer–Rhodes embedding of the
new tree, with base `r`, every old taxon `x` keeps its coordinate on every other edge of `T`; its
coordinates on the two halves are its old coordinate on `A` times `√(a / w(A))` and
`√(b / w(A))`, the coordinates of a unit vector; and its coordinate on the pendant edge of the new
taxon is `0`. -/
theorem lr_insertion (hT : IsUnrootedTree T) {w : Finset X → ℝ}
    (hw : ∀ B ∈ T, 0 < w B ∧ w Bᶜ = w B) (hA : A ∈ T) {r : X} (hr : r ∉ A)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = w A) (x : X) :
    (∀ B ∈ T, r ∉ B → B ≠ A →
      sqrtCoord (insertLeaf T A) (insertWeight w A a b c) (some r) (some x) (liftSide A B) =
        sqrtCoord T w r x B) ∧
    sqrtCoord (insertLeaf T A) (insertWeight w A a b c) (some r) (some x)
        (A.map Function.Embedding.some) = √(a / w A) * sqrtCoord T w r x A ∧
    sqrtCoord (insertLeaf T A) (insertWeight w A a b c) (some r) (some x)
        (insert none (A.map Function.Embedding.some)) = √(b / w A) * sqrtCoord T w r x A ∧
    sqrtCoord (insertLeaf T A) (insertWeight w A a b c) (some r) (some x) {none} = 0 ∧
    √(a / w A) ^ 2 + √(b / w A) ^ 2 = 1 := by
  obtain ⟨-, hS⟩ := splitFamily_of hT hA
  obtain ⟨a₀, ha₀⟩ := hS.nonempty A hA
  obtain ⟨a₁, ha₁⟩ := hS.compl_nonempty A hA
  rw [mem_compl] at ha₁
  have hwA : 0 < w A := (hw A hA).1
  have hsq : ∀ t : ℝ, 0 ≤ t → √(t / w A) * √(w A) = √t := fun t ht => by
    rw [← Real.sqrt_mul (div_nonneg ht hwA.le), div_mul_cancel₀ t hwA.ne']
  have hlow : A.map Function.Embedding.some ∈ insertLeaf T A := mem_insertLeaf.2 (by simp)
  have hup : insert none (A.map Function.Embedding.some) ∈ insertLeaf T A :=
    mem_insertLeaf.2 (by simp)
  refine ⟨fun B hB hrB hBA => ?_, ?_, ?_, ?_, ?_⟩
  · have hBAc : B ≠ Aᶜ := fun h => hrB (h ▸ mem_compl.2 hr)
    have hmem : liftSide A B ∈ insertLeaf T A := mem_insertLeaf.2 (Or.inl ⟨B, hB, ⟨hBA, hBAc⟩, rfl⟩)
    unfold sqrtCoord
    rw [insertWeight_liftSide (hS.nonempty B hB) (hS.compl_nonempty B hB) hBA hBAc]
    simp only [hmem, hB, hrB, some_mem_liftSide, true_and, not_false_eq_true]
  · unfold sqrtCoord
    rw [insertWeight_lower]
    by_cases hx : x ∈ A
    · simp [hlow, hA, hr, hx, hsq a ha.le]
    · simp [hx]
  · unfold sqrtCoord
    rw [insertWeight_upper ha₀]
    by_cases hx : x ∈ A
    · simp [hup, hA, hr, hx, hsq b hb.le]
    · simp [hx]
  · unfold sqrtCoord
    simp
  · rw [Real.sq_sqrt (div_nonneg ha.le hwA.le), Real.sq_sqrt (div_nonneg hb.le hwA.le),
      ← add_div, hab, div_self hwA.ne']

end Main

end Depp
