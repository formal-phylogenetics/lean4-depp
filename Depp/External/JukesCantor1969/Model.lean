module

public import Phylogenetics.Hierarchy.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Option

/-!
# The Jukes–Cantor model on a rooted tree

T. H. Jukes, C. R. Cantor, *Evolution of protein molecules*, in Mammalian Protein Metabolism III,
Academic Press (1969) 21–132.

Under the Jukes–Cantor model the four nucleotides are equally likely at the root, and along a
branch of length `t` (in expected substitutions per site) the state stays the same with probability
`1/4 + 3/4 e^{-4t/3}` and becomes each other state with probability `1/4 − 1/4 e^{-4t/3}`
(`jcProb`), independently on the branches. The law of the states at the clusters of a rooted tree
`H`, with lengths `ℓ` on its branches, is therefore `1/4 ∏_C jcProb (ℓ C) (g (parent C)) (g C)`.

The model is built here from independent inputs: a uniform state at the root and, on each branch, a
uniform state and whether it replaces the state coming from above, with probability
`1 − e^{-4t/3}`. Since `jcProb t a b = e^{-4t/3} [a = b] + (1 − e^{-4t/3}) / 4` (`jcProb_eq`), the
state at a cluster is the uniform state of the lowest replaced branch above it, or of the root; and
these states have the law of the Jukes–Cantor model (`sum_inputProb_states_eq`).

* `jcProb`, `keep`: the transition probabilities and the probability of no replacement.
* `Input H`, `inputProb`: the inputs of one site and their probabilities.
* `source`, `state`, `pattern`: where the state of a cluster comes from, the state, and the states
  of the taxa.
* `sum_inputProb_states_eq`: the law of the states at the clusters is that of the Jukes–Cantor
  model on the tree.
* `sum_inputProb_pattern_ne`: two taxa at distance `d` have different states with probability
  `3/4 (1 − e^{-4d/3})`.
-/

@[expose] public noncomputable section

namespace External.JukesCantor1969

open Finset Phylogenetics Real
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Jukes–Cantor transition probability along a branch of length `t`, from the state `a` to the
state `b`. -/
def jcProb (t : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then 1 / 4 + 3 / 4 * exp (-(4 / 3) * t) else 1 / 4 - 1 / 4 * exp (-(4 / 3) * t)

/-- The probability that the state is not replaced along a branch of length `t`. -/
def keep (t : ℝ) : ℝ := exp (-(4 / 3) * t)

theorem jcProb_eq (t : ℝ) (a b : Fin 4) :
    jcProb t a b = keep t * (if a = b then 1 else 0) + (1 - keep t) / 4 := by
  unfold jcProb keep
  split_ifs <;> ring

theorem keep_pos (t : ℝ) : 0 < keep t := exp_pos _

theorem keep_le_one {t : ℝ} (ht : 0 ≤ t) : keep t ≤ 1 :=
  exp_le_one_iff.2 (by nlinarith)

/-- The branches of the rooted tree `H`: its clusters other than `X`, each naming the branch above
it. -/
abbrev Branch (H : Finset (Finset X)) : Type _ := {C : Finset X // C ∈ H ∧ C ≠ univ}

/-- The inputs of one site: whether the state is replaced along each branch, and a uniform state for
each branch and for the root (`none`). -/
abbrev Input (H : Finset (Finset X)) : Type _ := (Branch H → Bool) × (Option (Branch H) → Fin 4)

/-- The probability of the replacements `R`: each branch `C` replaces with probability
`1 − e^{-4 ℓ(C)/3}`, independently. -/
def replProb (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (R : Branch H → Bool) : ℝ :=
  ∏ e, if R e then 1 - keep (ℓ e.1) else keep (ℓ e.1)

/-- The probability of the inputs of one site: independent replacements, and independent uniform
states. -/
def inputProb (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (ω : Input H) : ℝ :=
  replProb H ℓ ω.1 * (1 / 4) ^ Fintype.card (Option (Branch H))

/-- The replaced branches above the set `D`. -/
def above (H : Finset (Finset X)) (R : Branch H → Bool) (D : Finset X) : Finset (Branch H) :=
  univ.filter fun e => R e = true ∧ D ⊆ e.1

/-- Where the state at `D` comes from: the lowest replaced branch above `D`, or the root (`none`). -/
def source (H : Finset (Finset X)) (R : Branch H → Bool) (D : Finset X) : Option (Branch H) :=
  if h : (above H R D).Nonempty then
    some (Classical.choose (exists_min_image (above H R D) (fun e => e.1.card) h))
  else none

/-- The state at the cluster `D`. -/
def state (H : Finset (Finset X)) (ω : Input H) (D : Finset X) : Fin 4 :=
  ω.2 (source H ω.1 D)

/-- The states at the taxa. -/
def pattern (H : Finset (Finset X)) (ω : Input H) : X → Fin 4 :=
  fun x => state H ω {x}

/-! ### Sources -/

section Sources

variable {H : Finset (Finset X)} (hH : IsHierarchy H) {R : Branch H → Bool}
include hH

theorem source_eq_some_iff {D : Finset X} (hD : D.Nonempty) {e : Branch H} :
    source H R D = some e ↔ e ∈ above H R D ∧ ∀ e' ∈ above H R D, e.1 ⊆ e'.1 := by
  -- two replaced branches above `D` are nested
  have nested : ∀ e₁ ∈ above H R D, ∀ e₂ ∈ above H R D, e₁.1 ⊆ e₂.1 ∨ e₂.1 ⊆ e₁.1 := by
    intro e₁ h₁ e₂ h₂
    rw [above, mem_filter] at h₁ h₂
    obtain ⟨d, hd⟩ := hD
    rcases hH.2.2.2 e₁.1 e₁.2.1 e₂.1 e₂.2.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (disjoint_left.1 h (h₁.2.2 hd)) (not_not.2 (h₂.2.2 hd))
  -- the source is the least one
  have hmin : ∀ h : (above H R D).Nonempty, ∀ e' ∈ above H R D,
      (Classical.choose (exists_min_image (above H R D) (fun e => e.1.card) h)).1 ⊆ e'.1 := by
    intro h e' he'
    obtain ⟨hc, hcmin⟩ := Classical.choose_spec (exists_min_image (above H R D) (fun e => e.1.card) h)
    rcases nested _ hc e' he' with h1 | h1
    · exact h1
    · have := eq_of_subset_of_card_le h1 (hcmin e' he')
      rw [this]
  constructor
  · intro hs
    unfold source at hs
    split_ifs at hs with h
    · cases hs
      exact ⟨(Classical.choose_spec (exists_min_image (above H R D) (fun e => e.1.card) h)).1,
        hmin h⟩
  · rintro ⟨he, hle⟩
    have h : (above H R D).Nonempty := ⟨e, he⟩
    unfold source
    rw [dite_eq_left h]
    congr 1
    obtain ⟨hc, -⟩ := Classical.choose_spec (exists_min_image (above H R D) (fun e => e.1.card) h)
    exact Subtype.ext (subset_antisymm (hmin h e he) (hle _ hc))

omit hH in
theorem source_eq_none_iff {D : Finset X} : source H R D = none ↔ ¬ (above H R D).Nonempty := by
  unfold source
  split_ifs with h <;> simp [h]

omit hH in
/-- The source at `D` depends only on the replaced branches above `D`. -/
theorem source_congr {D D' : Finset X} (h : above H R D = above H R D') :
    source H R D = source H R D' := by
  unfold source
  simp_rw [h]

omit hH in
theorem source_univ : source H R univ = none := by
  rw [source_eq_none_iff]
  rintro ⟨e, he⟩
  rw [above, mem_filter] at he
  exact e.2.2 (eq_univ_of_forall fun x => he.2.2 (mem_univ x))

/-- The source of a branch is the branch itself if it is replaced, and the source of its parent
otherwise. -/
theorem source_branch (e : Branch H) :
    source H R e.1 = if R e then some e else source H R (parentCluster H e.1) := by
  have hne : e.1.Nonempty := hH.2.2.1 e.1 e.2.1
  split_ifs with hR
  · rw [source_eq_some_iff hH hne]
    exact ⟨mem_filter.2 ⟨mem_univ e, hR, subset_refl _⟩, fun e' he' => (mem_filter.1 he').2.2⟩
  · apply source_congr
    ext e'
    simp only [above, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hR', hsub⟩
      have hne' : e'.1 ≠ e.1 := fun h => hR (Subtype.ext h ▸ hR')
      exact ⟨hR', parentCluster_subset e'.2.1 (ssubset_of_subset_of_ne hsub hne'.symm)⟩
    · rintro ⟨hR', hsub⟩
      exact ⟨hR', (hH.ssubset_parentCluster e.2.1 e.2.2).subset.trans hsub⟩

/-- Two taxa have the same source exactly when no replaced branch separates them. -/
theorem source_singleton_eq_iff {i j : X} :
    source H R {i} = source H R {j} ↔ ∀ e : Branch H, R e = true → (i ∈ e.1 ↔ j ∈ e.1) := by
  constructor
  · intro h e hR
    by_contra hsep
    -- the source of the taxon in `e` lies inside `e`, the other taxon outside it
    have key : ∀ {a b : X}, source H R {a} = source H R {b} → a ∈ e.1 → b ∉ e.1 → False := by
      intro a b hab ha hb
      have hne : (above H R {a}).Nonempty := ⟨e, mem_filter.2 ⟨mem_univ e, hR, by simpa using ha⟩⟩
      obtain ⟨c, hc⟩ : ∃ c, source H R {a} = some c := by
        unfold source; rw [dite_eq_left hne]; exact ⟨_, rfl⟩
      have hca := (source_eq_some_iff hH (singleton_nonempty a)).1 hc
      have hcb := (source_eq_some_iff hH (singleton_nonempty b)).1 (hab ▸ hc)
      have hce := hca.2 e (mem_filter.2 ⟨mem_univ e, hR, by simpa using ha⟩)
      exact hb (hce (by simpa using (mem_filter.1 hcb.1).2.2))
    by_cases hi : i ∈ e.1
    · exact key h hi (fun hj => hsep (iff_of_true hi hj))
    · exact key h.symm (by by_contra hj; exact hsep (iff_of_false hi hj)) hi
  · intro h
    apply source_congr
    ext e'
    simp only [above, mem_filter, mem_univ, true_and, singleton_subset_iff]
    constructor
    · rintro ⟨hR, hi⟩; exact ⟨hR, (h e' hR).1 hi⟩
    · rintro ⟨hR, hj⟩; exact ⟨hR, (h e' hR).2 hj⟩

end Sources

/-! ### The law of the states -/

section Law

variable {H : Finset (Finset X)} {ℓ : Finset X → ℝ}

/-- Sums over functions of products: `∑_f ∏_i φ_i(f i) = ∏_i ∑_a φ_i(a)`. -/
theorem sum_prod_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (φ : ι → α → ℝ) :
    ∑ f : ι → α, ∏ i, φ i (f i) = ∏ i, ∑ a, φ i a :=
  (Fintype.prod_sum φ).symm

theorem sum_replProb : ∑ R, replProb H ℓ R = 1 := by
  unfold replProb
  rw [sum_prod_eq (fun (e : Branch H) (b : Bool) => if b then 1 - keep (ℓ e.1) else keep (ℓ e.1))]
  refine prod_eq_one fun e _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- The probability that no branch of the set `S` is replaced. -/
theorem sum_replProb_forall_not (S : Finset (Branch H)) :
    ∑ R, replProb H ℓ R * (if ∀ e ∈ S, R e = false then 1 else 0) = ∏ e ∈ S, keep (ℓ e.1) := by
  have h : ∀ R : Branch H → Bool, replProb H ℓ R * (if ∀ e ∈ S, R e = false then 1 else 0) =
      ∏ e, (if R e then 1 - keep (ℓ e.1) else keep (ℓ e.1)) *
        (if e ∈ S ∧ R e = true then 0 else 1) := by
    intro R
    rw [replProb, prod_mul_distrib]
    congr 1
    by_cases hS : ∀ e ∈ S, R e = false
    · rw [ite_eq_left hS]
      refine (prod_eq_one fun e _ => ?_).symm
      rw [ite_eq_right]
      rintro ⟨he, hR⟩
      rw [hS e he] at hR
      exact Bool.false_ne_true hR
    · rw [ite_eq_right hS]
      push Not at hS
      obtain ⟨e, he, hR⟩ := hS
      refine (prod_eq_zero (mem_univ e) ?_).symm
      rw [ite_eq_left ⟨he, by simpa using hR⟩]
  simp_rw [h]
  rw [sum_prod_eq (fun (e : Branch H) (b : Bool) =>
    (if b then 1 - keep (ℓ e.1) else keep (ℓ e.1)) * (if e ∈ S ∧ b = true then 0 else 1))]
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ S)]
  have h1 : ∏ e ∈ univ.filter (· ∈ S), ∑ b : Bool, (if b then 1 - keep (ℓ e.1) else keep (ℓ e.1)) *
      (if e ∈ S ∧ b = true then 0 else 1) = ∏ e ∈ S, keep (ℓ e.1) := by
    rw [filter_mem_eq_inter, univ_inter]
    refine prod_congr rfl fun e he => ?_
    rw [Fintype.sum_bool]
    simp [he]
  have h2 : ∏ e ∈ univ.filter (· ∉ S), ∑ b : Bool, (if b then 1 - keep (ℓ e.1) else keep (ℓ e.1)) *
      (if e ∈ S ∧ b = true then 0 else 1) = 1 := by
    refine prod_eq_one fun e he => ?_
    rw [mem_filter] at he
    rw [Fintype.sum_bool]
    simp [he.2]
  rw [h1, h2, mul_one]

/-- Two different uniform states are different with probability `3/4`. -/
theorem sum_uniform_ne {κ : Type*} [Fintype κ] [DecidableEq κ] {s t : κ} (hst : s ≠ t) :
    ∑ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ * (if U s ≠ U t then 1 else 0) = 3 / 4 := by
  have hall : ∑ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  have heq : ∑ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ * (if U s = U t then 1 else 0) =
      1 / 4 := by
    have h : ∀ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ * (if U s = U t then 1 else 0) =
        ∑ a : Fin 4, ∏ k, (1 / 4 : ℝ) * (if k = s ∨ k = t then (if U k = a then 1 else 0) else 1) := by
      intro U
      rw [show (if U s = U t then (1 : ℝ) else 0) =
          ∑ a : Fin 4, (if U s = a then 1 else 0) * (if U t = a then 1 else 0) by
        rw [Finset.sum_eq_single (U t)]
        · by_cases h : U s = U t <;> simp [h]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (mem_univ _) h]
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [prod_mul_distrib, prod_const, card_univ]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ s), ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hst,
        mem_univ t⟩)]
      rw [prod_eq_one fun k hk => ?_]
      · simp
      · simp only [mem_erase] at hk
        simp [hk.1, hk.2.1]
    simp_rw [h]
    rw [sum_comm]
    have hk : ∀ a : Fin 4, ∑ U : κ → Fin 4, ∏ k, (1 / 4 : ℝ) *
        (if k = s ∨ k = t then (if U k = a then 1 else 0) else 1) = (1 / 4) * (1 / 4) := by
      intro a
      refine (sum_prod_eq (fun k x => (1 / 4 : ℝ) *
        (if k = s ∨ k = t then (if x = a then 1 else 0) else 1))).trans ?_
      rw [← mul_prod_erase univ _ (mem_univ s), ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hst,
        mem_univ t⟩)]
      rw [prod_eq_one fun k hk => ?_]
      · simp
      · simp only [mem_erase] at hk
        simp [hk.1, hk.2.1]
    simp_rw [hk]
    norm_num
  have : ∑ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ * (if U s ≠ U t then 1 else 0) =
      ∑ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ -
        ∑ U : κ → Fin 4, (1 / 4 : ℝ) ^ Fintype.card κ * (if U s = U t then 1 else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases h : U s = U t <;> simp [h]
  rw [this, hall, heq]
  norm_num

/-- **The two-taxon law.** Under the Jukes–Cantor model on the rooted tree `H` with branch lengths
`ℓ`, the taxa `i` and `j` have different states with probability
`3/4 (1 − e^{-4d/3})`, where `d` is the total length of the branches between them. -/
theorem sum_inputProb_pattern_ne (hH : IsHierarchy H) (i j : X) :
    ∑ ω, inputProb H ℓ ω * (if pattern H ω i ≠ pattern H ω j then 1 else 0) =
      3 / 4 * (1 - exp (-(4 / 3) *
        ∑ e ∈ (univ : Finset (Branch H)).filter
          (fun e => (i ∈ e.1 ∧ j ∉ e.1) ∨ (j ∈ e.1 ∧ i ∉ e.1)), ℓ e.1)) := by
  set S := (univ : Finset (Branch H)).filter (fun e => (i ∈ e.1 ∧ j ∉ e.1) ∨ (j ∈ e.1 ∧ i ∉ e.1))
  -- the inner sum over the uniform states
  have hinner : ∀ R : Branch H → Bool, ∑ U : Option (Branch H) → Fin 4,
      (1 / 4 : ℝ) ^ Fintype.card (Option (Branch H)) *
        (if U (source H R {i}) ≠ U (source H R {j}) then 1 else 0) =
      3 / 4 * (1 - if ∀ e ∈ S, R e = false then 1 else 0) := by
    intro R
    by_cases h : source H R {i} = source H R {j}
    · rw [h]
      have hS : ∀ e ∈ S, R e = false := by
        intro e he
        rw [mem_filter] at he
        by_contra hR
        have := (source_singleton_eq_iff hH).1 h e (by simpa using hR)
        tauto
      rw [ite_eq_left hS]
      simp
    · rw [sum_uniform_ne h]
      have hS : ¬ ∀ e ∈ S, R e = false := by
        intro hS
        apply h
        rw [source_singleton_eq_iff hH]
        intro e hR
        by_contra hsep
        have he : e ∈ S := mem_filter.2 ⟨mem_univ e, by tauto⟩
        rw [hS e he] at hR
        exact Bool.false_ne_true hR
      rw [ite_eq_right hS]
      ring
  calc ∑ ω, inputProb H ℓ ω * (if pattern H ω i ≠ pattern H ω j then 1 else 0)
      = ∑ R, replProb H ℓ R * ∑ U : Option (Branch H) → Fin 4,
          (1 / 4 : ℝ) ^ Fintype.card (Option (Branch H)) *
            (if U (source H R {i}) ≠ U (source H R {j}) then 1 else 0) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun R _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun U _ => ?_
        show replProb H ℓ R * (1 / 4 : ℝ) ^ Fintype.card (Option (Branch H)) *
          (if U (source H R {i}) ≠ U (source H R {j}) then 1 else 0) = _
        ring
    _ = ∑ R, replProb H ℓ R * (3 / 4 * (1 - if ∀ e ∈ S, R e = false then 1 else 0)) := by
        simp_rw [hinner]
    _ = 3 / 4 * (∑ R, replProb H ℓ R -
          ∑ R, replProb H ℓ R * (if ∀ e ∈ S, R e = false then 1 else 0)) := by
        rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun R _ => ?_
        ring
    _ = 3 / 4 * (1 - exp (-(4 / 3) * ∑ e ∈ S, ℓ e.1)) := by
        rw [sum_replProb, sum_replProb_forall_not, mul_sum, exp_sum]
        rfl

/-- The states at the clusters satisfy the transitions of the model: the state at the root is the
uniform state of the root, and the state at a branch is its uniform state if it is replaced, and
the state at its parent otherwise. -/
theorem states_eq_iff (hH : IsHierarchy H) (ω : Input H) (g : Finset X → Fin 4) :
    (∀ D ∈ H, state H ω D = g D) ↔
      ω.2 none = g univ ∧ ∀ e : Branch H,
        if ω.1 e then ω.2 (some e) = g e.1 else g e.1 = g (parentCluster H e.1) := by
  have hbr : ∀ e : Branch H, state H ω e.1 =
      if ω.1 e then ω.2 (some e) else state H ω (parentCluster H e.1) := by
    intro e
    unfold state
    rw [source_branch hH e]
    split_ifs <;> rfl
  constructor
  · intro h
    refine ⟨?_, fun e => ?_⟩
    · rw [← h univ hH.1]; unfold state; rw [source_univ]
    · have he := h e.1 e.2.1
      have hp := h _ (hH.parentCluster_mem e.2.1 e.2.2)
      rw [hbr e] at he
      split_ifs at he ⊢ with hR
      · exact he
      · rw [← he, hp]
  · rintro ⟨h0, h⟩
    -- from the root down: by induction on the number of taxa outside the cluster
    suffices ∀ n, ∀ D ∈ H, Dᶜ.card = n → state H ω D = g D from
      fun D hD => this _ D hD rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro D hD hn
    by_cases hDu : D = univ
    · subst hDu; unfold state; rw [source_univ, h0]
    · let e : Branch H := ⟨D, hD, hDu⟩
      have hP := hH.parentCluster_mem hD hDu
      have hlt : (parentCluster H D)ᶜ.card < n := by
        rw [← hn, card_compl, card_compl]
        have h1 := card_lt_card (hH.ssubset_parentCluster hD hDu)
        have h2 := card_le_univ (parentCluster H D)
        omega
      have := h e
      rw [show D = e.1 from rfl, hbr e]
      split_ifs at this ⊢ with hR
      · exact this
      · rw [ih _ hlt _ hP rfl, ← this]

/-- **The model is the Jukes–Cantor model.** The states at the clusters of `H` have the law of the
Jukes–Cantor model on the tree: uniform at the root, and along each branch the Jukes–Cantor
transition from the state at its parent. -/
theorem sum_inputProb_states_eq (hH : IsHierarchy H) (g : Finset X → Fin 4) :
    ∑ ω, inputProb H ℓ ω * (if ∀ D ∈ H, state H ω D = g D then 1 else 0) =
      1 / 4 * ∏ e : Branch H, jcProb (ℓ e.1) (g (parentCluster H e.1)) (g e.1) := by
  simp_rw [states_eq_iff hH]
  -- the factor of a branch, given whether it is replaced and its uniform state
  let φ : Branch H → Bool → Fin 4 → ℝ := fun e b v =>
    (if b then 1 - keep (ℓ e.1) else keep (ℓ e.1)) * (1 / 4) *
      (if (if b then v = g e.1 else g e.1 = g (parentCluster H e.1)) then 1 else 0)
  let A : Fin 4 → ℝ := fun u0 => 1 / 4 * if u0 = g univ then 1 else 0
  have hfactor : ∀ (R : Branch H → Bool) (U : Option (Branch H) → Fin 4),
      inputProb H ℓ (R, U) * (if U none = g univ ∧ ∀ e : Branch H,
        (if R e then U (some e) = g e.1 else g e.1 = g (parentCluster H e.1)) then 1 else 0) =
      A (U none) * ∏ e, φ e (R e) (U (some e)) := by
    intro R U
    by_cases hall : U none = g univ ∧ ∀ e : Branch H,
        (if R e then U (some e) = g e.1 else g e.1 = g (parentCluster H e.1))
    · rw [ite_eq_left hall]
      have hprod : ∏ e, φ e (R e) (U (some e)) =
          replProb H ℓ R * (1 / 4) ^ Fintype.card (Branch H) := by
        rw [replProb, ← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_congr rfl fun e _ => ?_
        simp only [φ, ite_eq_left (hall.2 e)]
        ring
      rw [hprod]
      simp only [A, ite_eq_left hall.1, inputProb, Fintype.card_option, pow_succ]
      ring
    · rw [ite_eq_right hall, mul_zero]
      by_cases h0 : U none = g univ
      · have : ¬ ∀ e : Branch H,
            (if R e then U (some e) = g e.1 else g e.1 = g (parentCluster H e.1)) :=
          fun h => hall ⟨h0, h⟩
        push Not at this
        obtain ⟨e, he⟩ := this
        rw [prod_eq_zero (mem_univ e) (by simp only [φ, ite_eq_right he, mul_zero]), mul_zero]
      · simp [A, h0]
  rw [Fintype.sum_prod_type]
  simp_rw [hfactor]
  -- the root state and the states of the branches are independent and uniform
  have hU : ∀ R : Branch H → Bool, ∑ U : Option (Branch H) → Fin 4,
      A (U none) * ∏ e, φ e (R e) (U (some e)) = (∑ u0, A u0) * ∏ e, ∑ v, φ e (R e) v := by
    intro R
    rw [← (Equiv.piOptionEquivProd (β := fun _ => Fin 4)).symm.sum_comp, Fintype.sum_prod_type,
      sum_mul]
    refine sum_congr rfl fun u0 _ => ?_
    simp only [Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk]
    rw [← mul_sum]
    congr 1
    exact sum_prod_eq (fun (e : Branch H) (v : Fin 4) => φ e (R e) v)
  simp_rw [hU]
  rw [← mul_sum, sum_prod_eq (fun (e : Branch H) (b : Bool) => ∑ v, φ e b v)]
  congr 1
  · simp [A]
  · refine prod_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool, jcProb_eq]
    simp only [φ, ite_true, Bool.false_eq_true, ite_false]
    rw [← mul_sum, ← mul_sum, Finset.sum_ite_eq' univ (g e.1) (fun _ => (1 : ℝ))]
    simp only [mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin]
    by_cases hg : g (parentCluster H e.1) = g e.1
    · rw [ite_eq_left hg.symm, ite_eq_left hg]; ring
    · rw [ite_eq_right (Ne.symm hg), ite_eq_right hg]; ring

end Law

end External.JukesCantor1969
