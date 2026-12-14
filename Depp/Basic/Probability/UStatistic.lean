module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hoeffding's inequality for U-statistics

The U-statistic of degree `b` with kernel `h : (Fin b → S) → ℝ` on a sample `x : Fin n → S` is the
mean of `h` over the subsets of size `b` of the sample's indices, the kernel taking the elements of
each subset in increasing order of index (`uStat`). The kernel need not be symmetric.

For independent observations with a common law `μ` and a kernel with values in `[a, c]`, the
U-statistic minus its mean `∫ h d(μ^b)` has a sub-Gaussian moment generating function with
parameter `((c - a)/2)^2 / ⌊n/b⌋` (`hasSubgaussianMGF_uStat_sub`), so that
`P(U − E U ≥ t) ≤ exp(−2 ⌊n/b⌋ t² / (c − a)²)` for `t ≥ 0` (`measureReal_uStat_sub_ge_le`).

The proof is Hoeffding's argument. With `k = ⌊n/b⌋`, the U-statistic is the average, over the
permutations `π` of the indices, of the mean `W(π)` of the kernel on the `k` disjoint blocks
`π({ib, …, ib + b − 1})`, `i < k` (`uStat_eq_sum_perm`): every subset of size `b` is the image of a
block under the same number of permutations (`sum_perm_map_eq`). By the convexity of `exp`,
`E exp(s(U − EU)) ≤ avg_π E exp(s(W(π) − EU))`, and each `W(π)` is the mean of `k` independent
variables with values in `[a, c]` and mean `EU` (`iIndepFun.blocks`, `iIndepFun.map_comp_eq_pi`), to
which Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) applies.

* `uStat`: the U-statistic; `uStat_neg`: that of `-h` is `-uStat h`; `measurable_uStat`.
* `integral_uStat`: its mean is `∫ h d(μ^b)` when `b ≤ n`.
* `hasSubgaussianMGF_uStat_sub`, `measureReal_uStat_sub_ge_le`: Hoeffding's inequality.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {P : Measure Ω}

/-- The U-statistic of degree `b` with kernel `h` on the sample `x`: the mean of `h` over the
subsets of size `b` of the sample's indices, each subset's elements taken in increasing order. -/
def uStat {b n : ℕ} (h : (Fin b → S) → ℝ) (x : Fin n → S) : ℝ :=
  ((n.choose b : ℕ) : ℝ)⁻¹ *
    ∑ s : {s : Finset (Fin n) // s.card = b}, h (x ∘ s.1.orderEmbOfFin s.2)

theorem uStat_neg {b n : ℕ} (h : (Fin b → S) → ℝ) (x : Fin n → S) :
    uStat (fun y => -h y) x = -uStat h x := by
  simp [uStat, Finset.sum_neg_distrib]

theorem measurable_uStat {b n : ℕ} {h : (Fin b → S) → ℝ} (hh : Measurable h) :
    Measurable (uStat h : (Fin n → S) → ℝ) := by
  unfold uStat
  refine measurable_const.mul (Finset.measurable_sum _ fun s _ => hh.comp ?_)
  exact measurable_pi_iff.2 fun j => measurable_pi_apply _

/-- Independent observations with a common law `μ`, taken at distinct indices, have the product
law. -/
theorem iIndepFun.map_comp_eq_pi {ι κ : Type*} [Fintype κ] {X : ι → Ω → S}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) {μ : Measure S}
    [IsProbabilityMeasure μ] (hlaw : ∀ i, P.map (X i) = μ) {g : κ → ι}
    (hg : Function.Injective g) :
    P.map (fun ω j => X (g j) ω) = Measure.pi fun _ : κ => μ := by
  rw [(hindep.precomp hg).map_fun_eq_pi_map (fun j => (hX (g j)).aemeasurable)]
  congr 1
  funext j
  exact hlaw (g j)

/-- Independent observations with a common law, grouped in disjoint blocks: the blocks are
independent. -/
theorem iIndepFun.blocks {ι α β : Type*} [Fintype α] [Fintype β] {X : ι → Ω → S}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) {μ : Measure S}
    [IsProbabilityMeasure μ] (hlaw : ∀ i, P.map (X i) = μ) {G : α × β → ι}
    (hG : Function.Injective G) :
    iIndepFun (fun (a : α) ω (j : β) => X (G (a, j)) ω) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmeas : ∀ a, Measurable (fun ω (j : β) => X (G (a, j)) ω) :=
    fun a => measurable_pi_iff.2 (fun j => hX _)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun a => (hmeas a).aemeasurable)]
  have hG' : ∀ a, Function.Injective (fun j : β => G (a, j)) :=
    fun a j j' h => by simpa using hG h
  have hZ : Measurable (fun ω (p : α × β) => X (G p) ω) := measurable_pi_iff.2 (fun p => hX _)
  have hcurry : (fun ω (a : α) (j : β) => X (G (a, j)) ω) =
      (MeasurableEquiv.curry α β S) ∘ (fun ω p => X (G p) ω) := by
    ext; rfl
  have hcur := Measure.infinitePi_map_curry (fun (_ : α) (_ : β) => μ)
  simp only [Measure.infinitePi_eq_pi] at hcur
  rw [hcurry, ← Measure.map_map (MeasurableEquiv.curry α β S).measurable hZ,
    iIndepFun.map_comp_eq_pi hX hindep hlaw hG, hcur]
  congr 1
  funext a
  exact (iIndepFun.map_comp_eq_pi hX hindep hlaw (hG' a)).symm

/-- Every subset of size `b` of `Fin n` is the image of a given one, `B`, under `n! / C(n, b)`
permutations. -/
theorem sum_perm_map_eq {n b : ℕ} {B : Finset (Fin n)} (hB : B.card = b)
    (f : {s : Finset (Fin n) // s.card = b} → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f ⟨B.map σ.toEmbedding, by rw [card_map, hB]⟩ =
      ((n.factorial : ℝ) / n.choose b) * ∑ s, f s := by
  classical
  set Φ : Equiv.Perm (Fin n) → {s : Finset (Fin n) // s.card = b} :=
    fun σ => ⟨B.map σ.toEmbedding, by rw [card_map, hB]⟩ with hΦ
  have hmul : ∀ σ τ : Equiv.Perm (Fin n),
      B.map (τ * σ).toEmbedding = (B.map σ.toEmbedding).map τ.toEmbedding := by
    intro σ τ
    rw [Finset.map_map]
    congr 1
  -- all fibers of `Φ` have the same size
  have hfib : ∀ s t : {s : Finset (Fin n) // s.card = b},
      #{σ | Φ σ = s} = #{σ | Φ σ = t} := by
    intro s t
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq s.1 t.1 (by rw [s.2, t.2])
    refine Finset.card_nbij' (τ * ·) (τ⁻¹ * ·) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      apply Subtype.ext
      rw [hΦ] at hσ ⊢
      simp only at hσ ⊢
      subst hσ
      rw [hmul]
      exact hτ
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      apply Subtype.ext
      rw [hΦ] at hσ ⊢
      simp only at hσ ⊢
      subst hσ
      have hτ' : (s.1.map τ.toEmbedding) = B.map σ.toEmbedding := hτ
      rw [hmul, ← hτ', Finset.map_map]
      ext x
      simp
    · intro σ _
      simp
    · intro σ _
      simp
  set s₀ : {s : Finset (Fin n) // s.card = b} := ⟨B, hB⟩
  set c := #{σ | Φ σ = s₀} with hc
  have hcard : (n.factorial : ℝ) = n.choose b * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n))))
      (t := univ) (f := Φ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    simp_rw [hfib _ s₀] at h1
    rw [sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul] at h1
    exact_mod_cast h1
  have hbn : b ≤ n := by
    rw [← hB]
    exact (card_le_univ B).trans (by simp)
  have hC : (n.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn).ne'
  rw [← Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n))) Φ, hcard,
    mul_div_cancel_left₀ _ hC, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl (fun σ hσ => congrArg f (mem_filter.1 hσ).2), sum_const, hfib s s₀,
    nsmul_eq_mul]

/-- The block `{ib, …, ib + b − 1}` of `Fin n`, for `i < ⌊n/b⌋`. -/
def uStatBlock (n b : ℕ) (i : Fin (n / b)) : Finset (Fin n) :=
  univ.map ⟨fun j : Fin b => Fin.castLE (Nat.div_mul_le_self n b) (finProdFinEquiv (i, j)),
    fun _ _ h => by simpa using h⟩

theorem card_uStatBlock (n b : ℕ) (i : Fin (n / b)) : (uStatBlock n b i).card = b := by
  simp [uStatBlock]

theorem disjoint_uStatBlock {n b : ℕ} {i i' : Fin (n / b)} (h : i ≠ i') :
    Disjoint (uStatBlock n b i) (uStatBlock n b i') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [uStatBlock, mem_map, mem_univ, true_and] at hx hx'
  obtain ⟨j, rfl⟩ := hx
  obtain ⟨j', hj'⟩ := hx'
  have h2 : Fin.castLE (Nat.div_mul_le_self n b) (finProdFinEquiv (i', j')) =
      Fin.castLE (Nat.div_mul_le_self n b) (finProdFinEquiv (i, j)) := hj'
  have := finProdFinEquiv.injective (Fin.castLE_injective _ h2)
  exact h (congrArg Prod.fst this).symm

/-- Hoeffding's representation: the U-statistic is the average, over the permutations `π` of the
indices, of the mean of the kernel on the blocks `π({ib, …, ib + b − 1})`, `i < ⌊n/b⌋`. -/
theorem uStat_eq_sum_perm {b n : ℕ} (hk : 0 < n / b) (h : (Fin b → S) → ℝ) (x : Fin n → S) :
    uStat h x = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ((n / b : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n / b), h (x ∘ ((uStatBlock n b i).map σ.toEmbedding).orderEmbOfFin
        (by rw [card_map, card_uStatBlock])) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun hb => by simp [hb] at hk
  have hbn : b ≤ n := (Nat.div_pos_iff.1 hk).2
  have key : ∀ i : Fin (n / b), ∑ σ : Equiv.Perm (Fin n),
      h (x ∘ ((uStatBlock n b i).map σ.toEmbedding).orderEmbOfFin
        (by rw [card_map, card_uStatBlock])) =
      ((n.factorial : ℝ) / n.choose b) *
        ∑ s : {s : Finset (Fin n) // s.card = b}, h (x ∘ s.1.orderEmbOfFin s.2) :=
    fun i => sum_perm_map_eq (card_uStatBlock n b i) (fun s => h (x ∘ s.1.orderEmbOfFin s.2))
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, key, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk' : ((n / b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hC : (n.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn).ne'
  rw [uStat]
  field_simp

/-- The mean of a U-statistic of independent observations with a common law `μ` is the mean of its
kernel under `μ^b`. -/
theorem integral_uStat {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    {μ : Measure S} [IsProbabilityMeasure μ] (hlaw : ∀ i, P.map (X i) = μ) {b n : ℕ}
    (hbn : b ≤ n) {h : (Fin b → S) → ℝ} (hh : Measurable h) {a c : ℝ}
    (hac : ∀ y, h y ∈ Set.Icc a c) :
    P[fun ω => uStat h (fun i : Fin n => X i ω)] = ∫ y, h y ∂(Measure.pi fun _ => μ) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hterm : ∀ s : {s : Finset (Fin n) // s.card = b},
      ∫ ω, h ((fun i : Fin n => X i ω) ∘ s.1.orderEmbOfFin s.2) ∂P =
        ∫ y, h y ∂(Measure.pi fun _ => μ) := by
    intro s
    have hg : Function.Injective (fun j : Fin b => ((s.1.orderEmbOfFin s.2 j : Fin n) : ℕ)) :=
      Fin.val_injective.comp (s.1.orderEmbOfFin s.2).injective
    have hm : Measurable (fun ω (j : Fin b) => X ((s.1.orderEmbOfFin s.2 j : Fin n) : ℕ) ω) :=
      measurable_pi_iff.2 (fun j => hX _)
    rw [← iIndepFun.map_comp_eq_pi hX hindep hlaw hg,
      integral_map hm.aemeasurable hh.aestronglyMeasurable]
    rfl
  have hint : ∀ s : {s : Finset (Fin n) // s.card = b},
      Integrable (fun ω => h ((fun i : Fin n => X i ω) ∘ s.1.orderEmbOfFin s.2)) P := by
    intro s
    refine Integrable.of_mem_Icc a c ?_ (ae_of_all _ fun ω => hac _)
    exact (hh.comp (measurable_pi_iff.2 (fun j => hX _))).aemeasurable
  have hC : (n.choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn).ne'
  simp only [uStat]
  rw [integral_const_mul, integral_finsetSum _ (fun s _ => hint s)]
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A convex combination of random variables whose moment generating functions are sub-Gaussian
with parameter `c`, independent or not, has a sub-Gaussian moment generating function with the same
parameter: Jensen's inequality for `exp`. -/
theorem HasSubgaussianMGF.sum_mul_of_sum_eq_one {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {W : ι → Ω → ℝ} {c : ℝ≥0} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hW : ∀ i ∈ s, HasSubgaussianMGF (W i) c P) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, w i * W i ω) c P := by
  have hle : ∀ t ω, exp (t * ∑ i ∈ s, w i * W i ω) ≤ ∑ i ∈ s, w i * exp (t * W i ω) := by
    intro t ω
    have := convexOn_exp.map_sum_le hw0 hw1 (p := fun i => t * W i ω)
      (fun i _ => Set.mem_univ _)
    simpa [smul_eq_mul, mul_sum, mul_left_comm] using this
  have hint : ∀ t, Integrable (fun ω => ∑ i ∈ s, w i * exp (t * W i ω)) P :=
    fun t => integrable_finsetSum _ fun i hi => ((hW i hi).integrable_exp_mul t).const_mul _
  have hmeas : ∀ t, AEStronglyMeasurable (fun ω => exp (t * ∑ i ∈ s, w i * W i ω)) P := by
    intro t
    have : AEStronglyMeasurable (fun ω => ∑ i ∈ s, w i * W i ω) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
        (hW i hi).aestronglyMeasurable.const_mul _
    exact continuous_exp.comp_aestronglyMeasurable (this.const_mul t)
  have hint' : ∀ t, Integrable (fun ω => exp (t * ∑ i ∈ s, w i * W i ω)) P := by
    intro t
    refine (hint t).mono' (hmeas t) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hle t ω
  refine ⟨hint', fun t => ?_⟩
  calc mgf (fun ω => ∑ i ∈ s, w i * W i ω) P t
      = ∫ ω, exp (t * ∑ i ∈ s, w i * W i ω) ∂P := rfl
    _ ≤ ∫ ω, ∑ i ∈ s, w i * exp (t * W i ω) ∂P := integral_mono (hint' t) (hint t) (hle t)
    _ = ∑ i ∈ s, w i * mgf (W i) P t := by
      rw [integral_finsetSum _ fun i hi => ((hW i hi).integrable_exp_mul t).const_mul _]
      simp only [integral_const_mul, mgf]
    _ ≤ ∑ i ∈ s, w i * exp (c * t ^ 2 / 2) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hW i hi).mgf_le t) (hw0 i hi)
    _ = exp (c * t ^ 2 / 2) := by rw [← sum_mul, hw1, one_mul]

/-- **Hoeffding's inequality for U-statistics**, sub-Gaussian form: for independent observations
with a common law `μ` and a kernel of degree `b` with values in `[a, c]`, the U-statistic minus its
mean has a sub-Gaussian moment generating function with parameter `((c - a)/2)^2 / ⌊n/b⌋`. -/
theorem hasSubgaussianMGF_uStat_sub {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {μ : Measure S} [IsProbabilityMeasure μ]
    (hlaw : ∀ i, P.map (X i) = μ) {b n : ℕ} (hk : 0 < n / b) {h : (Fin b → S) → ℝ}
    (hh : Measurable h) {a c : ℝ} (hac : ∀ y, h y ∈ Set.Icc a c) :
    HasSubgaussianMGF
      (fun ω => uStat h (fun i : Fin n => X i ω) - ∫ y, h y ∂(Measure.pi fun _ => μ))
      ((‖c - a‖₊ / 2) ^ 2 / (n / b : ℕ)) P := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set θ := ∫ y, h y ∂(Measure.pi fun _ : Fin b => μ) with hθ
  have hcard : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin (n / b)),
      ((uStatBlock n b i).map σ.toEmbedding).card = b := fun σ i => by
    rw [card_map, card_uStatBlock]
  -- `G σ (i, j)`: the `j`-th element of the `i`-th block under `σ`
  let G : Equiv.Perm (Fin n) → Fin (n / b) × Fin b → ℕ := fun σ p =>
    ((((uStatBlock n b p.1).map σ.toEmbedding).orderEmbOfFin (hcard σ p.1) p.2 : Fin n) : ℕ)
  have hG : ∀ σ, Function.Injective (G σ) := by
    rintro σ ⟨i, j⟩ ⟨i', j'⟩ hij
    have hv : (((uStatBlock n b i).map σ.toEmbedding).orderEmbOfFin (hcard σ i) j : Fin n) =
        ((uStatBlock n b i').map σ.toEmbedding).orderEmbOfFin (hcard σ i') j' :=
      Fin.val_injective hij
    by_cases hii : i = i'
    · subst hii
      rw [(orderEmbOfFin _ _).injective hv]
    · exfalso
      have hd : Disjoint ((uStatBlock n b i).map σ.toEmbedding)
          ((uStatBlock n b i').map σ.toEmbedding) :=
        (Finset.disjoint_map _).2 (disjoint_uStatBlock hii)
      exact Finset.disjoint_left.1 hd (orderEmbOfFin_mem _ _ j) (hv ▸ orderEmbOfFin_mem _ _ j')
  -- the centred kernel on the blocks
  let Y : Equiv.Perm (Fin n) → Fin (n / b) → Ω → ℝ := fun σ i ω =>
    h ((fun i : Fin n => X i ω) ∘ ((uStatBlock n b i).map σ.toEmbedding).orderEmbOfFin
      (hcard σ i)) - θ
  have hYsub : ∀ σ i, HasSubgaussianMGF (Y σ i) ((‖c - a‖₊ / 2) ^ 2) P := by
    intro σ i
    have hgi : Function.Injective (fun j => G σ (i, j)) := fun j j' hj => by
      simpa using hG σ hj
    have hm : Measurable (fun ω (j : Fin b) => X (G σ (i, j)) ω) :=
      measurable_pi_iff.2 fun j => hX _
    have hmean : P[fun ω => h (fun j => X (G σ (i, j)) ω)] = θ := by
      rw [hθ, ← iIndepFun.map_comp_eq_pi hX hindep hlaw hgi,
        integral_map hm.aemeasurable hh.aestronglyMeasurable]
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω => h (fun j => X (G σ (i, j)) ω))
      (hh.comp hm).aemeasurable (ae_of_all _ fun ω => hac _)
    rw [hmean] at hsg
    exact hsg
  have hYind : ∀ σ, iIndepFun (Y σ) P := fun σ =>
    (iIndepFun.blocks (μ := μ) hX hindep hlaw (hG σ)).comp (fun _ z => h z - θ)
      (fun _ => hh.sub_const θ)
  have hk0 : ((n / b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hW : ∀ σ, HasSubgaussianMGF (fun ω => ((n / b : ℕ) : ℝ)⁻¹ * ∑ i, Y σ i ω)
      ((‖c - a‖₊ / 2) ^ 2 / (n / b : ℕ)) P := by
    intro σ
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun (hYind σ) (s := univ)
      (c := fun _ => (‖c - a‖₊ / 2) ^ 2) (fun i _ => hYsub σ i)
    refine ⟨fun t => ?_, fun t => ?_⟩
    · simpa [mul_assoc, mul_comm, mul_left_comm] using
        hsum.integrable_exp_mul (t * ((n / b : ℕ) : ℝ)⁻¹)
    · rw [mgf_const_mul]
      refine (hsum.mgf_le _).trans_eq ?_
      congr 1
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsumθ : ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * θ = θ := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hrep : ∀ ω, uStat h (fun i : Fin n => X i ω) - θ = ∑ σ : Equiv.Perm (Fin n),
      (n.factorial : ℝ)⁻¹ * (((n / b : ℕ) : ℝ)⁻¹ * ∑ i, Y σ i ω) := by
    intro ω
    rw [uStat_eq_sum_perm hk, mul_sum, ← hsumθ, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hfun : (fun ω => uStat h (fun i : Fin n => X i ω) - θ) = fun ω =>
      ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * (((n / b : ℕ) : ℝ)⁻¹ * ∑ i, Y σ i ω) :=
    funext hrep
  rw [hfun]
  refine HasSubgaussianMGF.sum_mul_of_sum_eq_one (fun _ _ => by positivity) ?_ (fun σ _ => hW σ)
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Hoeffding's inequality for U-statistics**: for independent observations with a common law
`μ`, a kernel of degree `b` with values in `[a, c]` and `t ≥ 0`,
`P(U − E U ≥ t) ≤ exp(−2 ⌊n/b⌋ t² / (c − a)²)`. -/
theorem measureReal_uStat_sub_ge_le {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {μ : Measure S} [IsProbabilityMeasure μ]
    (hlaw : ∀ i, P.map (X i) = μ) (b n : ℕ) {h : (Fin b → S) → ℝ} (hh : Measurable h) {a c : ℝ}
    (hac : ∀ y, h y ∈ Set.Icc a c) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ uStat h (fun i : Fin n => X i ω) - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-2 * (n / b : ℕ) * t ^ 2 / (c - a) ^ 2) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (n / b) with hk | hk
  · rw [hk]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, exp_zero]
    exact measureReal_le_one
  · refine ((hasSubgaussianMGF_uStat_sub hX hindep hlaw hk hh hac).measure_ge_le ht).trans_eq ?_
    congr 1
    simp only [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_natCast,
      NNReal.coe_ofNat]
    rw [div_pow, sq_abs,
      show (2 : ℝ) * ((c - a) ^ 2 / 2 ^ 2 / ((n / b : ℕ) : ℝ)) =
        (c - a) ^ 2 / (2 * ((n / b : ℕ) : ℝ)) by ring, div_div_eq_mul_div]
    ring

end ProbabilityTheory
