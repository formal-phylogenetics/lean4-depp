module

public import Depp.Defs
public import Depp.External.PolitisRomanoWolf1999.Subsampling

/-!
# Uncertainty: the subsampling correction

DEPP, *Uncertainty calculation* (pp. 21–22): "For each query, we randomly select m sites and mask
them as gaps", `r` times; the distances `D̂_1, …, D̂_r` computed from the masked sequences are
corrected as `D̃_i = √(m/n) (D̂_i − D̄) + D`, with `m = n / log^{0.1}(n)` and `n` the length of the
sequence. "The √(m/n) term adjusts for the
increased variance of estimates obtained from fewer data points." DEPP's motivation (p. 22) is
Theorem 2.2.1 of Politis, Romano, Wolf (1999), in its words: "the distribution of τ_b(θ̂_b − θ_n)
[sic: θ̂_n] converges to that of τ_n(θ̂_n − θ) as n → ∞ as long as b → ∞ and b/n → 0", with
`τ_n = √n` "by central theorem limit" [sic], "which gives us the √(m/n) correction term".

In Politis et al., `b` is the size of the subsample, and the factor `τ_b / τ_n = √(b/n)` is that of
`b`; so `m` is read here as the number of sites kept. As printed, `m` sites are masked and `n − m`
kept, and then `(n − m)/n → 1`, against the theorem's `b/n → 0`.

* `subsampleSize_tendsto_atTop`, `subsampleSize_div_tendsto_zero` (`rem:subsample-rate`): with
  `b = m = n / log^{0.1}(n)`, `b → ∞` and `b / n → 0`.
* `subsampleCorrection`, `subsampleCorrection_eq` (`rem:subsample-rate`): with `τ_n = √n`, rescaling
  `D̂_i − D̄` by `τ_m / τ_n` is the factor `√(m/n)`.
* `variance_subsample_correction` (`rem:subsample-rate`): for a mean of independent, identically
  distributed variables with finite variance, `√(m/n)` times the error of the mean of `m` of them
  has the variance of the error of the mean of `n`.
* `clt_rate` (`ext:clt-rate`): the rate `√n` for a sample mean.
* `subsampling_tendsto`, `subsampling_tendsto_uniformly` (`rem:subsample-rate`): the distribution of
  `τ_b(θ̂_b − θ̂_n)` over the subsets of size `b` of the sample converges to that of
  `τ_n(θ̂_n − θ)`, by Theorem 2.2.1 of Politis et al.
* `subsampling_tendsto_sqrt` (`rem:subsample-rate`): the same with DEPP's choices, `τ_n = √n` and
  subsamples of `⌊m⌋` observations, `m = n / log^{0.1}(n)`.
-/

@[expose] public noncomputable section

namespace Depp

open MeasureTheory ProbabilityTheory Filter Topology
open DeppChallenge (subsampleSize)
open External.PolitisRomanoWolf1999 External.PolitisRomano1994

/-- **The subsample size grows** (`rem:subsample-rate`, p. 21): `m = n / log^{0.1}(n) → ∞`. -/
theorem subsampleSize_tendsto_atTop :
    Tendsto (fun n : ℕ => subsampleSize n) atTop atTop := by
  refine Tendsto.comp (f := (Nat.cast : ℕ → ℝ)) (g := subsampleSize) ?_
    (tendsto_natCast_atTop_atTop (R := ℝ))
  -- for `x ≥ 3`, `log^{0.1} x ≤ x^{0.1}`, so `x / log^{0.1} x ≥ x^{0.9}`
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9))
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    exact lt_of_lt_of_le (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) hx
  have hl0 : 0 < Real.log x ^ (0.1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Real.log x ^ (0.1 : ℝ) ≤ x ^ (0.1 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (Real.log_le_self hx0.le) (by norm_num)
  rw [subsampleSize, le_div_iff₀ hl0]
  calc x ^ (0.9 : ℝ) * Real.log x ^ (0.1 : ℝ) ≤ x ^ (0.9 : ℝ) * x ^ (0.1 : ℝ) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

/-- **The subsamples are a vanishing fraction** (`rem:subsample-rate`, p. 21):
`m / n = 1 / log^{0.1}(n) → 0`. -/
theorem subsampleSize_div_tendsto_zero :
    Tendsto (fun n : ℕ => subsampleSize n / n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (Real.log x ^ (0.1 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp, subsampleSize]
  field_simp

/-- DEPP's corrected distance `D̃_i = √(m/n) (D̂_i − D̄) + D` (p. 21), for subsamples of size `m` of
a sequence of length `n`. -/
def subsampleCorrection (m n Dhat Dbar D : ℝ) : ℝ :=
  √(m / n) * (Dhat - Dbar) + D

/-- **The correction factor** (`rem:subsample-rate`, p. 22): with `τ_n = √n`, the deviation
`D̂_i − D̄` of a subsample estimate, rescaled by `τ_m / τ_n`, is `√(m/n) (D̂_i − D̄)`. -/
theorem subsampleCorrection_eq {m n : ℝ} (hm : 0 ≤ m) (Dhat Dbar D : ℝ) :
    subsampleCorrection m n Dhat Dbar D = (√m / √n) * (Dhat - Dbar) + D := by
  rw [subsampleCorrection, Real.sqrt_div hm]

/-- The variance of the mean of `m ≥ 1` independent, identically distributed variables is `1/m` of
their variance. -/
theorem variance_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) {m : ℕ} (hm : 0 < m) :
    Var[sampleMean Y m; P] = Var[Y 0; P] / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hfun : sampleMean Y m = fun ω => (m : ℝ)⁻¹ * (∑ k ∈ Finset.range m, Y k) ω := by
    funext ω
    rw [sampleMean, Finset.sum_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, IndepFun.variance_sum (fun i _ => hY i)
    (fun i _ j _ hij => hindep hij)]
  simp_rw [fun i => (hident i).variance_eq]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **The correction adjusts the variance** (`rem:subsample-rate`, p. 21): for independent,
identically distributed variables with finite variance, `√(m/n)` times the error of the mean of `m`
of them has the same variance as the error of the mean of `n` of them. -/
theorem variance_subsample_correction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (θ : ℝ) :
    Var[fun ω => √((m : ℝ) / n) * (sampleMean Y m ω - θ); P] =
      Var[fun ω => sampleMean Y n ω - θ; P] := by
  have hmeas : ∀ k, AEStronglyMeasurable (sampleMean Y k) P := fun k => by
    have : sampleMean Y k = fun ω => (∑ i ∈ Finset.range k, Y i ω) / k := rfl
    rw [this]
    have hY' : ∀ i, AEStronglyMeasurable (Y i) P := fun i => (hY i).aestronglyMeasurable
    fun_prop
  rw [variance_const_mul, variance_sub_const (hmeas m), variance_sub_const (hmeas n),
    variance_sampleMean hY hindep hident hm, variance_sampleMean hY hindep hident hn,
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **The rate `√n`** (`ext:clt-rate`, p. 22): "by central theorem limit [sic], for any estimator that can
be described as the sum of independent random variables, `τ_n = √n` is the correct choice". -/
theorem clt_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    Assumption2_2_1 (sampleMean Y) P[Y 0] (fun n => √n) P
      ⟨gaussianReal 0 (Var[Y 0; P]).toNNReal, inferInstance⟩ :=
  assumption2_2_1_sampleMean hY hindep hident

section Subsampling

variable {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → S} {P : Measure S} [IsProbabilityMeasure P]
  {T : (n : ℕ) → (Fin n → S) → ℝ} {θ : ℝ} {J : ProbabilityMeasure ℝ}

/-- **The subsampling distribution converges** (`rem:subsample-rate`, p. 22): "For a statistically
consistent estimator `θ̂_n` of a parameter `θ` based on `n` data points, if there is some rate of
convergence `τ_n` such that `τ_n(θ̂_n − θ)` weakly converges to some distribution as `n → ∞`
(Assumption 2.2.1 of Politis et al. 1999), then, under forgiving conditions, the distribution of
`τ_b(θ̂_b − θ_n)` [sic: `θ̂_n`] converges to that of `τ_n(θ̂_n − θ)` as `n → ∞` as long as `b → ∞` and
`b/n → 0` (see Theorem 2.2.1 in Politis et al. 1999)". The estimator is `θ̂_n = T_n(X_1, …, X_n)` for
independent observations with a common law; its consistency is not needed. The distribution of
`τ_b(θ̂_b − θ̂_n)` is the subsampling distribution `L_n`, over the subsets of size `b` of the sample;
the forgiving conditions are `τ_b/τ_n → 0` and, at the point `x`, the continuity of the limit law's
distribution function. Then `L_n(x) − Prob{τ_n(θ̂_n − θ) ≤ x} → 0` in probability. -/
theorem subsampling_tendsto (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) {τ : ℕ → ℝ} {b : ℕ → ℕ}
    (hA : Assumption2_2_1 (fun n ω => T n (sample X n ω)) θ τ μ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    TendstoInMeasure μ (fun n ω => subsamplingCdf T τ (b n) (sample X n ω) x -
      μ.real {ω' | τ n * (T n (sample X n ω') - θ) ≤ x}) atTop (fun _ => 0) := by
  have hL := theorem2_2_1_i hX hindep hlaw hT hA hτ hτb hb hbn hx
  have hJn : Tendsto (fun n => μ.real {ω' | τ n * (T n (sample X n ω') - θ) ≤ x}) atTop
      (𝓝 (cdf (J : Measure ℝ) x)) := by
    simp only [measureReal_le_eq_samplingCdf hX hindep hlaw hT]
    exact tendsto_samplingCdf ((assumption2_2_1_iff_assumptionA hX hindep hlaw hT).1 hA) hx
  rw [tendstoInMeasure_iff_measureReal_norm] at hL ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hL (ε / 2) (by positivity))
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [Metric.tendsto_nhds.1 hJn (ε / 2) (by positivity)] with n hn
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sub_zero] at hω ⊢
  rw [Real.dist_eq] at hn
  have := abs_sub_le (subsamplingCdf T τ (b n) (sample X n ω) x) (cdf (J : Measure ℝ) x)
    (μ.real {ω' | τ n * (T n (sample X n ω') - θ) ≤ x})
  rw [abs_sub_comm (cdf (J : Measure ℝ) x)] at this
  linarith

/-- **The subsampling distribution converges uniformly** (`rem:subsample-rate`, p. 22): the claim of
`subsampling_tendsto` uniformly in `x`, when the forgiving conditions are `τ_b/τ_n → 0` and the
continuity of the limit law's distribution function:
`sup_x |L_n(x) − Prob{τ_n(θ̂_n − θ) ≤ x}| → 0` in probability. -/
theorem subsampling_tendsto_uniformly (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) {τ : ℕ → ℝ} {b : ℕ → ℕ}
    (hA : Assumption2_2_1 (fun n ω => T n (sample X n ω)) θ τ μ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hJ : Continuous (cdf (J : Measure ℝ))) :
    TendstoInMeasure μ
      (fun n ω => ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y -
        μ.real {ω' | τ n * (T n (sample X n ω') - θ) ≤ y}|) atTop (fun _ => 0) :=
  theorem2_2_1_ii hX hindep hlaw hT hA hτ hτb hb hbn hJ

/-- **DEPP's subsampling** (`rem:subsample-rate`, p. 22): with `τ_n = √n` and subsamples of
`b = ⌊m⌋` observations, `m = n / log^{0.1}(n)` (DEPP's choices, with `m` read as the number of sites
kept, as in the module's documentation), the conditions of
`subsampling_tendsto` on `τ` and `b` hold, so that under Assumption 2.2.1 with the rate `√n`,
`L_n(x) − Prob{√n(θ̂_n − θ) ≤ x} → 0` in probability at every continuity point `x` of the limit
law. -/
theorem subsampling_tendsto_sqrt (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n))
    (hA : Assumption2_2_1 (fun n ω => T n (sample X n ω)) θ (fun n => √n) μ J) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    TendstoInMeasure μ (fun (n : ℕ) ω => subsamplingCdf T (fun n => √n) ⌊subsampleSize n⌋₊
      (sample X n ω) x - μ.real {ω' | √n * (T n (sample X n ω') - θ) ≤ x}) atTop
      (fun _ => 0) := by
  have hb : Tendsto (fun n : ℕ => ⌊subsampleSize n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp subsampleSize_tendsto_atTop
  have hbn : Tendsto (fun n : ℕ => ((⌊subsampleSize n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      subsampleSize_div_tendsto_zero (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : 0 ≤ subsampleSize n := by
      unfold subsampleSize
      exact div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hn') _)
    exact div_le_div_of_nonneg_right (Nat.floor_le hm) (by linarith)
  refine subsampling_tendsto hX hindep hlaw hT hA ?_ ?_ hb hbn hx
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  · have h := (Real.continuous_sqrt.tendsto 0).comp hbn
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _)]

end Subsampling

end Depp
