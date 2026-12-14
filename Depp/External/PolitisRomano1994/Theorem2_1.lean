module

public import Depp.External.PolitisRomano1994.Subsampling
public import Depp.Basic.Probability.CDF
public import Depp.Basic.Probability.ConvergenceInMeasure

/-!
# Politis, Romano (1994), Theorem 2.1: the subsampling distribution converges

"THEOREM 2.1. Assume Assumption A. Also assume `τ_b/τ_n → 0`, `b → ∞` and `b/n → 0` as `n → ∞`.
Let `x` be a continuity point of `J(·, P)`." (p. 2033)

* `theorem2_1_i` (`pr1994:thm:2.1(i)`): `L_n(x) → J(x, P)` in probability.
* `theorem2_1_ii` (`pr1994:thm:2.1(ii)`): if `J(·, P)` is continuous, then
  `sup_x |L_n(x) − J_n(x, P)| → 0` in probability.
* `theorem2_1_iv_i`, `theorem2_1_iv_ii` (`pr1994:thm:2.1(iv)`): if `Σ_n exp{−d[n/b]} < ∞` for every
  `d > 0` and `τ_b(T_n − θ(P)) → 0` almost surely, the convergences of (i) and (ii) hold with
  probability one.

Part (iii) is in `Depp.External.PolitisRomano1994.Coverage`.

The normalizing constants are nonzero from some `n` on (`∀ᶠ n in atTop, τ n ≠ 0`), which the ratio
`τ_b/τ_n` of the hypotheses presupposes; `b` is a sequence `b : ℕ → ℕ` of subsample sizes. The
sample space `S`, the probability space `(Ω, μ)`, the observations `X`, their law `P`, the statistic
`T`, the parameter `θ` and the limit law `J` are as in `Depp.External.PolitisRomano1994.Subsampling`.
-/

@[expose] public noncomputable section

namespace External.PolitisRomano1994

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → S} {P : Measure S} [IsProbabilityMeasure P]
  {T : (n : ℕ) → (Fin n → S) → ℝ} {θ : ℝ} {τ : ℕ → ℝ} {b : ℕ → ℕ} {J : ProbabilityMeasure ℝ}

/-- **Theorem 2.1(i)** (`pr1994:thm:2.1(i)`, p. 2033): under Assumption A, `τ_b/τ_n → 0`, `b → ∞` and
`b/n → 0`, at a continuity point `x` of `J(·, P)`, "`L_n(x) → J(x, P)` in probability". -/
theorem theorem2_1_i (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    TendstoInMeasure μ (fun n ω => subsamplingCdf T τ (b n) (sample X n ω) x) atTop
      (fun _ => cdf (J : Measure ℝ) x) := by
  sorry

/-- **Theorem 2.1(ii)** (`pr1994:thm:2.1(ii)`, p. 2034): under the hypotheses of Theorem 2.1, "if
`J(·, P)` is continuous, then (2.2) `sup_x |L_n(x) − J_n(x, P)| → 0` in probability". -/
theorem theorem2_1_ii (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hJ : Continuous (cdf (J : Measure ℝ))) :
    TendstoInMeasure μ
      (fun n ω => ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y - samplingCdf P T θ τ n y|)
      atTop (fun _ => 0) := by
  sorry

/-- **Theorem 2.1(iv)**, for (i) (`pr1994:thm:2.1(iv)`, p. 2034): "Assume, for every `d > 0`,
`Σ_n exp{−d[n/b]} < ∞` and `τ_b(T_n − θ(P)) → 0` almost surely. Then the convergences in (i) and
(ii) hold with probability 1": at a continuity point `x` of `J(·, P)`, `L_n(x) → J(x, P)` almost
surely. -/
theorem theorem2_1_iv_i (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hsum : ∀ d > 0, Summable fun n => Real.exp (-d * (n / b n : ℕ)))
    (has : ∀ᵐ ω ∂μ, Tendsto (fun n => τ (b n) * (T n (sample X n ω) - θ)) atTop (𝓝 0)) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => subsamplingCdf T τ (b n) (sample X n ω) x) atTop
      (𝓝 (cdf (J : Measure ℝ) x)) := by
  sorry

/-- **Theorem 2.1(iv)**, for (ii) (`pr1994:thm:2.1(iv)`, p. 2034): under the hypotheses of (iv), if
`J(·, P)` is continuous, then `sup_x |L_n(x) − J_n(x, P)| → 0` almost surely. -/
theorem theorem2_1_iv_ii (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hsum : ∀ d > 0, Summable fun n => Real.exp (-d * (n / b n : ℕ)))
    (has : ∀ᵐ ω ∂μ, Tendsto (fun n => τ (b n) * (T n (sample X n ω) - θ)) atTop (𝓝 0))
    (hJ : Continuous (cdf (J : Measure ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y - samplingCdf P T θ τ n y|)
      atTop (𝓝 0) := by
  sorry

end External.PolitisRomano1994
