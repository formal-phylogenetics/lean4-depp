module

public import Depp.External.PolitisRomanoWolf1999.Rate
public import Depp.External.PolitisRomano1994.Theorem2_1

/-!
# Politis, Romano, Wolf (1999), Theorem 2.2.1: subsampling

DEPP (p. 22) cites Theorem 2.2.1 of the book, under its Assumption 2.2.1, for the convergence of the
subsampling distribution. The book is not available here. The theorem was first published as
Theorem 2.1 of D. N. Politis, J. P. Romano, *Large sample confidence regions based on subsamples
under minimal assumptions*, Ann. Statist. 22(4) (1994) 2031–2050, and its statement is taken from
there (`Depp.External.PolitisRomano1994`), with `θ̂_n = T_n(X_1, …, X_n)`.

* `assumption2_2_1_iff_assumptionA`: for independent observations with a common law `P`,
  Assumption 2.2.1 for `θ̂_n` is Assumption A of Politis and Romano (1994).
* `theorem2_2_1_i`, `theorem2_2_1_ii` (`prw:thm:2.2.1`): the convergence of the subsampling
  distribution `L_n` at the continuity points of the limit law, and uniformly when the limit law is
  continuous (parts (i) and (ii) of Politis and Romano's Theorem 2.1).
-/

@[expose] public noncomputable section

namespace External.PolitisRomanoWolf1999

open MeasureTheory ProbabilityTheory Filter Topology External.PolitisRomano1994

variable {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → S} {P : Measure S} [IsProbabilityMeasure P]
  {T : (n : ℕ) → (Fin n → S) → ℝ} {θ : ℝ} {τ : ℕ → ℝ} {b : ℕ → ℕ} {J : ProbabilityMeasure ℝ}

/-- For independent observations with a common law `P`, Assumption 2.2.1 for the estimator
`θ̂_n = T_n(X_1, …, X_n)` is Assumption A of Politis and Romano (1994). -/
theorem assumption2_2_1_iff_assumptionA (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) :
    Assumption2_2_1 (fun n ω => T n (sample X n ω)) θ τ μ J ↔ AssumptionA P T θ τ J := by
  have hm1 : ∀ n, Measurable fun x : Fin n → S => τ n * (T n x - θ) :=
    fun n => measurable_const.mul ((hT n).sub_const θ)
  have hm2 : ∀ n, Measurable fun ω => τ n * (T n (sample X n ω) - θ) :=
    fun n => (hm1 n).comp (measurable_sample hX n)
  have heq : (fun n => (⟨(Measure.pi fun _ : Fin n => P).map fun x => τ n * (T n x - θ),
      inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n => ⟨μ.map fun ω => τ n * (T n (sample X n ω) - θ), inferInstance⟩ := by
    funext n
    exact Subtype.ext (samplingDist_eq_map hX hindep hlaw hT θ τ n)
  unfold Assumption2_2_1 AssumptionA
  constructor
  · rintro ⟨-, hlim, htend⟩
    exact ⟨fun n => (hm1 n).aemeasurable, hlim, heq ▸ htend⟩
  · rintro ⟨-, hlim, htend⟩
    exact ⟨fun n => (hm2 n).aemeasurable, hlim, heq ▸ htend⟩

/-- **Theorem 2.2.1** (`prw:thm:2.2.1`), at a continuity point: under Assumption 2.2.1 for
`θ̂_n = T_n(X_1, …, X_n)`, with `τ_b/τ_n → 0`, `b → ∞` and `b/n → 0`, the subsampling distribution
`L_n(x)` converges in probability to `J(x)` at every continuity point `x` of the limit law `J`. The
statement is taken from the theorem's first publication, Politis and Romano (1994), Theorem 2.1(i)
(`External.PolitisRomano1994.theorem2_1_i`), the book being unavailable. -/
theorem theorem2_2_1_i (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n))
    (hA : Assumption2_2_1 (fun n ω => T n (sample X n ω)) θ τ μ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    TendstoInMeasure μ (fun n ω => subsamplingCdf T τ (b n) (sample X n ω) x) atTop
      (fun _ => cdf (J : Measure ℝ) x) :=
  theorem2_1_i hX hindep hlaw hT ((assumption2_2_1_iff_assumptionA hX hindep hlaw hT).1 hA) hτ
    hτb hb hbn hx

/-- **Theorem 2.2.1** (`prw:thm:2.2.1`), uniformly: under the hypotheses of `theorem2_2_1_i`, if the
limit law `J` has a continuous distribution function, then
`sup_x |L_n(x) − Prob{τ_n(θ̂_n − θ) ≤ x}| → 0` in probability. The statement is taken from the
theorem's first publication, Politis and Romano (1994), Theorem 2.1(ii)
(`External.PolitisRomano1994.theorem2_1_ii`), the book being unavailable. -/
theorem theorem2_2_1_ii (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n))
    (hA : Assumption2_2_1 (fun n ω => T n (sample X n ω)) θ τ μ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hJ : Continuous (cdf (J : Measure ℝ))) :
    TendstoInMeasure μ
      (fun n ω => ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y -
        μ.real {ω' | τ n * (T n (sample X n ω') - θ) ≤ y}|) atTop (fun _ => 0) := by
  simp only [measureReal_le_eq_samplingCdf hX hindep hlaw hT]
  exact theorem2_1_ii hX hindep hlaw hT ((assumption2_2_1_iff_assumptionA hX hindep hlaw hT).1 hA)
    hτ hτb hb hbn hJ

end External.PolitisRomanoWolf1999
