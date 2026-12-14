module

public import Depp.External.PolitisRomano1994.Subsampling
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Politis, Romano (1994), Theorem 2.1(iii): a counterexample

"(iii) Let `c_n(1 − α) = inf{x : L_n(x) ≥ 1 − α}`. Correspondingly, define
`c(1 − α, P) = inf{x : J(x, P) ≥ 1 − α}`. If `J(·, P)` is continuous at `c(1 − α, P)`, then
(2.3) `Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1 − α)} → 1 − α`, and the asymptotic coverage probability under
`P` of the interval `[T_n − τ_n⁻¹ c_n(1 − α), ∞)` is `1 − α`." (p. 2034)

`Theorem2_1_iii` is the statement (2.3), under the hypotheses of Theorem 2.1, for `0 < α < 1`, with
positive normalizing constants (which the interval presupposes; for `τ_n > 0` the interval covers
`θ(P)` exactly on the event of (2.3)) and a symmetric statistic (`T_n` of the observations in any
order, as "`T_b` evaluated at the data set `Y_i`" may be read to require). `not_theorem2_1_iii`
refutes it: continuity of `J(·, P)` at `c(1 − α, P)` does not suffice when `J(·, P)` is flat at the
level `1 − α` to the right of `c(1 − α, P)` and then jumps.

The counterexample, with `α = 1/2`: the observations are uniform on `[0, 1]`; `θ(P) = 0`, `τ_n = n`,
`b = ⌊n^{1/4}⌋` (`Nat.sqrt (Nat.sqrt n)`). For `m ≥ 1`, `g_m(x) = (max_i x_i)^m` is uniform on
`[0, 1]` under `P^m`; with `ε_m = 1/(4(m + 1))` and `q_m = 1/2 − ε_m`, the statistic is
`T_m(x) = W_m(g_m(x)) / m`, where `W_m(u) = u − q_m − 1` for `u ≤ q_m` and `W_m(u) = 0` otherwise
(and `T_0 = 0`). Then `J_m(P)` puts the mass `1/2 + ε_m` at `0` and spreads the rest uniformly on
`[−q_m − 1, −1]`, and converges weakly to the law `J` that puts the mass `1/2` at `0` and is uniform
with mass `1/2` on `[−3/2, −1]`. So `c(1/2, P) = −1`, where `J(·, P)` is continuous, and
`J(x, P) = 1/2` on `[−1, 0)`. The proportion of subsets `Y_i` of size `b` with `g_b(Y_i) > q_b` is a
U-statistic of mean `1/2 + ε_b`; by Hoeffding's inequality it exceeds `1/2` with probability at least
`1 − exp(−2⌊n/b⌋ε_b²) → 1`. On that event every `x < τ_n T_n` has `L_n(x) < 1/2`, so
`τ_n T_n ≤ c_n(1/2)`: the probability in (2.3) tends to `1`, not to `1/2`.
-/

@[expose] public noncomputable section

namespace External.PolitisRomano1994

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Theorem 2.1(iii)** (`pr1994:thm:2.1(iii)`, p. 2034), as printed: under the hypotheses of
Theorem 2.1, for a level `0 < α < 1`, a symmetric statistic and positive normalizing constants, if
`J(·, P)` is continuous at `c(1 − α, P)`, then (2.3) `Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1 − α)} → 1 − α`.
It is false (`not_theorem2_1_iii`). -/
def Theorem2_1_iii : Prop :=
  ∀ (S Ω : Type) [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) (P : Measure S) [IsProbabilityMeasure P] (T : (n : ℕ) → (Fin n → S) → ℝ)
    (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ → ℕ) (J : ProbabilityMeasure ℝ) (α : ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, μ.map (X i) = P) →
    (∀ n, Measurable (T n)) → (∀ n (σ : Equiv.Perm (Fin n)) x, T n (x ∘ σ) = T n x) →
    AssumptionA P T θ τ J → (∀ᶠ n in atTop, 0 < τ n) →
    Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0) → Tendsto b atTop atTop →
    Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0) → 0 < α → α < 1 →
    ContinuousAt (cdf (J : Measure ℝ)) (limitQuantile J α) →
    Tendsto (fun n => μ.real {ω | τ n * (T n (sample X n ω) - θ) ≤
      subsamplingQuantile T τ (b n) (sample X n ω) α}) atTop (𝓝 (1 - α))

/-- **Theorem 2.1(iii) is false** (`pr1994:thm:2.1(iii)-counterexample`): for uniform observations
on `[0, 1]` and the symmetric statistic of the module's documentation, all the hypotheses hold with
`α = 1/2`, and `Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1/2)} → 1`. -/
theorem not_theorem2_1_iii : ¬ Theorem2_1_iii := by
  sorry

end External.PolitisRomano1994
