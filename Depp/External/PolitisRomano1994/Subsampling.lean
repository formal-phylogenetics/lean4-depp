module

public import Depp.Basic.Probability.UStatistic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF

/-!
# Politis, Romano (1994): the subsampling distribution

D. N. Politis, J. P. Romano, *Large sample confidence regions based on subsamples under minimal
assumptions*, Ann. Statist. 22(4) (1994) 2031–2050, Section 2.1.

"`X_1, …, X_n` is a sample of `n` i.i.d. random variables taking values in an arbitrary sample space
`S`. The common probability measure generating the observations is denoted `P`." `θ(P)` is real,
`T_n = T_n(X_1, …, X_n)` is an estimator of `θ(P)`, and `J_n(P)` is "the sampling distribution of
`τ_n(T_n − θ(P))` based on a sample of size `n` from `P`, with corresponding c.d.f. denoted
`J_n(·, P)`".

In Lean the observations are `X 0, X 1, …` (indexed from `0`), measurable maps on a probability
space `(Ω, μ)`, independent (`iIndepFun X μ`) with the common law `P` (`μ.map (X i) = P`). The
statistic is a family `T n : (Fin n → S) → ℝ`, evaluated at the first `n` observations
(`sample X n`). `θ(P)` is a real number `θ`, and `τ` the normalizing sequence.

* `samplingDist`, `samplingCdf`: `J_n(P)` and `J_n(x, P)`, defined from `P` by the product measure
  `P^n`; `samplingDist_eq_map` gives `J_n(P)` as the law of `τ_n(T_n(X_1, …, X_n) − θ)`.
* `AssumptionA` (`pr1994:assumption-A`): `J_n(P)` converges weakly to a limit law `J(P)`.
* `Subsample`, `subsampleStat`: the `N_n = C(n, b)` subsets `Y_i` of size `b` of `{X_1, …, X_n}`, as
  sets of indices, and `S_{n,i}`, "the statistic `T_b` evaluated at the data set `Y_i`", the
  elements of `Y_i` taken in increasing order of index.
* `subsamplingCdf`: `L_n(x)` of (2.1); `subsamplingCdfTheta`: `U_n(x)` of the proof of Theorem 2.1,
  with `θ(P)` in place of `T_n`; `subsamplingQuantile`, `limitQuantile`: `c_n(1 − α)` and
  `c(1 − α, P)` of Theorem 2.1(iii).
* `integral_subsamplingCdfTheta`: `E[U_n(x)] = J_b(x, P)`.
* `equation2_4` (`pr1994:eq:2.4`), `equation2_4_neg`: the inequality of Hoeffding for `U_n(x)`, and
  the same for `t < 0`.
-/

@[expose] public noncomputable section

namespace External.PolitisRomano1994

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [MeasurableSpace S]

/-- The first `n` observations `X_1, …, X_n` (in Lean `X 0, …, X (n - 1)`). -/
def sample {Ω : Type*} (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Fin n → S := fun i => X i ω

/-- `J_n(P)`: the sampling distribution of `τ_n(T_n − θ(P))` based on a sample of size `n` from `P`,
the image of `P^n` under `x ↦ τ_n (T_n(x) − θ)`. -/
def samplingDist (P : Measure S) [IsProbabilityMeasure P] (T : (n : ℕ) → (Fin n → S) → ℝ)
    (θ : ℝ) (τ : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => P).map fun x => τ n * (T n x - θ)

/-- `J_n(x, P)`: the c.d.f. of `J_n(P)`. -/
def samplingCdf (P : Measure S) [IsProbabilityMeasure P] (T : (n : ℕ) → (Fin n → S) → ℝ)
    (θ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  cdf (samplingDist P T θ τ n) x

/-- **Assumption A** (`pr1994:assumption-A`, p. 2033): "`J_n(P)` converges weakly to a limit law
`J(P)` as `n → ∞`". -/
def AssumptionA (P : Measure S) [IsProbabilityMeasure P] (T : (n : ℕ) → (Fin n → S) → ℝ)
    (θ : ℝ) (τ : ℕ → ℝ) (J : ProbabilityMeasure ℝ) : Prop :=
  TendstoInDistribution (fun n (x : Fin n → S) => τ n * (T n x - θ)) atTop id
    (fun n => Measure.pi fun _ : Fin n => P) (J : Measure ℝ)

/-- The subsets of size `b` of a sample of size `n`, as sets of indices: "the `N_n = C(n, b)`
subsets of `{X_1, …, X_n}`". -/
abbrev Subsample (n b : ℕ) := {s : Finset (Fin n) // s.card = b}

/-- `S_{n,i}`: the statistic `T_b` evaluated at the subset `Y_i` of the sample `x`, its elements
taken in increasing order of index. -/
def subsampleStat (T : (n : ℕ) → (Fin n → S) → ℝ) {n b : ℕ} (x : Fin n → S)
    (s : Subsample n b) : ℝ :=
  T b (x ∘ s.1.orderEmbOfFin s.2)

/-- `L_n(x)` (2.1): `N_n⁻¹ Σ_{i ≤ N_n} 1{τ_b(S_{n,i} − T_n) ≤ x}` on the sample `x_1, …, x_n`, with
subsets of size `b`. -/
def subsamplingCdf (T : (n : ℕ) → (Fin n → S) → ℝ) (τ : ℕ → ℝ) (b : ℕ) {n : ℕ} (x : Fin n → S)
    (y : ℝ) : ℝ :=
  ((n.choose b : ℕ) : ℝ)⁻¹ *
    ∑ s : Subsample n b, if τ b * (subsampleStat T x s - T n x) ≤ y then 1 else 0

/-- `U_n(x) = N_n⁻¹ Σ_{i ≤ N_n} 1{τ_b[S_{n,i} − θ(P)] ≤ x}`, from the proof of Theorem 2.1. -/
def subsamplingCdfTheta (T : (n : ℕ) → (Fin n → S) → ℝ) (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ) {n : ℕ}
    (x : Fin n → S) (y : ℝ) : ℝ :=
  ((n.choose b : ℕ) : ℝ)⁻¹ *
    ∑ s : Subsample n b, if τ b * (subsampleStat T x s - θ) ≤ y then 1 else 0

/-- `c_n(1 − α) = inf{x : L_n(x) ≥ 1 − α}`. -/
def subsamplingQuantile (T : (n : ℕ) → (Fin n → S) → ℝ) (τ : ℕ → ℝ) (b : ℕ) {n : ℕ}
    (x : Fin n → S) (α : ℝ) : ℝ :=
  sInf {y | 1 - α ≤ subsamplingCdf T τ b x y}

/-- `c(1 − α, P) = inf{x : J(x, P) ≥ 1 − α}`. -/
def limitQuantile (J : ProbabilityMeasure ℝ) (α : ℝ) : ℝ :=
  sInf {y | 1 - α ≤ cdf (J : Measure ℝ) y}

/-- The kernel of the U-statistic `U_n(x)`: `y ↦ 1{τ_b(T_b(y) − θ) ≤ x}`. -/
def kernel (T : (n : ℕ) → (Fin n → S) → ℝ) (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ) (x : ℝ)
    (y : Fin b → S) : ℝ :=
  if τ b * (T b y - θ) ≤ x then 1 else 0

omit [MeasurableSpace S] in
/-- `U_n(x)` is a U-statistic of degree `b`. -/
theorem subsamplingCdfTheta_eq_uStat (T : (n : ℕ) → (Fin n → S) → ℝ) (θ : ℝ) (τ : ℕ → ℝ)
    (b : ℕ) {n : ℕ} (x : Fin n → S) (y : ℝ) :
    subsamplingCdfTheta T θ τ b x y = uStat (kernel T θ τ b y) x :=
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → S} {P : Measure S}
  [IsProbabilityMeasure P] {T : (n : ℕ) → (Fin n → S) → ℝ}

/-- `J_n(P)` is the law of `τ_n(T_n(X_1, …, X_n) − θ(P))`. -/
theorem samplingDist_eq_map (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    samplingDist P T θ τ n = μ.map fun ω => τ n * (T n (sample X n ω) - θ) := by
  have hs : Measurable fun ω (i : Fin n) => X (i : ℕ) ω := measurable_pi_iff.2 fun i => hX _
  have hf : Measurable fun x : Fin n → S => τ n * (T n x - θ) :=
    measurable_const.mul ((hT n).sub_const θ)
  rw [samplingDist, ← iIndepFun.map_comp_eq_pi hX hindep hlaw (g := fun i : Fin n => (i : ℕ))
    Fin.val_injective, Measure.map_map hf hs]
  rfl

instance (P : Measure S) [IsProbabilityMeasure P] (T : (n : ℕ) → (Fin n → S) → ℝ) (θ : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (samplingDist P T θ τ n) := by
  unfold samplingDist
  infer_instance

theorem measurable_kernel (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ) (x : ℝ) :
    Measurable (kernel T θ τ b x) :=
  Measurable.ite (measurableSet_le (measurable_const.mul ((hT b).sub_const θ)) measurable_const)
    measurable_const measurable_const

omit [MeasurableSpace S] [IsProbabilityMeasure P] in
theorem kernel_mem_Icc (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ) (x : ℝ) (y : Fin b → S) :
    kernel T θ τ b x y ∈ Set.Icc 0 1 := by
  unfold kernel
  split_ifs <;> simp

/-- The kernel of `U_n(x)` has the mean `J_b(x, P)`. -/
theorem integral_kernel (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ) (x : ℝ) :
    ∫ y, kernel T θ τ b x y ∂(Measure.pi fun _ : Fin b => P) = samplingCdf P T θ τ b x := by
  have hf : Measurable fun y : Fin b → S => τ b * (T b y - θ) :=
    measurable_const.mul ((hT b).sub_const θ)
  have hset : MeasurableSet {y : Fin b → S | τ b * (T b y - θ) ≤ x} :=
    measurableSet_le hf measurable_const
  have hk : kernel T θ τ b x = Set.indicator {y | τ b * (T b y - θ) ≤ x} 1 := by
    funext y
    simp [kernel, Set.indicator_apply]
  rw [hk, integral_indicator_one hset, samplingCdf, cdf_eq_real, samplingDist,
    measureReal_def, measureReal_def, Measure.map_apply hf measurableSet_Iic]
  rfl

/-- `E[U_n(x)] = J_b(x, P)` (p. 2034), for `b ≤ n`. -/
theorem integral_subsamplingCdfTheta (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) {b n : ℕ}
    (hbn : b ≤ n) (x : ℝ) :
    μ[fun ω => subsamplingCdfTheta T θ τ b (sample X n ω) x] = samplingCdf P T θ τ b x := by
  rw [← integral_kernel hT θ τ b x]
  exact integral_uStat hX hindep hlaw hbn (measurable_kernel hT θ τ b x)
    (kernel_mem_Icc θ τ b x)

/-- **(2.4)** (`pr1994:eq:2.4`, p. 2034): "By an inequality of Hoeffding [see Serfling (1980),
Theorem A, page 201]: for any `t > 0`, `Prob_P{U_n(x) − J_b(x, P) ≥ t} ≤ exp{−2[n/b]t²}`." -/
theorem equation2_4 (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) (b n : ℕ)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ subsamplingCdfTheta T θ τ b (sample X n ω) x - samplingCdf P T θ τ b x} ≤
      Real.exp (-2 * (n / b : ℕ) * t ^ 2) := by
  have h := measureReal_uStat_sub_ge_le hX hindep hlaw b n (measurable_kernel hT θ τ b x)
    (kernel_mem_Icc θ τ b x) ht.le
  rw [integral_kernel hT θ τ b x,
    show -2 * ((n / b : ℕ) : ℝ) * t ^ 2 / (1 - 0) ^ 2 = -2 * (n / b : ℕ) * t ^ 2 by ring] at h
  exact h

/-- **(2.4) for `t < 0`** (`pr1994:eq:2.4`, p. 2034): "One can obtain a similar inequality for
`t < 0` by considering the U-statistic `−U_n(x)`":
`Prob_P{U_n(x) − J_b(x, P) ≤ t} ≤ exp{−2[n/b]t²}`. -/
theorem equation2_4_neg (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) (b n : ℕ)
    (x : ℝ) {t : ℝ} (ht : t < 0) :
    μ.real {ω | subsamplingCdfTheta T θ τ b (sample X n ω) x - samplingCdf P T θ τ b x ≤ t} ≤
      Real.exp (-2 * (n / b : ℕ) * t ^ 2) := by
  have hm : Measurable fun y => -kernel T θ τ b x y := (measurable_kernel hT θ τ b x).neg
  have hb : ∀ y, -kernel T θ τ b x y ∈ Set.Icc (-1) 0 := fun y => by
    have := kernel_mem_Icc (T := T) θ τ b x y
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h := measureReal_uStat_sub_ge_le hX hindep hlaw b n hm hb (neg_nonneg.2 ht.le)
  have hneg : ∀ ω, uStat (fun y => -kernel T θ τ b x y) (fun i : Fin n => X i ω) =
      -uStat (kernel T θ τ b x) (fun i : Fin n => X i ω) := fun ω => uStat_neg _ _
  simp only [hneg] at h
  rw [integral_neg, integral_kernel hT θ τ b x,
    show -2 * ((n / b : ℕ) : ℝ) * (-t) ^ 2 / (0 - -1) ^ 2 = -2 * (n / b : ℕ) * t ^ 2 by ring] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  ext ω
  have e : subsamplingCdfTheta T θ τ b (sample X n ω) x =
      uStat (kernel T θ τ b x) (fun i : Fin n => X i ω) := rfl
  simp only [Set.mem_ofPred_eq, e]
  constructor <;> intro h' <;> linarith

end External.PolitisRomano1994
