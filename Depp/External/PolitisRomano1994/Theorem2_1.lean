module

public import Depp.External.PolitisRomano1994.Subsampling
public import Depp.Basic.Probability.CDF
public import Depp.Basic.Probability.ConvergenceInMeasure
public import Mathlib.Data.Rat.Denumerable

/-!
# Politis, Romano (1994), Theorem 2.1: the subsampling distribution converges

"THEOREM 2.1. Assume Assumption A. Also assume `τ_b/τ_n → 0`, `b → ∞` and `b/n → 0` as `n → ∞`.
Let `x` be a continuity point of `J(·, P)`." (p. 2033)

* `theorem2_1_i` (`pr1994:thm:2.1(i)`): `L_n(x) → J(x, P)` in probability.
* `theorem2_1_ii` (`pr1994:thm:2.1(ii)`): if `J(·, P)` is continuous, then
  `sup_x |L_n(x) − J_n(x, P)| → 0` in probability.
* `theorem2_1_iv_i`, `theorem2_1_iv_ii` (`pr1994:thm:2.1(iv)`): if `Σ_n exp{−d[n/b]} < ∞` for every
  `d > 0` and `τ_b(T_n − θ(P)) → 0` almost surely, the convergences of (i) and (ii) hold with
  probability one. Of the theorem's hypotheses, these use Assumption A and `b → ∞` only.

Part (iii) is in `Depp.External.PolitisRomano1994.Coverage`.

The proofs are Politis and Romano's. `U_n(x)`, the subsampling distribution with `θ(P)` in place of
`T_n`, is a U-statistic of degree `b` with mean `J_b(x, P)`, so that (2.4) gives
`U_n(x) − J_b(x, P) → 0` in probability (`tendstoInMeasure_subsamplingCdfTheta_sub`), and almost
surely under the hypothesis of (iv) by the Borel–Cantelli lemma
(`ae_tendsto_subsamplingCdfTheta_sub`). On the event `τ_b|θ(P) − T_n| ≤ ε`, whose probability tends
to `1` (`tendstoInMeasure_normalized_error`), `U_n(x − ε) ≤ L_n(x) ≤ U_n(x + ε)`
(`subsamplingCdfTheta_le_subsamplingCdf_le`), with `x ± ε` continuity points of `J(·, P)`
(`exists_continuousAt_cdf_sub_add`). For (ii), every subsequence has a further subsequence along
which `L_n(r) → J(r, P)` almost surely at all rationals `r` at once
(`MeasureTheory.exists_strictMono_forall_tendsto_ae`); then `L_n` converges at every point and, by
Pólya's theorem, uniformly (`tendsto_iSup_abs_sub_samplingCdf`). The supremum in (2.2) is
measurable, being the supremum over the rationals of right-continuous functions.

The normalizing constants are nonzero from some `n` on (`∀ᶠ n in atTop, τ n ≠ 0`), which the ratio
`τ_b/τ_n` of the hypotheses presupposes; `b` is a sequence `b : ℕ → ℕ` of subsample sizes. The
sample space `S`, the probability space `(Ω, μ)`, the observations `X`, their law `P`, the statistic
`T`, the parameter `θ` and the limit law `J` are as in
`Depp.External.PolitisRomano1994.Subsampling`.
-/

@[expose] public noncomputable section

namespace External.PolitisRomano1994

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [MeasurableSpace S] {T : (n : ℕ) → (Fin n → S) → ℝ}

/-! ### The subsampling distribution function -/

omit [MeasurableSpace S] in
theorem subsamplingCdf_nonneg (τ : ℕ → ℝ) (b : ℕ) {n : ℕ} (x : Fin n → S) (y : ℝ) :
    0 ≤ subsamplingCdf T τ b x y := by
  unfold subsamplingCdf
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
  split_ifs <;> norm_num

omit [MeasurableSpace S] in
theorem subsamplingCdf_le_one (τ : ℕ → ℝ) (b : ℕ) {n : ℕ} (x : Fin n → S) (y : ℝ) :
    subsamplingCdf T τ b x y ≤ 1 := by
  unfold subsamplingCdf
  rcases eq_or_ne ((n.choose b : ℕ) : ℝ) 0 with h | h
  · rw [h, inv_zero, zero_mul]
    exact zero_le_one
  · calc ((n.choose b : ℕ) : ℝ)⁻¹ *
          ∑ s : Subsample n b, (if τ b * (subsampleStat T x s - T n x) ≤ y then (1 : ℝ) else 0)
        ≤ ((n.choose b : ℕ) : ℝ)⁻¹ * ∑ _s : Subsample n b, (1 : ℝ) := by
          gcongr with s
          split_ifs <;> norm_num
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
            nsmul_eq_mul, mul_one, inv_mul_cancel₀ h]

omit [MeasurableSpace S] in
theorem monotone_subsamplingCdf (τ : ℕ → ℝ) (b : ℕ) {n : ℕ} (x : Fin n → S) :
    Monotone (subsamplingCdf T τ b x) := by
  intro y y' hy
  unfold subsamplingCdf
  gcongr with s
  split_ifs with h1 h2 <;> first | (exfalso; exact h2 (h1.trans hy)) | norm_num

omit [MeasurableSpace S] in
/-- `L_n` is right-continuous. -/
theorem continuousWithinAt_subsamplingCdf (τ : ℕ → ℝ) (b : ℕ) {n : ℕ} (x : Fin n → S)
    (y : ℝ) : ContinuousWithinAt (subsamplingCdf T τ b x) (Set.Ici y) y := by
  have hind : ∀ v : ℝ, ContinuousWithinAt (fun z : ℝ => if v ≤ z then (1 : ℝ) else 0)
      (Set.Ici y) y := by
    intro v
    rcases le_or_gt v y with hv | hv
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : y ≤ z)
      simp [hv.trans hz, hv]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsGE hv] with z hz
      simp [not_le.2 hz.2, not_le.2 hv]
  unfold subsamplingCdf
  exact (tendsto_finsetSum _ fun s _ => hind _).const_mul _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → S} {P : Measure S} [IsProbabilityMeasure P]
  {T : (n : ℕ) → (Fin n → S) → ℝ} {θ : ℝ} {τ : ℕ → ℝ} {b : ℕ → ℕ} {J : ProbabilityMeasure ℝ}

theorem measurable_sample (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (sample X n) :=
  measurable_pi_iff.2 fun _ => hX _

theorem measurable_subsamplingCdf (hX : ∀ i, Measurable (X i)) (hT : ∀ n, Measurable (T n))
    (τ : ℕ → ℝ) (b n : ℕ) (y : ℝ) :
    Measurable fun ω => subsamplingCdf T τ b (sample X n ω) y := by
  unfold subsamplingCdf subsampleStat
  refine measurable_const.mul (Finset.measurable_sum _ fun s _ => ?_)
  refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
  refine measurable_const.mul (Measurable.sub ?_ ((hT n).comp (measurable_sample hX n)))
  exact (hT b).comp (measurable_pi_iff.2 fun j => hX _)

omit [IsProbabilityMeasure μ] in
/-- `J_n(x, P) = Prob_P{τ_n(T_n − θ(P)) ≤ x}`. -/
theorem measureReal_le_eq_samplingCdf (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (θ : ℝ) (τ : ℕ → ℝ) (n : ℕ)
    (y : ℝ) :
    μ.real {ω | τ n * (T n (sample X n ω) - θ) ≤ y} = samplingCdf P T θ τ n y := by
  have hm : Measurable fun ω => τ n * (T n (sample X n ω) - θ) :=
    measurable_const.mul (((hT n).comp (measurable_sample hX n)).sub_const θ)
  rw [samplingCdf, cdf_eq_real, samplingDist_eq_map hX hindep hlaw hT,
    map_measureReal_apply hm measurableSet_Iic]
  rfl

omit [MeasurableSpace S] in
/-- The sandwich of the proof of Theorem 2.1: when `τ_b|T_n − θ(P)| ≤ δ`,
`U_n(y − δ) ≤ L_n(y) ≤ U_n(y + δ)`. -/
theorem subsamplingCdfTheta_le_subsamplingCdf_le (θ : ℝ) (τ : ℕ → ℝ) (b : ℕ) {n : ℕ}
    (x : Fin n → S) {δ : ℝ} (hR : |τ b * (T n x - θ)| ≤ δ) (y : ℝ) :
    subsamplingCdfTheta T θ τ b x (y - δ) ≤ subsamplingCdf T τ b x y ∧
      subsamplingCdf T τ b x y ≤ subsamplingCdfTheta T θ τ b x (y + δ) := by
  rw [abs_le] at hR
  have e : ∀ s : Subsample n b, τ b * (subsampleStat T x s - T n x) =
      τ b * (subsampleStat T x s - θ) - τ b * (T n x - θ) := fun s => by ring
  constructor
  · unfold subsamplingCdfTheta subsamplingCdf
    gcongr with s
    have := e s
    split_ifs with h1 h2 <;> first | (exfalso; apply h2; linarith) | norm_num
  · unfold subsamplingCdfTheta subsamplingCdf
    gcongr with s
    have := e s
    split_ifs with h1 h2 <;> first | (exfalso; apply h2; linarith) | norm_num

/-- Under Assumption A, `J_n(y, P) → J(y, P)` at every continuity point `y` of `J(·, P)`. -/
theorem tendsto_samplingCdf (hA : AssumptionA P T θ τ J) {y : ℝ}
    (hy : ContinuousAt (cdf (J : Measure ℝ)) y) :
    Tendsto (fun n => samplingCdf P T θ τ n y) atTop (𝓝 (cdf (J : Measure ℝ) y)) := by
  have h := tendsto_cdf_of_tendsto hA.tendsto (x := y) (by simpa [Measure.map_id] using hy)
  simpa [Measure.map_id, samplingCdf, samplingDist] using h

/-- For a distribution function and a point `x`, there are arbitrarily small `δ > 0` with `x − δ`
and `x + δ` continuity points. -/
theorem exists_continuousAt_cdf_sub_add (ν : Measure ℝ) (x : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ < δ₀ ∧ ContinuousAt (cdf ν) (x - δ) ∧ ContinuousAt (cdf ν) (x + δ) := by
  have hB := (monotone_cdf ν).countable_not_continuousAt
  have hC : ((fun y => x - y) '' {y | ¬ContinuousAt (cdf ν) y} ∪
      (fun y => y - x) '' {y | ¬ContinuousAt (cdf ν) y}).Countable :=
    (hB.image _).union (hB.image _)
  obtain ⟨δ, hδC, hδ⟩ := (Set.Countable.dense_compl ℝ hC).exists_between hδ₀
  refine ⟨δ, hδ.1, hδ.2, ?_, ?_⟩
  · by_contra h
    exact hδC (Or.inl ⟨x - δ, h, by ring⟩)
  · by_contra h
    exact hδC (Or.inr ⟨x + δ, h, by ring⟩)

/-- `b/n → 0` and `b → ∞` give `[n/b] → ∞`. -/
theorem tendsto_div_atTop (hb : Tendsto b atTop atTop)
    (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => ((n / b n : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop.2 fun M => ?_)
  have hM : (0 : ℝ) < 1 / (M + 1) := by positivity
  filter_upwards [(tendsto_order.1 hbn).2 _ hM, hb.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hn hb1 hn1
  have hb0 : 0 < b n := hb1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_div_iff₀ hn0 (by positivity)] at hn
  rw [Nat.le_div_iff_mul_le hb0]
  have : ((M * b n : ℕ) : ℝ) ≤ n := by
    push_cast
    nlinarith [(Nat.cast_nonneg (b n) : (0 : ℝ) ≤ b n)]
  exact_mod_cast this

/-- (2.4) for both tails: `Prob_P{|U_n(x) − J_b(x, P)| ≥ t} ≤ 2 exp{−2[n/b]t²}` for `t > 0`. -/
theorem measureReal_abs_subsamplingCdfTheta_sub_le (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n))
    (θ : ℝ) (τ : ℕ → ℝ) (b n : ℕ) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |subsamplingCdfTheta T θ τ b (sample X n ω) y - samplingCdf P T θ τ b y|} ≤
      2 * Real.exp (-2 * ((n / b : ℕ) : ℝ) * t ^ 2) := by
  calc μ.real {ω | t ≤ |subsamplingCdfTheta T θ τ b (sample X n ω) y - samplingCdf P T θ τ b y|}
      ≤ μ.real ({ω | t ≤ subsamplingCdfTheta T θ τ b (sample X n ω) y -
          samplingCdf P T θ τ b y} ∪
        {ω | subsamplingCdfTheta T θ τ b (sample X n ω) y - samplingCdf P T θ τ b y ≤ -t}) := by
        refine measureReal_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        rcases le_abs'.1 hω with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl h
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * ((n / b : ℕ) : ℝ) * t ^ 2) +
        Real.exp (-2 * ((n / b : ℕ) : ℝ) * (-t) ^ 2) :=
        add_le_add (equation2_4 hX hindep hlaw hT θ τ b n y ht)
          (equation2_4_neg hX hindep hlaw hT θ τ b n y (by linarith))
    _ = 2 * Real.exp (-2 * ((n / b : ℕ) : ℝ) * t ^ 2) := by rw [neg_sq]; ring

/-- "`U_n(x) − J_b(x, P) → 0` in probability", from (2.4) and its version for `t < 0`. -/
theorem tendstoInMeasure_subsamplingCdfTheta_sub (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) (y : ℝ) :
    TendstoInMeasure μ (fun n ω => subsamplingCdfTheta T θ τ (b n) (sample X n ω) y -
      samplingCdf P T θ τ (b n) y) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro t ht
  have hk := tendsto_div_atTop hb hbn
  have hexp : Tendsto (fun n => 2 * Real.exp (-2 * ((n / b n : ℕ) : ℝ) * t ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => -2 * ((n / b n : ℕ) : ℝ) * t ^ 2) atTop atBot := by
      have : Tendsto (fun n => ((n / b n : ℕ) : ℝ) * (2 * t ^ 2)) atTop atTop :=
        hk.atTop_mul_const (by positivity)
      refine (tendsto_neg_atTop_atBot.comp this).congr fun n => ?_
      simp only [Function.comp]
      ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun n => measureReal_nonneg) fun n => ?_
  simpa only [sub_zero, Real.norm_eq_abs] using
    measureReal_abs_subsamplingCdfTheta_sub_le hX hindep hlaw hT θ τ (b n) n y ht

/-- "Replacing `θ(P)` by `T_n` is permissible because `τ_b(T_n − θ(P))` is of order
`τ_b/τ_n → 0`": the event `E_n = {τ_b|θ(P) − T_n| ≤ ε}` has probability tending to `1`. -/
theorem tendstoInMeasure_normalized_error (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => τ (b n) * (T n (sample X n ω) - θ)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le measureReal_nonneg, fun η hη => ?_⟩
  -- continuity points `a₀ < c₀` of `J(·, P)` in its tails
  have hd := dense_setOf_continuousAt_cdf (J : Measure ℝ)
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.1 ((tendsto_cdf_atBot (J : Measure ℝ)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 ((tendsto_cdf_atTop (J : Measure ℝ)).eventually
    (lt_mem_nhds (by linarith : 1 - η / 4 < 1)))
  obtain ⟨a₀, ha₀c, ha₀⟩ := hd.exists_between (show M₁ - 1 < M₁ by linarith)
  obtain ⟨c₀, hc₀c, hc₀⟩ := hd.exists_between (show M₂ < M₂ + 1 by linarith)
  have hJa : cdf (J : Measure ℝ) a₀ < η / 4 := hM₁ a₀ ha₀.2.le
  have hJc : 1 - η / 4 < cdf (J : Measure ℝ) c₀ := hM₂ c₀ hc₀.1.le
  set K := max |a₀| |c₀| + 1 with hK
  have hK0 : 0 < K := by positivity
  have h1 := (tendsto_order.1 (tendsto_samplingCdf hA ha₀c)).2 _
    (show cdf (J : Measure ℝ) a₀ < η / 2 by linarith)
  have h2 := (tendsto_order.1 (tendsto_samplingCdf hA hc₀c)).1 _
    (show 1 - η / 2 < cdf (J : Measure ℝ) c₀ by linarith)
  have h3 := (tendsto_order.1 hτb.abs).2 _ (show |(0 : ℝ)| < ε / K by
    rw [abs_zero]; positivity)
  filter_upwards [h1, h2, h3, hτ] with n hn1 hn2 hn3 hn4
  set V : Ω → ℝ := fun ω => τ n * (T n (sample X n ω) - θ) with hV
  have hVm : Measurable V :=
    measurable_const.mul (((hT n).comp (measurable_sample hX n)).sub_const θ)
  calc μ.real {ω | ε ≤ ‖τ (b n) * (T n (sample X n ω) - θ) - 0‖}
      ≤ μ.real ({ω | V ω ≤ a₀} ∪ {ω | V ω ≤ c₀}ᶜ) := by
        refine measureReal_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_union,
          Set.mem_compl_iff] at hω ⊢
        by_contra hcon
        push Not at hcon
        have hVK : |V ω| ≤ K := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le a₀, le_max_left |a₀| |c₀|, hcon.1]
          · linarith [le_abs_self c₀, le_max_right |a₀| |c₀|, hcon.2]
        have hR : τ (b n) * (T n (sample X n ω) - θ) = τ (b n) / τ n * V ω := by
          simp only [hV]
          field_simp
        rw [hR, abs_mul] at hω
        have : |τ (b n) / τ n| * |V ω| < ε := by
          calc |τ (b n) / τ n| * |V ω| ≤ |τ (b n) / τ n| * K :=
                mul_le_mul_of_nonneg_left hVK (abs_nonneg _)
            _ < ε / K * K := mul_lt_mul_of_pos_right hn3 hK0
            _ = ε := div_mul_cancel₀ ε hK0.ne'
        linarith
    _ ≤ μ.real {ω | V ω ≤ a₀} + μ.real {ω | V ω ≤ c₀}ᶜ := measureReal_union_le _ _
    _ = samplingCdf P T θ τ n a₀ + (1 - samplingCdf P T θ τ n c₀) := by
        rw [probReal_compl_eq_one_sub (measurableSet_le hVm measurable_const)]
        simp only [hV, measureReal_le_eq_samplingCdf hX hindep hlaw hT]
    _ < η := by linarith

/-- The step from a countable dense set to uniform convergence in the proof of Theorem 2.1(ii):
monotone functions with values in `[0, 1]` that converge to `J(·, P)` at the rationals converge to
it at every point ("tends weakly"), and uniformly by Pólya's theorem when `J(·, P)` is continuous;
so does `J_n(·, P)`, under Assumption A. Hence the functions converge uniformly to `J_n(·, P)`. -/
theorem tendsto_iSup_abs_sub_samplingCdf {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m l atTop) (hA : AssumptionA P T θ τ J) (hJ : Continuous (cdf (J : Measure ℝ)))
    {F : ι → ℝ → ℝ} (hF : ∀ i, Monotone (F i)) (hF0 : ∀ i y, 0 ≤ F i y) (hF1 : ∀ i y, F i y ≤ 1)
    (h : ∀ r : ℚ, Tendsto (fun i => F i r) l (𝓝 (cdf (J : Measure ℝ) r))) :
    Tendsto (fun i => ⨆ y, |F i y - samplingCdf P T θ τ (m i) y|) l (𝓝 0) := by
  have hall : ∀ y, Tendsto (fun i => F i y) l (𝓝 (cdf (J : Measure ℝ) y)) := fun y =>
    Monotone.tendsto_of_tendsto_dense hF Rat.denseRange_cast (by rintro _ ⟨r, rfl⟩; exact h r)
      hJ.continuousAt
  have h1 := tendsto_iSup_abs_sub_of_tendsto hF hF0 hF1 hJ (monotone_cdf _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) hall
  have h2 : Tendsto (fun n => ⨆ y, |samplingCdf P T θ τ n y - cdf (J : Measure ℝ) y|) atTop
      (𝓝 0) :=
    tendsto_iSup_abs_sub_of_tendsto (fun n => monotone_cdf _) (fun n y => cdf_nonneg _ _)
      (fun n y => cdf_le_one _ _) hJ (monotone_cdf _) (tendsto_cdf_atBot _)
      (tendsto_cdf_atTop _) (fun y => tendsto_samplingCdf hA hJ.continuousAt)
  have h12 := h1.add (h2.comp hm)
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12
    (fun i => Real.iSup_nonneg fun y => abs_nonneg _) fun i => ?_
  have hb1 : BddAbove (Set.range fun y => |F i y - cdf (J : Measure ℝ) y|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [abs_le]
    constructor <;> linarith [hF0 i y, hF1 i y, cdf_nonneg (J : Measure ℝ) y,
      cdf_le_one (J : Measure ℝ) y]
  have hb2 : BddAbove (Set.range fun y =>
      |samplingCdf P T θ τ (m i) y - cdf (J : Measure ℝ) y|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [abs_le]
    have e1 : 0 ≤ samplingCdf P T θ τ (m i) y := cdf_nonneg _ _
    have e2 : samplingCdf P T θ τ (m i) y ≤ 1 := cdf_le_one _ _
    constructor <;> linarith [cdf_nonneg (J : Measure ℝ) y, cdf_le_one (J : Measure ℝ) y]
  refine ciSup_le fun y => (abs_sub_le (F i y) (cdf (J : Measure ℝ) y)
    (samplingCdf P T θ τ (m i) y)).trans (add_le_add (le_ciSup hb1 y) ?_)
  rw [abs_sub_comm]
  exact le_ciSup hb2 y

/-- Borel–Cantelli on (2.4): if `Σ_n exp{−d[n/b]} < ∞` for every `d > 0`, then
`U_n(x) − J_b(x, P) → 0` almost surely. -/
theorem ae_tendsto_subsamplingCdfTheta_sub (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n))
    (hsum : ∀ d > 0, Summable fun n => Real.exp (-d * (n / b n : ℕ))) (y : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => subsamplingCdfTheta T θ τ (b n) (sample X n ω) y -
      samplingCdf P T θ τ (b n) y) atTop (𝓝 0) := by
  have hm : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ {ω | 1 / ((m : ℝ) + 1) ≤
      |subsamplingCdfTheta T θ τ (b n) (sample X n ω) y - samplingCdf P T θ τ (b n) y|} := by
    intro m
    set t : ℝ := 1 / ((m : ℝ) + 1) with ht_def
    have ht : 0 < t := by positivity
    apply ae_eventually_notMem
    have hbound : ∀ n, μ {ω | t ≤ |subsamplingCdfTheta T θ τ (b n) (sample X n ω) y -
        samplingCdf P T θ τ (b n) y|} ≤
        ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2) * ((n / b n : ℕ) : ℝ))) := by
      intro n
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_abs_subsamplingCdfTheta_sub_le hX hindep hlaw
        hT θ τ (b n) n y ht).trans_eq ?_)
      ring_nf
    have hs : Summable fun n => 2 * Real.exp (-(2 * t ^ 2) * ((n / b n : ℕ) : ℝ)) :=
      (hsum (2 * t ^ 2) (by positivity)).mul_left 2
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  rw [← ae_all_iff] at hm
  filter_upwards [hm] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [not_le] at this
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **Theorem 2.1(i)** (`pr1994:thm:2.1(i)`, p. 2033): under Assumption A, `τ_b/τ_n → 0`, `b → ∞`
and `b/n → 0`, at a continuity point `x` of `J(·, P)`, "`L_n(x) → J(x, P)` in probability". -/
theorem theorem2_1_i (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hτ : ∀ᶠ n in atTop, τ n ≠ 0) (hτb : Tendsto (fun n => τ (b n) / τ n) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hbn : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    TendstoInMeasure μ (fun n ω => subsamplingCdf T τ (b n) (sample X n ω) x) atTop
      (fun _ => cdf (J : Measure ℝ) x) := by
  have hR := tendstoInMeasure_normalized_error hX hindep hlaw hT hA hτ hτb
  rw [tendstoInMeasure_iff_measureReal_norm] at hR ⊢
  intro ε hε
  -- `δ` with `x ± δ` continuity points of `J(·, P)` and `J(x ± δ, P)` within `ε/2` of `J(x, P)`
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδδ₀, hcm, hcp⟩ := exists_continuousAt_cdf_sub_add (J : Measure ℝ) x hδ₀
  have hJm : |cdf (J : Measure ℝ) (x - δ) - cdf (J : Measure ℝ) x| < ε / 2 := by
    have := hcont (show dist (x - δ) x < δ₀ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  have hJp : |cdf (J : Measure ℝ) (x + δ) - cdf (J : Measure ℝ) x| < ε / 2 := by
    have := hcont (show dist (x + δ) x < δ₀ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  -- `U_n(x ± δ) − J_b(x ± δ, P) → 0` in probability, and `J_b(x ± δ, P) → J(x ± δ, P)`
  have hUm := tendstoInMeasure_subsamplingCdfTheta_sub (θ := θ) (τ := τ) hX hindep hlaw hT hb hbn
    (x - δ)
  have hUp := tendstoInMeasure_subsamplingCdfTheta_sub (θ := θ) (τ := τ) hX hindep hlaw hT hb hbn
    (x + δ)
  rw [tendstoInMeasure_iff_measureReal_norm] at hUm hUp
  have hbm := Metric.tendsto_nhds.1 ((tendsto_samplingCdf hA hcm).comp hb) (ε / 4) (by positivity)
  have hbp := Metric.tendsto_nhds.1 ((tendsto_samplingCdf hA hcp).comp hb) (ε / 4) (by positivity)
  have hsum := ((hR δ hδ).add (hUm (ε / 4) (by positivity))).add (hUp (ε / 4) (by positivity))
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hbm, hbp] with n h1 h2
  rw [Function.comp_apply, Real.dist_eq] at h1 h2
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs, sub_zero] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcon
  -- on `E_n`, `U_n(x − δ) ≤ L_n(x) ≤ U_n(x + δ)`
  obtain ⟨hs1, hs2⟩ := subsamplingCdfTheta_le_subsamplingCdf_le θ τ (b n) (sample X n ω) hc1.le x
  rw [abs_lt] at hJm hJp h1 h2 hc2 hc3
  rw [le_abs'] at hω
  rcases hω with hω | hω <;> linarith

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
  have hi : ∀ y, TendstoInMeasure μ (fun n ω => subsamplingCdf T τ (b n) (sample X n ω) y) atTop
      (fun _ => cdf (J : Measure ℝ) y) := fun y =>
    theorem2_1_i hX hindep hlaw hT hA hτ hτb hb hbn hJ.continuousAt
  -- the supremum is measurable: it is the supremum over the rationals
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω =>
      ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y - samplingCdf P T θ τ n y|) μ := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    have heq : (fun ω =>
        ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y - samplingCdf P T θ τ n y|) =
        fun ω => ⨆ r : ℚ,
          |subsamplingCdf T τ (b n) (sample X n ω) r - samplingCdf P T θ τ n r| := by
      funext ω
      refine iSup_eq_iSup_rat_of_continuousWithinAt_Ici ⟨1, ?_⟩ fun y => ?_
      · rintro _ ⟨y, rfl⟩
        rw [abs_le]
        have e1 : 0 ≤ samplingCdf P T θ τ n y := cdf_nonneg _ _
        have e2 : samplingCdf P T θ τ n y ≤ 1 := cdf_le_one _ _
        constructor <;> linarith [subsamplingCdf_nonneg (T := T) τ (b n) (sample X n ω) y,
          subsamplingCdf_le_one (T := T) τ (b n) (sample X n ω) y]
      · exact continuous_abs.continuousAt.comp_continuousWithinAt
          ((continuousWithinAt_subsamplingCdf τ (b n) _ y).sub ((cdf _).right_continuous y))
    rw [heq]
    exact Measurable.iSup fun r =>
      continuous_abs.measurable.comp ((measurable_subsamplingCdf hX hT τ (b n) n r).sub_const _)
  -- every subsequence has a further subsequence that converges almost surely
  rw [exists_seq_tendstoInMeasure_atTop_iff hmeas]
  intro φ hφ
  obtain ⟨ψ, hψ, hae⟩ := exists_strictMono_forall_tendsto_ae (μ := μ)
    (f := fun k n ω => subsamplingCdf T τ (b (φ n)) (sample X (φ n) ω) (Denumerable.ofNat ℚ k))
    (g := fun k _ => cdf (J : Measure ℝ) (Denumerable.ofNat ℚ k))
    (fun k => (hi _).comp hφ.tendsto_atTop)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hae] with ω hω
  refine tendsto_iSup_abs_sub_samplingCdf (m := fun j => φ (ψ j)) (hφ.comp hψ).tendsto_atTop hA hJ
    (fun j => monotone_subsamplingCdf τ _ _) (fun j y => subsamplingCdf_nonneg τ _ _ y)
    (fun j y => subsamplingCdf_le_one τ _ _ y) fun r => ?_
  obtain ⟨k, hk⟩ := (Denumerable.eqv ℚ).symm.surjective r
  have := hω k
  rw [show Denumerable.ofNat ℚ k = r from hk] at this
  exact this

/-- **Theorem 2.1(iv)**, for (i) (`pr1994:thm:2.1(iv)`, p. 2034): "Assume, for every `d > 0`,
`Σ_n exp{−d[n/b]} < ∞` and `τ_b(T_n − θ(P)) → 0` almost surely. Then the convergences in (i) and
(ii) hold with probability 1": at a continuity point `x` of `J(·, P)`, `L_n(x) → J(x, P)` almost
surely. The proof uses, of the hypotheses of Theorem 2.1, Assumption A and `b → ∞` only; the others
are dropped. -/
theorem theorem2_1_iv_i (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hb : Tendsto b atTop atTop) (hsum : ∀ d > 0, Summable fun n => Real.exp (-d * (n / b n : ℕ)))
    (has : ∀ᵐ ω ∂μ, Tendsto (fun n => τ (b n) * (T n (sample X n ω) - θ)) atTop (𝓝 0)) {x : ℝ}
    (hx : ContinuousAt (cdf (J : Measure ℝ)) x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => subsamplingCdf T τ (b n) (sample X n ω) x) atTop
      (𝓝 (cdf (J : Measure ℝ) x)) := by
  choose δ hδpos hδlt hcm hcp using fun m : ℕ =>
    exists_continuousAt_cdf_sub_add (J : Measure ℝ) x (δ₀ := 1 / ((m : ℝ) + 1)) (by positivity)
  have hU : ∀ y, ContinuousAt (cdf (J : Measure ℝ)) y → ∀ᵐ ω ∂μ,
      Tendsto (fun n => subsamplingCdfTheta T θ τ (b n) (sample X n ω) y) atTop
        (𝓝 (cdf (J : Measure ℝ) y)) := by
    intro y hy
    filter_upwards [ae_tendsto_subsamplingCdfTheta_sub (θ := θ) (τ := τ) hX hindep hlaw hT hsum y]
      with ω hω
    simpa using hω.add ((tendsto_samplingCdf hA hy).comp hb)
  have hUm : ∀ᵐ ω ∂μ, ∀ m, Tendsto (fun n => subsamplingCdfTheta T θ τ (b n) (sample X n ω)
      (x - δ m)) atTop (𝓝 (cdf (J : Measure ℝ) (x - δ m))) := ae_all_iff.2 fun m => hU _ (hcm m)
  have hUp : ∀ᵐ ω ∂μ, ∀ m, Tendsto (fun n => subsamplingCdfTheta T θ τ (b n) (sample X n ω)
      (x + δ m)) atTop (𝓝 (cdf (J : Measure ℝ) (x + δ m))) := ae_all_iff.2 fun m => hU _ (hcp m)
  filter_upwards [has, hUm, hUp] with ω hR hm hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ₀
  have hJm : |cdf (J : Measure ℝ) (x - δ k) - cdf (J : Measure ℝ) x| < ε / 2 := by
    have := hcont (show dist (x - δ k) x < δ₀ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hδpos k, hδlt k])
    rwa [Real.dist_eq] at this
  have hJp : |cdf (J : Measure ℝ) (x + δ k) - cdf (J : Measure ℝ) x| < ε / 2 := by
    have := hcont (show dist (x + δ k) x < δ₀ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hδpos k, hδlt k])
    rwa [Real.dist_eq] at this
  have e1 : ∀ᶠ n in atTop, |τ (b n) * (T n (sample X n ω) - θ)| ≤ δ k := by
    filter_upwards [hR.eventually (Metric.closedBall_mem_nhds 0 (hδpos k))] with n hn
    simpa [Metric.mem_closedBall, Real.dist_eq] using hn
  have e2 := Metric.tendsto_nhds.1 (hm k) (ε / 2) (by positivity)
  have e3 := Metric.tendsto_nhds.1 (hp k) (ε / 2) (by positivity)
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  obtain ⟨hs1, hs2⟩ := subsamplingCdfTheta_le_subsamplingCdf_le θ τ (b n) (sample X n ω) h1 x
  rw [Real.dist_eq] at h2 h3 ⊢
  rw [abs_lt] at hJm hJp h2 h3 ⊢
  constructor <;> linarith

/-- **Theorem 2.1(iv)**, for (ii) (`pr1994:thm:2.1(iv)`, p. 2034): under the hypotheses of (iv), if
`J(·, P)` is continuous, then `sup_x |L_n(x) − J_n(x, P)| → 0` almost surely. As in
`theorem2_1_iv_i`, the hypotheses `τ_b/τ_n → 0` and `b/n → 0` of Theorem 2.1 are not needed. -/
theorem theorem2_1_iv_ii (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) (hT : ∀ n, Measurable (T n)) (hA : AssumptionA P T θ τ J)
    (hb : Tendsto b atTop atTop) (hsum : ∀ d > 0, Summable fun n => Real.exp (-d * (n / b n : ℕ)))
    (has : ∀ᵐ ω ∂μ, Tendsto (fun n => τ (b n) * (T n (sample X n ω) - θ)) atTop (𝓝 0))
    (hJ : Continuous (cdf (J : Measure ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => ⨆ y, |subsamplingCdf T τ (b n) (sample X n ω) y - samplingCdf P T θ τ n y|)
      atTop (𝓝 0) := by
  have hQ : ∀ᵐ ω ∂μ, ∀ r : ℚ, Tendsto (fun n => subsamplingCdf T τ (b n) (sample X n ω) r)
      atTop (𝓝 (cdf (J : Measure ℝ) r)) := ae_all_iff.2 fun r =>
    theorem2_1_iv_i hX hindep hlaw hT hA hb hsum has hJ.continuousAt
  filter_upwards [hQ] with ω hω
  exact tendsto_iSup_abs_sub_samplingCdf (m := id) tendsto_id hA hJ
    (fun n => monotone_subsamplingCdf τ _ _) (fun n y => subsamplingCdf_nonneg τ _ _ y)
    (fun n y => subsamplingCdf_le_one τ _ _ y) hω

end External.PolitisRomano1994
