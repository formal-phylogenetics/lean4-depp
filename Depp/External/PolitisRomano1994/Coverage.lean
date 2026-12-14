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
U-statistic of mean `1/2 + ε_b`; by Hoeffding's inequality it exceeds `1/2` with probability at
least `1 − exp(−2⌊n/b⌋ε_b²) → 1`. On that event every `x < τ_n T_n` has `L_n(x) < 1/2`, so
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

namespace Coverage

open unitInterval

/-! ### The counterexample -/

/-- `ε_m = 1/(4(m + 1))`. -/
def eps (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 1))

/-- `q_m = 1/2 − ε_m`. -/
def q (m : ℕ) : ℝ := 1 / 2 - eps m

/-- `g_m(x) = (max_i x_i)^m`, uniform on `[0, 1]` under `P^m` for `m ≥ 1`. -/
def g (m : ℕ) (x : Fin m → I) : ℝ := (⨆ i, (x i : ℝ)) ^ m

/-- `W_m(u) = u − q_m − 1` for `u ≤ q_m`, and `0` otherwise. -/
def W (m : ℕ) (u : ℝ) : ℝ := if u ≤ q m then u - q m - 1 else 0

/-- The limit of `W_m`: `u − 3/2` for `u < 1/2`, and `0` otherwise. -/
def Wlim (u : ℝ) : ℝ := if u < 1 / 2 then u - 3 / 2 else 0

/-- The statistic: `T_m(x) = W_m(g_m(x)) / m`. -/
def T (m : ℕ) (x : Fin m → I) : ℝ := W m (g m x) / m

/-- The normalizing constants `τ_m = m`. -/
def τ (m : ℕ) : ℝ := m

/-- The subsample sizes `b = ⌊n^{1/4}⌋`. -/
def b (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

/-- The limit law `J`: the law of `Wlim(U)` for `U` uniform on `[0, 1]`. -/
def J : ProbabilityMeasure ℝ := ⟨(volume : Measure I).map fun u : I => Wlim u, inferInstance⟩

/-- The uniform law on `[0, 1]`, as a law on `ℝ`. -/
def uniform : Measure ℝ := (volume : Measure I).map Subtype.val

instance : IsProbabilityMeasure uniform := by unfold uniform; infer_instance

/-- The kernel `y ↦ 1{g_b(y) > q_b}`. -/
def kern (m : ℕ) (y : Fin m → I) : ℝ := if q m < g m y then 1 else 0

theorem eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

theorem eps_le (m : ℕ) : eps m ≤ 1 / 4 := by
  unfold eps
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem q_mem (m : ℕ) : q m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold q
  constructor <;> linarith [eps_pos m, eps_le m]

theorem q_lt (m : ℕ) : q m < 1 / 2 := by unfold q; linarith [eps_pos m]

theorem tendsto_q : Tendsto q atTop (𝓝 (1 / 2)) := by
  have h : Tendsto eps atTop (𝓝 0) := by
    unfold eps
    have : Tendsto (fun m : ℕ => 4 * ((m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact this.inv_tendsto_atTop.congr fun m => by rw [Pi.inv_apply, one_div]
  have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h
  rw [sub_zero] at this
  exact this.congr fun m => rfl

theorem measurable_g (m : ℕ) : Measurable (g m) :=
  (Measurable.iSup fun i => measurable_subtypeVal.comp (measurable_pi_apply i)).pow_const m

theorem measurable_W (m : ℕ) : Measurable (W m) :=
  Measurable.ite measurableSet_Iic (measurable_id.sub_const _ |>.sub_const _) measurable_const

theorem measurable_Wlim : Measurable Wlim :=
  Measurable.ite measurableSet_Iio (measurable_id.sub_const _) measurable_const

theorem measurable_T (m : ℕ) : Measurable (T m) :=
  ((measurable_W m).comp (measurable_g m)).div_const _

theorem measurable_kern (m : ℕ) : Measurable (kern m) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_g m)) measurable_const
    measurable_const

theorem kern_mem (m : ℕ) (y : Fin m → I) : kern m y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold kern
  split_ifs <;> simp

theorem W_nonpos (m : ℕ) (u : ℝ) : W m u ≤ 0 := by
  unfold W
  split_ifs with h
  · linarith [(q_mem m).1, (q_mem m).2]
  · rfl

theorem W_ge (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : -2 ≤ W m u := by
  unfold W
  split_ifs with h
  · linarith [(q_mem m).2]
  · norm_num

theorem g_nonneg (m : ℕ) (x : Fin m → I) : 0 ≤ g m x :=
  pow_nonneg (Real.iSup_nonneg fun i => (x i).2.1) _

theorem g_le_one (m : ℕ) (x : Fin m → I) : g m x ≤ 1 := by
  unfold g
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact pow_le_one₀ (Real.iSup_nonneg fun i => (x i).2.1) (ciSup_le fun i => (x i).2.2)

/-- `g_m` is symmetric. -/
theorem g_comp_perm (m : ℕ) (e : Equiv.Perm (Fin m)) (x : Fin m → I) : g m (x ∘ e) = g m x := by
  unfold g
  congr 1
  exact Equiv.iSup_comp (g := fun i => (x i : ℝ)) e

theorem volume_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (volume : Measure I) {u : I | (u : ℝ) ≤ t} = ENNReal.ofReal t := by
  have : {u : I | (u : ℝ) ≤ t} = Set.Iic ⟨t, ht0, ht1⟩ := by
    ext u
    simp [Set.mem_Iic, ← Subtype.coe_le_coe]
  rw [this, volume_Iic]

/-- For `m ≥ 1`, `g_m` is uniform on `[0, 1]` under `P^m`. -/
theorem map_g (m : ℕ) (hm : 1 ≤ m) :
    (Measure.pi fun _ : Fin m => (volume : Measure I)).map (g m) = uniform := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (measurable_g m) measurableSet_Iic, uniform,
    Measure.map_apply measurable_subtypeVal measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have h1 : g m ⁻¹' Set.Iic t = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le (g_nonneg m x)
    have h2 : (Subtype.val : I → ℝ) ⁻¹' Set.Iic t = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le u.2.1
    rw [h1, h2, measure_empty, measure_empty]
  rcases le_or_gt 1 t with ht1 | ht1
  · have h1 : g m ⁻¹' Set.Iic t = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (g_le_one m x).trans ht1
    have h2 : (Subtype.val : I → ℝ) ⁻¹' Set.Iic t = Set.univ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact u.2.2.trans ht1
    rw [h1, h2, measure_univ, measure_univ]
  -- `0 ≤ t < 1`: `g_m(x) ≤ t` iff every `x_i ≤ s`, `s = t^{1/m}`
  set s : ℝ := t ^ ((m : ℝ)⁻¹) with hs_def
  have hs0 : 0 ≤ s := Real.rpow_nonneg ht _
  have hsm : s ^ m = t := Real.rpow_inv_natCast_pow ht (by omega)
  have hs1 : s ≤ 1 := Real.rpow_le_one ht ht1.le (by positivity)
  have h1 : g m ⁻¹' Set.Iic t = Set.univ.pi fun _ => {u : I | (u : ℝ) ≤ s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_ofPred_eq, g]
    rw [← hsm, pow_le_pow_iff_left₀ (Real.iSup_nonneg fun i => (x i).2.1) hs0 (by omega),
      ciSup_le_iff (Set.finite_range _).bddAbove]
  have h2 : (Subtype.val : I → ℝ) ⁻¹' Set.Iic t = {u : I | (u : ℝ) ≤ t} := rfl
  rw [h1, h2, Measure.pi_pi, volume_le t ht ht1.le]
  simp only [volume_le s hs0 hs1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hs0, hsm]

/-! ### The limit law -/

theorem tendsto_W (u : ℝ) : Tendsto (fun m => W m u) atTop (𝓝 (Wlim u)) := by
  rcases lt_or_ge u (1 / 2) with hu | hu
  · have hev : ∀ᶠ m in atTop, u ≤ q m :=
      ((tendsto_order.1 tendsto_q).1 u hu).mono fun m h => h.le
    have hlim : Tendsto (fun m => u - q m - 1) atTop (𝓝 (u - 1 / 2 - 1)) :=
      ((tendsto_const_nhds).sub tendsto_q).sub tendsto_const_nhds
    rw [show Wlim u = u - 1 / 2 - 1 by simp only [Wlim, hu, ↓reduceIte]; ring]
    refine hlim.congr' ?_
    filter_upwards [hev] with m hm
    simp only [W, hm, ↓reduceIte]
  · have h : ∀ m, W m u = 0 := fun m => by
      simp only [W, not_le.2 ((q_lt m).trans_le hu), ↓reduceIte]
    rw [show Wlim u = 0 by simp only [Wlim, not_lt.2 hu, ↓reduceIte]]
    simp only [h]
    exact tendsto_const_nhds

/-- `J_m(P)` converges weakly to `J`. -/
theorem assumptionA : AssumptionA (volume : Measure I) T 0 τ J := by
  have hlim := tendstoInDistribution_of_ae_tendsto (μ' := (volume : Measure I))
    (X := fun m (u : I) => W m u) (Z := fun u : I => Wlim u)
    (fun m => ((measurable_W m).comp measurable_subtypeVal).aemeasurable)
    ((measurable_Wlim.comp measurable_subtypeVal).aemeasurable)
    (ae_of_all _ fun u => tendsto_W u)
  refine ⟨fun m => (measurable_const.mul ((measurable_T m).sub_const 0)).aemeasurable,
    measurable_id.aemeasurable, ?_⟩
  have e1 : (⟨(J : Measure ℝ).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(volume : Measure I).map fun u : I => Wlim u, inferInstance⟩ :=
    Subtype.ext Measure.map_id
  rw [e1]
  refine hlim.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  apply Subtype.ext
  change (volume : Measure I).map (fun u : I => W m u) =
    (Measure.pi fun _ : Fin m => (volume : Measure I)).map fun x => τ m * (T m x - 0)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hf : (fun x : Fin m → I => τ m * (T m x - 0)) = W m ∘ g m := by
    funext x
    simp only [τ, T, sub_zero, Function.comp_apply]
    field_simp
  rw [hf, ← Measure.map_map (measurable_W m) (measurable_g m), map_g m hm, uniform,
    Measure.map_map (measurable_W m) measurable_subtypeVal]
  rfl

theorem cdf_J {y : ℝ} (hy1 : -3 / 2 < y) (hy2 : y < 0) :
    cdf (J : Measure ℝ) y = min (y + 3 / 2) (1 / 2) := by
  rw [ProbabilityTheory.cdf_eq_real]
  have hJ : (J : Measure ℝ) = (volume : Measure I).map fun u : I => Wlim u := rfl
  have hWm : Measurable fun u : I => Wlim u := measurable_Wlim.comp measurable_subtypeVal
  rw [hJ, map_measureReal_apply hWm measurableSet_Iic]
  rcases lt_or_ge y (-1) with h | h
  · have hset : (fun u : I => Wlim u) ⁻¹' Set.Iic y = {u : I | (u : ℝ) ≤ y + 3 / 2} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Wlim]
      by_cases hu : (u : ℝ) < 1 / 2
      · simp only [hu, ↓reduceIte]
        constructor <;> intro <;> linarith
      · simp only [hu, ↓reduceIte]
        constructor <;> intro h' <;> exfalso <;> linarith
    rw [hset, measureReal_def, volume_le _ (by linarith) (by linarith),
      ENNReal.toReal_ofReal (by linarith), min_eq_left (by linarith)]
  · have hset : (fun u : I => Wlim u) ⁻¹' Set.Iic y =
        Set.Iio ⟨1 / 2, by norm_num, by norm_num⟩ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Iio, ← Subtype.coe_lt_coe, Wlim]
      by_cases hu : (u : ℝ) < 1 / 2
      · simp only [hu, ↓reduceIte, iff_true]
        linarith
      · simp only [hu, ↓reduceIte, iff_false, not_le]
        exact hy2
    rw [hset, measureReal_def, volume_Iio, ENNReal.toReal_ofReal (by norm_num),
      min_eq_right (by linarith)]

theorem limitQuantile_J : limitQuantile J (1 / 2) = -1 := by
  apply IsLeast.csInf_eq
  constructor
  · simp only [Set.mem_ofPred_eq]
    rw [cdf_J (by norm_num) (by norm_num)]
    norm_num
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra h
    push Not at h
    have hle := monotone_cdf (J : Measure ℝ) (le_max_left y (-5 / 4))
    rw [cdf_J (by linarith [le_max_right y (-5 / 4)]) (max_lt (by linarith) (by norm_num))] at hle
    have : min (max y (-5 / 4) + 3 / 2) (1 / 2) < 1 / 2 :=
      (min_le_left _ _).trans_lt (by linarith [max_lt h (by norm_num : (-5 / 4 : ℝ) < -1)])
    linarith

theorem continuousAt_cdf_J : ContinuousAt (cdf (J : Measure ℝ)) (limitQuantile J (1 / 2)) := by
  rw [limitQuantile_J]
  have hc : ContinuousAt (fun y : ℝ => min (y + 3 / 2) (1 / 2)) (-1) :=
    ((continuous_id.add continuous_const).min continuous_const).continuousAt
  refine hc.congr ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0)]
    with y hy
  exact (cdf_J hy.1 hy.2).symm

/-! ### The subsample sizes -/

theorem b_mul_le (n : ℕ) : b n * b n ≤ Nat.sqrt n := Nat.sqrt_le _

theorem b_pow_le (n : ℕ) : b n * b n * (b n * b n) ≤ n :=
  (Nat.mul_le_mul (b_mul_le n) (b_mul_le n)).trans (Nat.sqrt_le n)

theorem tendsto_b : Tendsto b atTop atTop := by
  refine Filter.tendsto_atTop.2 fun M => eventually_atTop.2 ⟨M * M * (M * M), fun n hn => ?_⟩
  exact Nat.le_sqrt.2 (Nat.le_sqrt.2 hn)

theorem tendsto_b_div : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ((b n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [tendsto_b.eventually_ge_atTop 1] with n hn
  have hb : (1 : ℝ) ≤ b n := by exact_mod_cast hn
  have hbn : ((b n * b n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (b_mul_le n).trans (Nat.sqrt_le_self n)
  push_cast at hbn
  rw [div_le_iff₀ (by nlinarith), inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem div_b_ge (n : ℕ) (hb : 0 < b n) : b n * b n * b n ≤ n / b n := by
  rw [Nat.le_div_iff_mul_le hb]
  calc b n * b n * b n * b n = b n * b n * (b n * b n) := by ring
    _ ≤ n := b_pow_le n



/-! ### The proportion of subsets with `g_b > q_b` -/

/-- The kernel `1{g_b > q_b}` has the mean `1 − q_b = 1/2 + ε_b`. -/
theorem integral_kern (m : ℕ) (hm : 1 ≤ m) :
    ∫ y, kern m y ∂(Measure.pi fun _ : Fin m => (volume : Measure I)) = 1 / 2 + eps m := by
  have hset : MeasurableSet {y : Fin m → I | q m < g m y} :=
    measurableSet_lt measurable_const (measurable_g m)
  have hk : kern m = Set.indicator {y | q m < g m y} 1 := by
    funext y
    simp [kern, Set.indicator_apply]
  rw [hk, integral_indicator_one hset,
    show {y : Fin m → I | q m < g m y} = g m ⁻¹' Set.Ioi (q m) from rfl,
    ← map_measureReal_apply (measurable_g m) measurableSet_Ioi, map_g m hm, uniform,
    map_measureReal_apply measurable_subtypeVal measurableSet_Ioi]
  have hI : (Subtype.val : I → ℝ) ⁻¹' Set.Ioi (q m) = Set.Ioi ⟨q m, q_mem m⟩ := by
    ext u
    simp [← Subtype.coe_lt_coe]
  rw [hI, measureReal_def, volume_Ioi, ENNReal.toReal_ofReal (by linarith [(q_mem m).2])]
  simp only [q]
  ring

/-- The probability space of the counterexample: independent uniform observations. -/
abbrev Pr : Measure (ℕ → I) := Measure.infinitePi fun _ => (volume : Measure I)

/-- The observations. -/
def Xs (i : ℕ) (ω : ℕ → I) : I := ω i

theorem measurable_Xs (i : ℕ) : Measurable (Xs i) := measurable_pi_apply i

theorem iIndepFun_Xs : iIndepFun Xs Pr :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

theorem map_Xs (i : ℕ) : Pr.map (Xs i) = volume := Measure.infinitePi_map_eval _ i

/-- Hoeffding's inequality for `−U_n`: the proportion of subsets with `g_b > q_b`, of mean
`1/2 + ε_b`, is at most `1/2` with probability at most `exp(−2[n/b]ε_b²)`. -/
theorem measureReal_uStat_kern_le (bb n : ℕ) (hb : 1 ≤ bb) :
    Pr.real {ω | uStat (kern bb) (sample Xs n ω) ≤ 1 / 2} ≤
      Real.exp (-2 * ((n / bb : ℕ) : ℝ) * eps bb ^ 2) := by
  have hm : Measurable fun y => -kern bb y := (measurable_kern bb).neg
  have hbd : ∀ y, -kern bb y ∈ Set.Icc (-1 : ℝ) 0 := fun y => by
    have := kern_mem bb y
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have h := measureReal_uStat_sub_ge_le measurable_Xs iIndepFun_Xs map_Xs bb n hm hbd
    (eps_pos bb).le
  rw [integral_neg, integral_kern bb hb,
    show -2 * ((n / bb : ℕ) : ℝ) * eps bb ^ 2 / (0 - -1) ^ 2 =
      -2 * ((n / bb : ℕ) : ℝ) * eps bb ^ 2 by ring] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  ext ω
  have e : uStat (fun y => -kern bb y) (fun i : Fin n => Xs i ω) =
      -uStat (kern bb) (sample Xs n ω) := uStat_neg _ _
  simp only [Set.mem_ofPred_eq, e]
  constructor <;> intro h' <;> linarith

/-- On the event that more than half of the subsets have `g_b > q_b`, every `x < τ_n T_n` has
`L_n(x) < 1/2`, so that `τ_n T_n ≤ c_n(1/2)`. -/
theorem le_subsamplingQuantile {n bb : ℕ} (hbb : 1 ≤ bb) (hbn : bb ≤ n) (x : Fin n → I)
    (hfrac : 1 / 2 < uStat (kern bb) x) :
    τ n * (T n x - 0) ≤ subsamplingQuantile T τ bb x (1 / 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hb0 : (bb : ℝ) ≠ 0 := by exact_mod_cast (show bb ≠ 0 by omega)
  have hnpos : (0 : ℝ) < n := by positivity
  set Z := W n (g n x) with hZ
  have hZeq : τ n * (T n x - 0) = Z := by
    simp only [τ, T, sub_zero, hZ]
    field_simp
  have hZ0 : Z ≤ 0 := W_nonpos n _
  have hZ2 : -2 ≤ Z := W_ge n (g_nonneg n x)
  have hr0 : (0 : ℝ) ≤ bb / n := by positivity
  have hr1 : (bb : ℝ) / n ≤ 1 := (div_le_one hnpos).2 (by exact_mod_cast hbn)
  have hC : ((n.choose bb : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn).ne'
  have hv : ∀ s : Subsample n bb, τ bb * (subsampleStat T x s - T n x) =
      W bb (g bb (x ∘ s.1.orderEmbOfFin s.2)) - (bb / n) * Z := by
    intro s
    simp only [τ, subsampleStat, T, hZ]
    field_simp
  rw [hZeq]
  apply le_csInf
  · -- `L_n(2) = 1`
    refine ⟨2, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hall : ∀ s : Subsample n bb, τ bb * (subsampleStat T x s - T n x) ≤ 2 := by
      intro s
      rw [hv s]
      have h1 := W_nonpos bb (g bb (x ∘ s.1.orderEmbOfFin s.2))
      have h2 := mul_le_mul_of_nonneg_left hZ2 hr0
      nlinarith
    have hL : subsamplingCdf T τ bb x 2 = 1 := by
      unfold subsamplingCdf
      rw [Finset.sum_congr rfl fun s _ => ite_eq_left_of_eq_true _ _ (eq_true (hall s)),
        Finset.sum_const, Finset.card_univ,
        Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hC]
    rw [hL]
    norm_num
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hlt
    push Not at hlt
    have hL : subsamplingCdf T τ bb x y ≤ 1 - uStat (kern bb) x := by
      have e : 1 - uStat (kern bb) x = ((n.choose bb : ℕ) : ℝ)⁻¹ *
          ∑ s : Subsample n bb, (1 - kern bb (x ∘ s.1.orderEmbOfFin s.2)) := by
        rw [uStat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub,
          inv_mul_cancel₀ hC]
      rw [e]
      unfold subsamplingCdf
      gcongr with s
      by_cases hk : q bb < g bb (x ∘ s.1.orderEmbOfFin s.2)
      · have hW0 : W bb (g bb (x ∘ s.1.orderEmbOfFin s.2)) = 0 := by
          simp only [W, not_le.2 hk, ↓reduceIte]
        have hnot : ¬ τ bb * (subsampleStat T x s - T n x) ≤ y := by
          rw [hv s, hW0]
          have := mul_nonpos_of_nonneg_of_nonpos hr0 hZ0
          intro h'
          linarith
        simp only [hnot, ↓reduceIte, kern, hk, sub_self, le_refl]
      · simp only [kern, hk, ↓reduceIte, sub_zero]
        split_ifs <;> norm_num
    linarith

/-- The probability in (2.3) tends to `1`. -/
theorem tendsto_coverage : Tendsto (fun n => Pr.real {ω | τ n * (T n (sample Xs n ω) - 0) ≤
    subsamplingQuantile T τ (b n) (sample Xs n ω) (1 / 2)}) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n => 1 - Real.exp (-((b n : ℕ) : ℝ) / 32)) atTop (𝓝 1) := by
    have h : Tendsto (fun n => -((b n : ℕ) : ℝ) / 32) atTop atBot := by
      have := (tendsto_natCast_atTop_atTop.comp tendsto_b).atTop_div_const
        (by norm_num : (0 : ℝ) < 32)
      exact (tendsto_neg_atTop_atBot.comp this).congr fun n => by
        simp only [Function.comp_apply]
        ring
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp h)
    rw [sub_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_le_one)
  filter_upwards [tendsto_b.eventually_ge_atTop 1] with n hb
  have hbn : b n ≤ n := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have hB : (1 : ℝ) ≤ b n := by exact_mod_cast hb
  have hK : ((b n : ℕ) : ℝ) * b n * b n ≤ ((n / b n : ℕ) : ℝ) := by
    exact_mod_cast div_b_ge n (by omega)
  have hexp_le : Real.exp (-2 * ((n / b n : ℕ) : ℝ) * eps (b n) ^ 2) ≤
      Real.exp (-((b n : ℕ) : ℝ) / 32) := by
    apply Real.exp_le_exp.2
    have e : -2 * ((n / b n : ℕ) : ℝ) * eps (b n) ^ 2 =
        -(((n / b n : ℕ) : ℝ) / (8 * (((b n : ℕ) : ℝ) + 1) ^ 2)) := by
      simp only [eps]
      field_simp
      ring
    rw [e, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h4 : (((b n : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((b n : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ (b n : ℕ))]
  have hmeas : MeasurableSet {ω | uStat (kern (b n)) (sample Xs n ω) ≤ 1 / 2} :=
    measurableSet_le ((measurable_uStat (measurable_kern _)).comp
      (measurable_pi_iff.2 fun i => measurable_Xs _)) measurable_const
  calc 1 - Real.exp (-((b n : ℕ) : ℝ) / 32)
      ≤ 1 - Pr.real {ω | uStat (kern (b n)) (sample Xs n ω) ≤ 1 / 2} := by
        linarith [measureReal_uStat_kern_le (b n) n hb]
    _ = Pr.real {ω | uStat (kern (b n)) (sample Xs n ω) ≤ 1 / 2}ᶜ :=
        (probReal_compl_eq_one_sub hmeas).symm
    _ ≤ _ := measureReal_mono fun ω hω =>
        le_subsamplingQuantile hb hbn _ (not_le.1 hω)

end Coverage

/-- **Theorem 2.1(iii) is false** (`pr1994:thm:2.1(iii)-counterexample`): for uniform observations
on `[0, 1]` and the symmetric statistic of the module's documentation, all the hypotheses hold with
`α = 1/2`, and `Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1/2)} → 1`. -/
theorem not_theorem2_1_iii : ¬ Theorem2_1_iii := by
  intro h
  have h1 := h unitInterval (ℕ → unitInterval) Coverage.Pr Coverage.Xs volume Coverage.T 0
    Coverage.τ Coverage.b Coverage.J (1 / 2) Coverage.measurable_Xs Coverage.iIndepFun_Xs
    Coverage.map_Xs
    Coverage.measurable_T (fun n e x => by simp only [Coverage.T, Coverage.g_comp_perm])
    Coverage.assumptionA (eventually_gt_atTop 0 |>.mono fun n hn => by
      simp only [Coverage.τ]; exact_mod_cast hn)
    (Coverage.tendsto_b_div.congr fun n => rfl) Coverage.tendsto_b Coverage.tendsto_b_div
    (by norm_num) (by norm_num) Coverage.continuousAt_cdf_J
  have := tendsto_nhds_unique h1 Coverage.tendsto_coverage
  norm_num at this

end External.PolitisRomano1994
