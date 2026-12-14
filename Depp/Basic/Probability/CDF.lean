module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Convergence of distribution functions

* `ProbabilityTheory.tendsto_cdf_of_tendsto`: weak convergence of probability measures on `ℝ` gives
  the convergence of their distribution functions at every continuity point of the limit's
  (one implication of the portmanteau theorem).
* `ProbabilityTheory.dense_setOf_continuousAt_cdf`: the continuity points of a distribution function
  are dense.
* `Monotone.tendsto_of_tendsto_dense`: monotone functions that converge on a dense set to a function
  continuous at `x` converge at `x`.
* `tendsto_iSup_abs_sub_of_tendsto` (**Pólya's theorem**): monotone functions with values in
  `[0, 1]` that converge pointwise to a continuous distribution function converge uniformly.
* `iSup_eq_iSup_rat_of_continuousWithinAt_Ici`: the supremum over `ℝ` of a bounded right-continuous
  function is its supremum over `ℚ`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory

/-- Weak convergence of probability measures on `ℝ` gives the convergence of their distribution
functions at every continuity point of the limit's. -/
theorem tendsto_cdf_of_tendsto {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {x : ℝ}
    (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun i => cdf (μs i : Measure ℝ) x) l (𝓝 (cdf (μ : Measure ℝ) x)) := by
  have hnull : (μ : Measure ℝ) (frontier (Iic x)) = 0 := by
    have hleft : Function.leftLim (cdf (μ : Measure ℝ)) x = cdf (μ : Measure ℝ) x :=
      leftLim_eq_of_tendsto (hx.tendsto.mono_left nhdsWithin_le_nhds)
    rw [frontier_Iic, ← measure_cdf (μ := (μ : Measure ℝ)), StieltjesFunction.measure_singleton,
      hleft, sub_self, ENNReal.ofReal_zero]
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hnull
  simp_rw [cdf_eq_real, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1

/-- The continuity points of a distribution function are dense. -/
theorem dense_setOf_continuousAt_cdf (μ : Measure ℝ) : Dense {x | ContinuousAt (cdf μ) x} := by
  have h := Set.Countable.dense_compl ℝ (monotone_cdf μ).countable_not_continuousAt
  simpa only [compl_ofPred, not_not] using h

end ProbabilityTheory

/-- Monotone functions that converge on a dense set to a function continuous at `x` converge at
`x`. -/
theorem Monotone.tendsto_of_tendsto_dense {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ i, Monotone (F i)) {D : Set ℝ} (hD : Dense D)
    (h : ∀ d ∈ D, Tendsto (fun i => F i d) l (𝓝 (G d))) {x : ℝ} (hx : ContinuousAt G x) :
    Tendsto (fun i => F i x) l (𝓝 (G x)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 (hx.eventually (lt_mem_nhds ha))
    obtain ⟨d, hdD, hd⟩ := hD.exists_between (show x - ε < x by linarith)
    have hGd : a < G d := hεG (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hd.1, hd.2])
    filter_upwards [(h d hdD).eventually (lt_mem_nhds hGd)] with i hi
    exact hi.trans_le (hF i hd.2.le)
  · intro a ha
    obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 (hx.eventually (gt_mem_nhds ha))
    obtain ⟨d, hdD, hd⟩ := hD.exists_between (show x < x + ε by linarith)
    have hGd : G d < a := hεG (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hd.1, hd.2])
    filter_upwards [(h d hdD).eventually (gt_mem_nhds hGd)] with i hi
    exact (hF i hd.1.le).trans_lt hi

/-- **Pólya's theorem** (`pr1994:polya`, as Politis and Romano (1994, p. 2035) cite it): monotone
functions with values in `[0, 1]` that converge pointwise to a continuous monotone function with
limits `0` at `-∞` and `1` at `+∞` converge uniformly. -/
theorem tendsto_iSup_abs_sub_of_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ i, Monotone (F i)) (hF0 : ∀ i x, 0 ≤ F i x) (hF1 : ∀ i x, F i x ≤ 1)
    (hG : Continuous G) (hGm : Monotone G) (hGbot : Tendsto G atBot (𝓝 0))
    (hGtop : Tendsto G atTop (𝓝 1)) (h : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) :
    Tendsto (fun i => ⨆ x, |F i x - G x|) l (𝓝 0) := by
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    le_of_tendsto hGbot (eventually_atBot.2 ⟨x, fun y hy => hGm hy⟩)
  have hG1 : ∀ x, G x ≤ 1 := fun x =>
    ge_of_tendsto hGtop (eventually_atTop.2 ⟨x, fun y hy => hGm hy⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / 3 with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨A, hA⟩ : ∃ A, G A < η := (hGbot.eventually (gt_mem_nhds hη)).exists
  obtain ⟨B₀, hB₀⟩ : ∃ B, 1 - η < G B :=
    (hGtop.eventually (lt_mem_nhds (by linarith : 1 - η < 1))).exists
  set B := max B₀ (A + 1) with hB_def
  have hAB : A < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hB : 1 - η < G B := lt_of_lt_of_le hB₀ (hGm (le_max_left _ _))
  -- `G` is uniformly continuous on `[A, B]`
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := A) (b := B)).uniformContinuousOn_of_continuous hG.continuousOn) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - A) / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hN
  set w := (B - A) / N with hw_def
  have hw : 0 < w := div_pos (by linarith) hN0
  have hwδ : w < δ := by
    rw [hw_def, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  -- the grid `A + j w`, `j ≤ N`
  set a : ℕ → ℝ := fun j => A + j * w with ha_def
  have ha0 : a 0 = A := by simp [ha_def]
  have haN : a N = B := by
    simp only [ha_def, hw_def]
    field_simp
    ring
  have ha_mem : ∀ j ≤ N, a j ∈ Icc A B := by
    intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    constructor
    · simp only [ha_def]
      nlinarith [hw.le, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · rw [← haN]
      simp only [ha_def]
      nlinarith
  have hev : ∀ᶠ i in l, ∀ j ∈ Finset.range (N + 1), |F i (a j) - G (a j)| < η := by
    rw [Filter.eventually_all_finset]
    intro j _
    filter_upwards [Metric.tendsto_nhds.1 (h (a j)) η hη] with i hi
    rwa [Real.dist_eq] at hi
  filter_upwards [hev] with i hi
  have hiA : |F i A - G A| < η := ha0 ▸ hi 0 (by simp)
  have hiB : |F i B - G B| < η := haN ▸ hi N (by simp)
  have hbound : ∀ x, |F i x - G x| ≤ 2 * η := by
    intro x
    rw [abs_sub_le_iff]
    rcases le_or_gt x A with hxA | hxA
    · have h1 := hF i hxA
      have h2 := hGm hxA
      rw [abs_lt] at hiA
      constructor <;> linarith [hF0 i x, hG0 x]
    rcases le_or_gt B x with hxB | hxB
    · have h1 := hF i hxB
      have h2 := hGm hxB
      rw [abs_lt] at hiB
      constructor <;> linarith [hF1 i x, hG1 x]
    -- `A < x < B`: `x` lies between two consecutive grid points
    set j := ⌊(x - A) / w⌋₊ with hj_def
    have hxA' : 0 ≤ (x - A) / w := div_nonneg (by linarith) hw.le
    have hj_le : (j : ℝ) ≤ (x - A) / w := Nat.floor_le hxA'
    have hj_lt : (x - A) / w < j + 1 := Nat.lt_floor_add_one _
    have hjN : j < N := by
      rw [hj_def, Nat.floor_lt hxA', div_lt_iff₀ hw]
      rw [hw_def]
      field_simp
      linarith
    have hlo : a j ≤ x := by
      simp only [ha_def]
      rw [le_div_iff₀ hw] at hj_le
      linarith
    have hhi : x ≤ a (j + 1) := by
      simp only [ha_def]
      rw [div_lt_iff₀ hw] at hj_lt
      push_cast
      linarith
    have hGstep : |G (a j) - G (a (j + 1))| < η := by
      have := hδG (a j) (ha_mem j hjN.le) (a (j + 1)) (ha_mem (j + 1) hjN)
        (by rw [Real.dist_eq, abs_lt]; simp only [ha_def]; push_cast; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    have hij := hi j (Finset.mem_range.2 (by omega))
    have hij' := hi (j + 1) (Finset.mem_range.2 (by omega))
    rw [abs_lt] at hGstep hij hij'
    have h1 := hF i hlo
    have h2 := hF i hhi
    have h3 := hGm hlo
    have h4 := hGm hhi
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun x => abs_nonneg _)]
  calc ⨆ x, |F i x - G x| ≤ 2 * η := ciSup_le hbound
    _ < ε := by linarith

/-- The supremum over `ℝ` of a bounded right-continuous function is its supremum over `ℚ`. -/
theorem iSup_eq_iSup_rat_of_continuousWithinAt_Ici {f : ℝ → ℝ} (hf : BddAbove (range f))
    (hc : ∀ x, ContinuousWithinAt f (Ici x) x) : ⨆ x, f x = ⨆ q : ℚ, f q := by
  have hbq : BddAbove (range fun q : ℚ => f q) :=
    hf.mono (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  apply le_antisymm
  · refine ciSup_le fun x => le_of_forall_lt fun c hc' => ?_
    have hev : ∀ᶠ y in 𝓝[≥] x, c < f y := (hc x).eventually (lt_mem_nhds hc')
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn hu
    exact (hsub ⟨hxq.le, hqu⟩).trans_le (le_ciSup hbq q)
  · exact ciSup_le fun q => le_ciSup hf (q : ℝ)
