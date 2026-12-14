module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.HeineCantor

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
  sorry

/-- The continuity points of a distribution function are dense. -/
theorem dense_setOf_continuousAt_cdf (μ : Measure ℝ) : Dense {x | ContinuousAt (cdf μ) x} := by
  sorry

end ProbabilityTheory

/-- Monotone functions that converge on a dense set to a function continuous at `x` converge at
`x`. -/
theorem Monotone.tendsto_of_tendsto_dense {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ i, Monotone (F i)) {D : Set ℝ} (hD : Dense D)
    (h : ∀ d ∈ D, Tendsto (fun i => F i d) l (𝓝 (G d))) {x : ℝ} (hx : ContinuousAt G x) :
    Tendsto (fun i => F i x) l (𝓝 (G x)) := by
  sorry

/-- **Pólya's theorem**: monotone functions with values in `[0, 1]` that converge pointwise to a
continuous monotone function with limits `0` at `-∞` and `1` at `+∞` converge uniformly. -/
theorem tendsto_iSup_abs_sub_of_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ i, Monotone (F i)) (hF0 : ∀ i x, 0 ≤ F i x) (hF1 : ∀ i x, F i x ≤ 1)
    (hG : Continuous G) (hGm : Monotone G) (hGbot : Tendsto G atBot (𝓝 0))
    (hGtop : Tendsto G atTop (𝓝 1)) (h : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) :
    Tendsto (fun i => ⨆ x, |F i x - G x|) l (𝓝 0) := by
  sorry

/-- The supremum over `ℝ` of a bounded right-continuous function is its supremum over `ℚ`. -/
theorem iSup_eq_iSup_rat_of_continuousWithinAt_Ici {f : ℝ → ℝ} (hf : BddAbove (range f))
    (hc : ∀ x, ContinuousWithinAt f (Ici x) x) : ⨆ x, f x = ⨆ q : ℚ, f q := by
  sorry
