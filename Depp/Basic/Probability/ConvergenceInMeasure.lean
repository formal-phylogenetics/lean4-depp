module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# A common almost everywhere convergent subsequence

* `MeasureTheory.exists_strictMono_forall_tendsto_ae`: countably many sequences of functions that
  converge in measure have a common subsequence along which all of them converge almost everywhere.
  The subsequence is extracted along a diagonal: its `j`-th term makes each of the first `j`
  sequences `2^{-j}`-close to its limit outside a set of measure at most `2^{-j}`, and the first
  Borel–Cantelli lemma does the rest.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- Countably many sequences of functions that converge in measure have a common subsequence along
which all of them converge almost everywhere. -/
theorem exists_strictMono_forall_tendsto_ae {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [PseudoEMetricSpace E] {f : ℕ → ℕ → α → E} {g : ℕ → α → E}
    (hf : ∀ k, TendstoInMeasure μ (f k) atTop (g k)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun j => f k (ψ j) ω) atTop (𝓝 (g k ω)) := by
  sorry

end MeasureTheory
