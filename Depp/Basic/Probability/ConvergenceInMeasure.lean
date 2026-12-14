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
  have hev : ∀ j : ℕ, ∀ᶠ m in atTop, ∀ k ∈ Finset.range (j + 1),
      μ {ω | (2⁻¹ : ℝ≥0∞) ^ j ≤ edist (f k m ω) (g k ω)} ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    rw [Filter.eventually_all_finset]
    intro k _
    have hpos : (0 : ℝ≥0∞) < 2⁻¹ ^ j := ENNReal.pow_pos (by simp) _
    exact (hf k _ hpos).eventually (eventually_le_nhds hpos)
  obtain ⟨ψ, hψ, hP⟩ := Filter.extraction_forall_of_eventually hev
  refine ⟨ψ, hψ, ?_⟩
  rw [ae_all_iff]
  intro k
  set s : ℕ → Set α :=
    fun j => {ω | (2⁻¹ : ℝ≥0∞) ^ (j + k) ≤ edist (f k (ψ (j + k)) ω) (g k ω)} with hs_def
  have hs : ∀ j, μ (s j) ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j =>
    (hP (j + k) k (Finset.mem_range.2 (by omega))).trans
      (pow_le_pow_of_le_one (by simp) (by norm_num) (by omega))
  have hsum : ∑' j, μ (s j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [tendsto_iff_edist_tendsto_0]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  have hlim : Tendsto (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  rw [eventually_atTop]
  refine ⟨N + k, fun j hj => ?_⟩
  have := hN (j - k) (by omega)
  simp only [hs_def, Set.mem_ofPred_eq, not_le] at this
  rw [show j - k + k = j by omega] at this
  exact this.le

end MeasureTheory
