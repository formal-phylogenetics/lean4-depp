module

public import Depp.External.JukesCantor1969.Model
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Jukes–Cantor distance converges to the tree distance

Sequences evolve under the Jukes–Cantor model on a rooted tree, with independent, identically
distributed sites. The proportion `p_L` of the first `L` sites at which the sequences of two taxa
differ converges almost surely, by the strong law of large numbers, to the probability that they
differ at a site, `3/4 (1 − e^{-4d/3})`, where `d` is the length of the path between them
(`sum_inputProb_pattern_ne`). So the Jukes–Cantor distance `−3/4 log(1 − 4/3 p_L)` converges
almost surely to `d`.

* `siteLaw H ℓ`: the law of the states of the taxa at one site.
* `pathLength_eq_log` (`jukes1969:mu`): the relation of Jukes and Cantor between the path length
  `μ` and the probability `p` of a difference, `μ = 3/4 ln (3/(3 − 4p))`.
* `pDistance`, `jcDistance`: the proportion of differing sites, and the Jukes–Cantor correction;
  `jcDistance_eq`: its form in the source.
* `jcDistance_tendsto`: the convergence, for all pairs of taxa at once.
* `exists_iid_sites`: independent sites with this law exist.
-/

@[expose] public noncomputable section

namespace External.JukesCantor1969

open Finset Phylogenetics Real MeasureTheory ProbabilityTheory Filter Topology Function
open scoped Classical

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {H : Finset (Finset X)} {ℓ : Finset X → ℝ}

/-- The length of the path between the taxa `i` and `j`: the total length of the branches that
separate them. -/
def pathLength (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (i j : X) : ℝ :=
  ∑ e ∈ (univ : Finset (Branch H)).filter
    (fun e => (i ∈ e.1 ∧ j ∉ e.1) ∨ (j ∈ e.1 ∧ i ∉ e.1)), ℓ e.1

/-- The law of the states of the taxa at one site, under the Jukes–Cantor model on the rooted tree
`H` with branch lengths `ℓ`. -/
def siteLaw (H : Finset (Finset X)) (ℓ : Finset X → ℝ) : Measure (X → Fin 4) :=
  ∑ ω : Input H, ENNReal.ofReal (inputProb H ℓ ω) • Measure.dirac (pattern H ω)

/-- The proportion of the first `L` sites at which the sequences of `i` and `j` differ. -/
def pDistance {Ω : Type*} (σ : ℕ → Ω → X → Fin 4) (i j : X) (L : ℕ) (ω : Ω) : ℝ :=
  (((range L).filter fun k => σ k ω i ≠ σ k ω j).card : ℝ) / L

/-- The Jukes–Cantor distance of a proportion `p` of differing sites: `−3/4 log(1 − 4/3 p)`. -/
def jcDistance (p : ℝ) : ℝ := -(3 / 4) * log (1 - 4 / 3 * p)

theorem inputProb_nonneg (hℓ : ∀ e : Branch H, 0 ≤ ℓ e.1) (ω : Input H) :
    0 ≤ inputProb H ℓ ω := by
  unfold inputProb replProb
  refine mul_nonneg (prod_nonneg fun e _ => ?_) (by positivity)
  split_ifs
  · linarith [keep_le_one (hℓ e)]
  · exact (keep_pos _).le

theorem sum_inputProb : ∑ ω, inputProb H ℓ ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [inputProb, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← sum_mul, sum_replProb]
  push_cast
  rw [← mul_pow]
  norm_num

theorem siteLaw_apply (S : Set (X → Fin 4)) :
    siteLaw H ℓ S = ∑ ω : Input H, ENNReal.ofReal (inputProb H ℓ ω) * S.indicator 1 (pattern H ω) := by
  simp [siteLaw, Measure.dirac_apply]

theorem isProbabilityMeasure_siteLaw (hℓ : ∀ e : Branch H, 0 ≤ ℓ e.1) :
    IsProbabilityMeasure (siteLaw H ℓ) := by
  constructor
  rw [siteLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => inputProb_nonneg hℓ ω, sum_inputProb,
    ENNReal.ofReal_one]

/-- The probability that `i` and `j` differ at a site. -/
theorem siteLaw_ne (hH : IsHierarchy H) (hℓ : ∀ e : Branch H, 0 ≤ ℓ e.1) (i j : X) :
    (siteLaw H ℓ {f | f i ≠ f j}).toReal =
      3 / 4 * (1 - exp (-(4 / 3) * pathLength H ℓ i j)) := by
  rw [siteLaw_apply, ENNReal.toReal_sum (fun ω _ => by
    simp only [Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp)]
  rw [pathLength, ← sum_inputProb_pattern_ne hH i j]
  refine sum_congr rfl fun ω _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inputProb_nonneg hℓ ω)]
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> simp

/-- **Jukes, Cantor 1969, p. 100** (`jukes1969:mu`): "the mean number of base differences at a
single position on the mRNA, μ, is related to the observed fraction of residues with single base
differences, p, by the expression μ = 3/4 ln (3/(3 − 4p))". For two taxa of a rooted tree under
the model, with `μ` the length of the path between them and `p` the probability that their states
at a site differ. Jukes and Cantor give the relation without a proof ("It can be shown"); the proof
is the computation of `p` by the replacement form of the model (`sum_inputProb_pattern_ne`). -/
theorem pathLength_eq_log (hH : IsHierarchy H) (hℓ : ∀ e : Branch H, 0 ≤ ℓ e.1) (i j : X) :
    pathLength H ℓ i j = 3 / 4 * log (3 / (3 - 4 * (siteLaw H ℓ {f | f i ≠ f j}).toReal)) := by
  rw [siteLaw_ne hH hℓ i j,
    show 3 - 4 * (3 / 4 * (1 - exp (-(4 / 3) * pathLength H ℓ i j))) =
      3 * exp (-(4 / 3) * pathLength H ℓ i j) by ring,
    div_mul_cancel_left₀ three_ne_zero, log_inv, log_exp]
  ring

/-- The source's form of the Jukes–Cantor distance: `−3/4 ln(1 − 4/3 p) = 3/4 ln (3/(3 − 4p))`. -/
theorem jcDistance_eq (p : ℝ) : jcDistance p = 3 / 4 * log (3 / (3 - 4 * p)) := by
  unfold jcDistance
  rw [show 3 / (3 - 4 * p) = (1 - 4 / 3 * p)⁻¹ by field_simp, log_inv]
  ring

theorem continuousAt_jcDistance (d : ℝ) :
    ContinuousAt jcDistance (3 / 4 * (1 - exp (-(4 / 3) * d))) := by
  unfold jcDistance
  refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
  · fun_prop
  · rw [show 1 - 4 / 3 * (3 / 4 * (1 - exp (-(4 / 3) * d))) = exp (-(4 / 3) * d) by ring]
    exact (exp_pos _).ne'

/-- **Consistency of the Jukes–Cantor distance.** For sequences of independent sites, each with the
law of the Jukes–Cantor model on the rooted tree `H` with nonnegative branch lengths `ℓ`, almost
surely, for every pair of taxa, the Jukes–Cantor distance of the proportion of differing sites
converges to the length of the path between them. -/
theorem jcDistance_tendsto (hH : IsHierarchy H) (hℓ : ∀ e : Branch H, 0 ≤ ℓ e.1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → X → Fin 4} (hσ : ∀ k, Measurable (σ k)) (hindep : iIndepFun σ P)
    (hlaw : ∀ k, P.map (σ k) = siteLaw H ℓ) :
    ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun L => jcDistance (pDistance σ i j L ω)) atTop
      (𝓝 (pathLength H ℓ i j)) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  let F : (X → Fin 4) → ℝ := fun f => if f i ≠ f j then 1 else 0
  have hF : Measurable F := measurable_of_countable F
  let Y : ℕ → Ω → ℝ := fun k => F ∘ σ k
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k =>
    (IdentDistrib.mk (hσ k).aemeasurable (hσ 0).aemeasurable (by rw [hlaw, hlaw])).comp hF
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun k l hkl =>
    (hindep.indepFun hkl).comp hF hF
  have hint : Integrable (Y 0) P := by
    refine Integrable.of_bound (hF.comp (hσ 0)).aestronglyMeasurable 1 (Eventually.of_forall
      fun ω => ?_)
    simp only [Y, F, Function.comp]
    split_ifs <;> simp
  have hmean : P[Y 0] = (siteLaw H ℓ {f | f i ≠ f j}).toReal := by
    have hprob := isProbabilityMeasure_siteLaw hℓ
    rw [← hlaw 0]
    rw [show (P[Y 0]) = ∫ x, F (σ 0 x) ∂P from rfl, ← integral_map (hσ 0).aemeasurable
      hF.aestronglyMeasurable]
    rw [show F = Set.indicator {f : X → Fin 4 | f i ≠ f j} 1 from funext fun f => by
      simp [F, Set.indicator]]
    rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def]
  filter_upwards [strong_law_ae Y hint hpair hident] with ω hω
  rw [hmean] at hω
  rw [pathLength_eq_log hH hℓ i j, ← jcDistance_eq]
  have hcont := continuousAt_jcDistance (pathLength H ℓ i j)
  rw [← siteLaw_ne hH hℓ i j] at hcont
  refine hcont.tendsto.comp (hω.congr fun L => ?_)
  simp only [pDistance, Y, F, Function.comp, smul_eq_mul, sum_boole, div_eq_inv_mul]

/-- Independent sites with the law of the Jukes–Cantor model exist: the coordinates of the infinite
product of copies of the site law. -/
theorem exists_iid_sites (hℓ : ∀ e : Branch H, 0 ≤ ℓ e.1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (σ : ℕ → Ω → X → Fin 4), (∀ k, Measurable (σ k)) ∧ iIndepFun σ P ∧
        ∀ k, P.map (σ k) = siteLaw H ℓ := by
  have := isProbabilityMeasure_siteLaw (H := H) hℓ
  refine ⟨ℕ → X → Fin 4, inferInstance, Measure.infinitePi fun _ => siteLaw H ℓ, inferInstance,
    fun k ω => ω k, fun k => measurable_pi_apply k, ?_, fun k => Measure.infinitePi_map_eval _ k⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (by fun_prop)]
  simp only [Measure.infinitePi_map_eval]
  exact Measure.map_id

end External.JukesCantor1969
