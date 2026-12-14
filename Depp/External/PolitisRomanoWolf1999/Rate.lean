module

public import Mathlib.Probability.CentralLimitTheorem

/-!
# Politis, Romano, Wolf (1999): the rate of convergence of a sample mean

D. N. Politis, J. P. Romano, M. Wolf, *Subsampling*, Springer (1999), Section 2.2.

Their Assumption 2.2.1 asks that `τ_n (θ̂_n − θ)` converge weakly to some distribution, for an
estimator `θ̂_n` computed from `n` observations and a normalizing sequence `τ_n`. DEPP (p. 22)
takes `τ_n = √n`, "by central limit theorem, for any estimator that can be described as the sum of
independent random variables". For the mean of independent, identically distributed variables with
a finite variance, this is the central limit theorem of Mathlib.

* `Assumption2_2_1`: the assumption, with the limit law `J` named.
* `assumption2_2_1_sampleMean` (`ext:clt-rate`): the sample mean satisfies it with `τ_n = √n` and
  the normal limit law of variance `Var[Y]`.
-/

@[expose] public noncomputable section

namespace External.PolitisRomanoWolf1999

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of the first `n` observations `Y 0, …, Y (n - 1)`. -/
def sampleMean (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, Y k ω) / n

/-- **Assumption 2.2.1** (Politis, Romano, Wolf 1999): the law of `τ_n (θ̂_n − θ)` converges weakly
to the law `J`. -/
def Assumption2_2_1 (θhat : ℕ → Ω → ℝ) (θ : ℝ) (τ : ℕ → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ProbabilityMeasure ℝ) : Prop :=
  TendstoInDistribution (fun n ω => τ n * (θhat n ω - θ)) atTop id (fun _ => P) (J : Measure ℝ)

/-- **The rate `√n`** (`ext:clt-rate`): for independent, identically distributed observations with
a finite variance, the sample mean satisfies Assumption 2.2.1 with `τ_n = √n`, the limit law being
the normal law of mean `0` and variance `Var[Y]` (the central limit theorem). -/
theorem assumption2_2_1_sampleMean {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    Assumption2_2_1 (sampleMean Y) P[Y 0] (fun n => √n) P
      ⟨gaussianReal 0 (Var[Y 0; P]).toNNReal, inferInstance⟩ := by
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 (Var[Y 0; P]).toNNReal)
    HasLaw.id hY hindep hident
  have heq : (fun (n : ℕ) ω => √(n : ℝ) * (sampleMean Y n ω - P[Y 0])) =
      fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * P[Y 0]) := by
    funext n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [sampleMean]
      generalize (n : ℝ) = x at hn' ⊢
      obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ x = s ^ 2 :=
        ⟨√x, Real.sqrt_pos.2 hn', (Real.sq_sqrt hn'.le).symm⟩
      rw [Real.sqrt_sq hs0.le]
      field_simp
  unfold Assumption2_2_1
  rw [heq]
  exact h

end External.PolitisRomanoWolf1999
