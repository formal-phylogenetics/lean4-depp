module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hoeffding's inequality for U-statistics

The U-statistic of degree `b` with kernel `h : (Fin b → S) → ℝ` on a sample `x : Fin n → S` is the
mean of `h` over the subsets of size `b` of the sample's indices, the kernel taking the elements of
each subset in increasing order of index (`uStat`). The kernel need not be symmetric.

For independent observations with a common law `μ` and a kernel with values in `[a, c]`, the
U-statistic minus its mean `∫ h d(μ^b)` has a sub-Gaussian moment generating function with
parameter `((c - a)/2)^2 / ⌊n/b⌋` (`hasSubgaussianMGF_uStat_sub`), so that
`P(U − E U ≥ t) ≤ exp(−2 ⌊n/b⌋ t² / (c − a)²)` for `t ≥ 0` (`measureReal_uStat_sub_ge_le`).

The proof is Hoeffding's argument. With `k = ⌊n/b⌋`, the U-statistic is the average, over the
permutations `π` of the indices, of the mean `W(π)` of the kernel on the `k` disjoint blocks
`π({ib, …, ib + b − 1})`, `i < k` (`uStat_eq_sum_perm`): every subset of size `b` is the image of a
block under the same number of permutations (`sum_perm_map_eq`). By the convexity of `exp`,
`E exp(s(U − EU)) ≤ avg_π E exp(s(W(π) − EU))`, and each `W(π)` is the mean of `k` independent
variables with values in `[a, c]` and mean `EU` (`iIndepFun.blocks`, `iIndepFun.map_comp_eq_pi`), to
which Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) applies.

* `uStat`: the U-statistic; `uStat_neg`: that of `-h` is `-uStat h`.
* `integral_uStat`: its mean is `∫ h d(μ^b)` when `b ≤ n`.
* `hasSubgaussianMGF_uStat_sub`, `measureReal_uStat_sub_ge_le`: Hoeffding's inequality.
-/

@[expose] public noncomputable section

open MeasureTheory Finset Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {P : Measure Ω}

/-- The U-statistic of degree `b` with kernel `h` on the sample `x`: the mean of `h` over the
subsets of size `b` of the sample's indices, each subset's elements taken in increasing order. -/
def uStat {b n : ℕ} (h : (Fin b → S) → ℝ) (x : Fin n → S) : ℝ :=
  ((n.choose b : ℕ) : ℝ)⁻¹ *
    ∑ s : {s : Finset (Fin n) // s.card = b}, h (x ∘ s.1.orderEmbOfFin s.2)

theorem uStat_neg {b n : ℕ} (h : (Fin b → S) → ℝ) (x : Fin n → S) :
    uStat (fun y => -h y) x = -uStat h x := by
  simp [uStat, Finset.sum_neg_distrib]

/-- Independent observations with a common law `μ`, taken at distinct indices, have the product
law. -/
theorem iIndepFun.map_comp_eq_pi {ι κ : Type*} [Fintype κ] {X : ι → Ω → S}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) {μ : Measure S}
    [IsProbabilityMeasure μ] (hlaw : ∀ i, P.map (X i) = μ) {g : κ → ι}
    (hg : Function.Injective g) :
    P.map (fun ω j => X (g j) ω) = Measure.pi fun _ : κ => μ := by
  sorry

/-- Independent observations with a common law, grouped in disjoint blocks: the blocks are
independent. -/
theorem iIndepFun.blocks {ι α β : Type*} [Fintype α] [Fintype β] {X : ι → Ω → S}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) {μ : Measure S}
    [IsProbabilityMeasure μ] (hlaw : ∀ i, P.map (X i) = μ) {G : α × β → ι}
    (hG : Function.Injective G) :
    iIndepFun (fun (a : α) ω (j : β) => X (G (a, j)) ω) P := by
  sorry

/-- Every subset of size `b` of `Fin n` is the image of a given one, `B`, under `n! / C(n, b)`
permutations. -/
theorem sum_perm_map_eq {n b : ℕ} {B : Finset (Fin n)} (hB : B.card = b)
    (f : {s : Finset (Fin n) // s.card = b} → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f ⟨B.map σ.toEmbedding, by rw [card_map, hB]⟩ =
      ((n.factorial : ℝ) / n.choose b) * ∑ s, f s := by
  sorry

/-- The block `{ib, …, ib + b − 1}` of `Fin n`, for `i < ⌊n/b⌋`. -/
def uStatBlock (n b : ℕ) (i : Fin (n / b)) : Finset (Fin n) :=
  univ.map ⟨fun j : Fin b => Fin.castLE (Nat.div_mul_le_self n b) (finProdFinEquiv (i, j)),
    fun _ _ h => by simpa using h⟩

theorem card_uStatBlock (n b : ℕ) (i : Fin (n / b)) : (uStatBlock n b i).card = b := by
  simp [uStatBlock]

theorem disjoint_uStatBlock {n b : ℕ} {i i' : Fin (n / b)} (h : i ≠ i') :
    Disjoint (uStatBlock n b i) (uStatBlock n b i') := by
  sorry

/-- Hoeffding's representation: the U-statistic is the average, over the permutations `π` of the
indices, of the mean of the kernel on the blocks `π({ib, …, ib + b − 1})`, `i < ⌊n/b⌋`. -/
theorem uStat_eq_sum_perm {b n : ℕ} (hk : 0 < n / b) (h : (Fin b → S) → ℝ) (x : Fin n → S) :
    uStat h x = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ((n / b : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n / b), h (x ∘ ((uStatBlock n b i).map σ.toEmbedding).orderEmbOfFin
        (by rw [card_map, card_uStatBlock])) := by
  sorry

/-- The mean of a U-statistic of independent observations with a common law `μ` is the mean of its
kernel under `μ^b`. -/
theorem integral_uStat {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    {μ : Measure S} [IsProbabilityMeasure μ] (hlaw : ∀ i, P.map (X i) = μ) {b n : ℕ}
    (hbn : b ≤ n) {h : (Fin b → S) → ℝ} (hh : Measurable h) {a c : ℝ}
    (hac : ∀ y, h y ∈ Set.Icc a c) :
    P[fun ω => uStat h (fun i : Fin n => X i ω)] = ∫ y, h y ∂(Measure.pi fun _ => μ) := by
  sorry

/-- **Hoeffding's inequality for U-statistics**, sub-Gaussian form: for independent observations
with a common law `μ` and a kernel of degree `b` with values in `[a, c]`, the U-statistic minus its
mean has a sub-Gaussian moment generating function with parameter `((c - a)/2)^2 / ⌊n/b⌋`. -/
theorem hasSubgaussianMGF_uStat_sub {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {μ : Measure S} [IsProbabilityMeasure μ]
    (hlaw : ∀ i, P.map (X i) = μ) {b n : ℕ} (hk : 0 < n / b) {h : (Fin b → S) → ℝ}
    (hh : Measurable h) {a c : ℝ} (hac : ∀ y, h y ∈ Set.Icc a c) :
    HasSubgaussianMGF
      (fun ω => uStat h (fun i : Fin n => X i ω) - ∫ y, h y ∂(Measure.pi fun _ => μ))
      ((‖c - a‖₊ / 2) ^ 2 / (n / b : ℕ)) P := by
  sorry

/-- **Hoeffding's inequality for U-statistics**: for independent observations with a common law
`μ`, a kernel of degree `b` with values in `[a, c]` and `t ≥ 0`,
`P(U − E U ≥ t) ≤ exp(−2 ⌊n/b⌋ t² / (c − a)²)`. -/
theorem measureReal_uStat_sub_ge_le {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {μ : Measure S} [IsProbabilityMeasure μ]
    (hlaw : ∀ i, P.map (X i) = μ) (b n : ℕ) {h : (Fin b → S) → ℝ} (hh : Measurable h) {a c : ℝ}
    (hac : ∀ y, h y ∈ Set.Icc a c) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ uStat h (fun i : Fin n => X i ω) - ∫ y, h y ∂(Measure.pi fun _ => μ)} ≤
      exp (-2 * (n / b : ℕ) * t ^ 2 / (c - a) ^ 2) := by
  sorry

end ProbabilityTheory
