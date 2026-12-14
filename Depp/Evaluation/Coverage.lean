module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The MAG coverage of a sample

DEPP, *Case Study on TD* (p. 24): "We calculated a MAG coverage metric for each sample to represent
the proportion of sequencing data covered by a MAG. It equals (Σ_{i∈M} L_iC_i)/(Σ_{i∈N} L_iC_i),
where M is the set of contigs constituting MAGs, N is the set of all contigs in a metagenome
assembly, L is the length (bp) of a contig, C is the coverage of a contig".

* `magCoverage`, `magCoverage_mem_Icc` (`def:mag-coverage`): the coverage is a proportion, in
  `[0, 1]`.
-/

@[expose] public noncomputable section

namespace Depp

/-- The MAG coverage of a sample (p. 24): the sequencing data of the contigs `M` of its MAGs, as a
fraction of that of all its contigs `N`; `L i` is the length and `C i` the coverage of contig `i`. -/
def magCoverage {ι : Type*} (M N : Finset ι) (L C : ι → ℝ) : ℝ :=
  (∑ i ∈ M, L i * C i) / (∑ i ∈ N, L i * C i)

/-- **The MAG coverage is a proportion** (`def:mag-coverage`, p. 24). -/
theorem magCoverage_mem_Icc {ι : Type*} {M N : Finset ι} (hMN : M ⊆ N) {L C : ι → ℝ}
    (hL : ∀ i ∈ N, 0 ≤ L i) (hC : ∀ i ∈ N, 0 ≤ C i) : magCoverage M N L C ∈ Set.Icc 0 1 := by
  have hnn : ∀ i ∈ N, 0 ≤ L i * C i := fun i hi => mul_nonneg (hL i hi) (hC i hi)
  have hM : 0 ≤ ∑ i ∈ M, L i * C i := Finset.sum_nonneg fun i hi => hnn i (hMN hi)
  have hMN' : ∑ i ∈ M, L i * C i ≤ ∑ i ∈ N, L i * C i :=
    Finset.sum_le_sum_of_subset_of_nonneg hMN fun i hi _ => hnn i hi
  refine ⟨div_nonneg hM (hM.trans hMN'), div_le_one_of_le₀ hMN' (hM.trans hMN')⟩

end Depp
