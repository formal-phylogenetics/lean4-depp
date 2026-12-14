# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them and named as
Mathlib would name them, so that they can be contributed to Mathlib. They import only Mathlib.

| File | Holds | Could go to |
| --- | --- | --- |
| [`Probability/UStatistic.lean`](Probability/UStatistic.lean) | [`ProbabilityTheory.uStat`](Probability/UStatistic.lean#L45) (the U-statistic of a kernel, not necessarily symmetric, the subsets taken in increasing order of index); [`hasSubgaussianMGF_uStat_sub`](Probability/UStatistic.lean#L270), [`measureReal_uStat_sub_ge_le`](Probability/UStatistic.lean#L356) (Hoeffding's inequality for U-statistics, by Hoeffding's argument); [`integral_uStat`](Probability/UStatistic.lean#L202); [`iIndepFun.map_comp_eq_pi`](Probability/UStatistic.lean#L61), [`iIndepFun.blocks`](Probability/UStatistic.lean#L73) (independent observations at distinct indices, and in disjoint blocks); [`HasSubgaussianMGF.sum_mul_of_sum_eq_one`](Probability/UStatistic.lean#L234) (convex combinations keep the parameter) | a new `Mathlib/Probability/UStatistic.lean`; `Mathlib/Probability/Moments/SubGaussian.lean`, `Mathlib/Probability/Independence/Basic.lean` |
| [`Probability/CDF.lean`](Probability/CDF.lean) | [`ProbabilityTheory.tendsto_cdf_of_tendsto`](Probability/CDF.lean#L33) (weak convergence gives the convergence of distribution functions at continuity points); [`dense_setOf_continuousAt_cdf`](Probability/CDF.lean#L47); [`Monotone.tendsto_of_tendsto_dense`](Probability/CDF.lean#L55); [`tendsto_iSup_abs_sub_of_tendsto`](Probability/CDF.lean#L77) (Pólya's theorem); [`iSup_eq_iSup_rat_of_continuousWithinAt_Ici`](Probability/CDF.lean#L180) | `Mathlib/Probability/CDF.lean`, `Mathlib/MeasureTheory/Measure/Portmanteau.lean`, `Mathlib/Topology/Order/MonotoneConvergence.lean` |
| [`Probability/ConvergenceInMeasure.lean`](Probability/ConvergenceInMeasure.lean) | [`MeasureTheory.exists_strictMono_forall_tendsto_ae`](Probability/ConvergenceInMeasure.lean#L24) (countably many sequences converging in measure have a common almost everywhere convergent subsequence) | `Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean` |

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).
