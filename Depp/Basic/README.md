# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them and named as
Mathlib would name them, so that they can be contributed to Mathlib. They import only Mathlib.

| File | Holds | Could go to |
| --- | --- | --- |
| `Analysis/InnerProductSpace/Configuration.lean` | `EuclideanSpace.exists_linearIsometry_fin` (`ℝ^m` embeds isometrically in `ℝ^n` for `m ≤ n`); `exists_euclideanSpace_fin_dist_eq` (`n` points of a real inner product space have a congruent copy in `ℝ^(n-1)`); `LinearIndependent.of_inner_eq` (families with the same Gram matrix are linearly independent together); `AffineIndependent.of_forall_dist_eq` (families with the same pairwise distances are affinely independent together) | `Mathlib/Analysis/InnerProductSpace/PiL2.lean`, `Mathlib/Analysis/InnerProductSpace/GramMatrix.lean`, `Mathlib/LinearAlgebra/AffineSpace/FiniteDimensional.lean` |

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).
