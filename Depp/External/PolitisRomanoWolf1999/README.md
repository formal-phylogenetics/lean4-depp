# Politis, Romano, Wolf 1999

D. N. Politis, J. P. Romano, M. Wolf, *Subsampling*, Springer Series in Statistics, Springer
(1999), [doi:10.1007/978-1-4612-1554-7](https://doi.org/10.1007/978-1-4612-1554-7).

## The statements

- [`External.PolitisRomanoWolf1999.Assumption2_2_1`](Rate.lean#L35): Assumption 2.2.1, that the law
  of `τ_n (θ̂_n − θ)` converges weakly to a limit law `J`. [`assumption2_2_1_sampleMean`](Rate.lean#L42) (`prw:clt`):
  the mean of independent, identically distributed observations with a finite variance satisfies it
  with `τ_n = √n` and the normal limit law of variance `Var[Y]`.
- [`theorem2_2_1_i`](Subsampling.lean#L58), [`theorem2_2_1_ii`](Subsampling.lean#L74)
  (`prw:thm:2.2.1`): Theorem 2.2.1, the convergence of the subsampling distribution `L_n` to the
  limit law at its continuity points, in probability, and uniformly when the limit law is
  continuous, under Assumption 2.2.1 for `θ̂_n = T_n(X_1, …, X_n)`, `τ_b/τ_n → 0`, `b → ∞` and
  `b/n → 0`. The book is not available here, and the statement is taken from the theorem's first
  publication, Theorem 2.1 of D. N. Politis, J. P. Romano, *Large sample confidence regions based on
  subsamples under minimal assumptions*, Ann. Statist. 22(4) (1994) 2031–2050
  ([`../PolitisRomano1994/README.md`](../PolitisRomano1994/README.md)), parts (i) and (ii). Its
  part (iii), on the coverage of the confidence interval, is false as printed there, and DEPP does
  not use it. [`assumption2_2_1_iff_assumptionA`](Subsampling.lean#L34): for independent
  observations with a common law, Assumption 2.2.1 for `θ̂_n` is Politis and Romano's Assumption A.

## How the paper uses it

DEPP, p. 22: Theorem 2.2.1 of the book, under Assumption 2.2.1, motivates the subsampling and its
correction `√(m/n)`: the distribution of `τ_b(θ̂_b − θ̂_n)` converges to that of `τ_n(θ̂_n − θ)`
as long as `b → ∞` and `b/n → 0` ([`Depp.subsampling_tendsto`](../../Uncertainty.lean#L151),
[`Depp.subsampling_tendsto_uniformly`](../../Uncertainty.lean#L181), and, with DEPP's `τ_n = √n`
and `m = n / log^{0.1}(n)`, [`Depp.subsampling_tendsto_sqrt`](../../Uncertainty.lean#L198)); "by
central theorem limit [sic], for any estimator that can be described as the sum of independent
random variables, `τ_n = √n` is the correct choice" ([`Depp.clt_rate`](../../Uncertainty.lean#L128)).

## The proofs

Assumption 2.2.1 for a sample mean: the central limit theorem of Mathlib
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`), with the normalization
`√n (θ̂_n − θ) = (√n)⁻¹ (Σ_{k<n} Y_k − n θ)`. Theorem 2.2.1: Politis and Romano's Theorem 2.1(i)
and (ii), through [`assumption2_2_1_iff_assumptionA`](Subsampling.lean#L34), which identifies the law of `τ_n(θ̂_n − θ)`
with `J_n(P)`.
