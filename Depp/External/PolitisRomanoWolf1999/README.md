# Politis, Romano, Wolf 1999

D. N. Politis, J. P. Romano, M. Wolf, *Subsampling*, Springer Series in Statistics, Springer
(1999), [doi:10.1007/978-1-4612-1554-7](https://doi.org/10.1007/978-1-4612-1554-7).

## The statement

[`External.PolitisRomanoWolf1999.Assumption2_2_1`](Rate.lean#L35): Assumption 2.2.1, that the law of
`τ_n (θ̂_n − θ)` converges weakly to a limit law `J`. `assumption2_2_1_sampleMean` (`prw:clt`): the
mean of independent, identically distributed observations with a finite variance satisfies it with
`τ_n = √n` and the normal limit law of variance `Var[Y]`.

## How the paper uses it

DEPP, p. 22: Theorem 2.2.1 of the book, under Assumption 2.2.1, motivates the correction `√(m/n)`
of its subsampling; "by central theorem limit [sic], for any estimator that can be described as the sum
of independent random variables, `τ_n = √n` is the correct choice" ([`Depp.clt_rate`](../../Uncertainty.lean#L123)). Theorem 2.2.1
itself is not formalized.

## The proof

The central limit theorem of Mathlib (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`),
with the normalization `√n (θ̂_n − θ) = (√n)⁻¹ (Σ_{k<n} Y_k − n θ)`.
