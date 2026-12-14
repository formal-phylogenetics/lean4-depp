# Politis, Romano 1994

D. N. Politis, J. P. Romano, *Large sample confidence regions based on subsamples under minimal
assumptions*, Ann. Statist. 22(4) (1994) 2031–2050, Section 2.1.

## The statements

The setting (p. 2033): "`X_1, …, X_n` is a sample of `n` i.i.d. random variables taking values in an
arbitrary sample space `S`. The common probability measure generating the observations is denoted
`P`." `θ(P)` is real, `T_n = T_n(X_1, …, X_n)` estimates it, `J_n(P)` is the sampling distribution
of `τ_n(T_n − θ(P))` and `J_n(·, P)` its c.d.f. In [`Subsampling.lean`](Subsampling.lean):

- the observations are `X 0, X 1, …` (indexed from `0`), measurable on a probability space
  `(Ω, μ)`, independent, each with the law `P`; the statistic is a family of measurable maps
  `T n : (Fin n → S) → ℝ`, evaluated at the first `n` observations (`sample X n`);
- [`samplingDist`](Subsampling.lean#L51) and [`samplingCdf`](Subsampling.lean#L56) are `J_n(P)` and
  `J_n(x, P)`, defined from `P` through the product measure `P^n`;
  [`samplingDist_eq_map`](Subsampling.lean#L115) identifies `J_n(P)` with the law of
  `τ_n(T_n(X_1, …, X_n) − θ(P))`;
- [`AssumptionA`](Subsampling.lean#L62) (`pr1994:assumption-A`): "`J_n(P)` converges weakly to a
  limit law `J(P)`", as Mathlib's `TendstoInDistribution`;
- [`subsamplingCdf`](Subsampling.lean#L79) is `L_n(x)` of (2.1), the proportion of the
  `N_n = C(n, b)` subsets `Y_i` of size `b` with `τ_b(S_{n,i} − T_n) ≤ x`, where
  [`subsampleStat`](Subsampling.lean#L73), `S_{n,i}`, is "the statistic `T_b` evaluated at the data
  set `Y_i`". The subsets are sets of indices, and `T_b` takes their elements in increasing order of
  index, so that no symmetry of `T` is needed; [`subsamplingCdfTheta`](Subsampling.lean#L85) is
  `U_n(x)` of the proof, with `θ(P)` in place of `T_n`;
- [`equation2_4`](Subsampling.lean#L166) (`pr1994:eq:2.4`): "By an inequality of Hoeffding [see
  Serfling (1980), Theorem A, page 201]: for any `t > 0`,
  `Prob_P{U_n(x) − J_b(x, P) ≥ t} ≤ exp{−2[n/b]t²}`", and
  [`equation2_4_neg`](Subsampling.lean#L180), the same for `t < 0`; `[n/b]` is the integer part of
  `n/b`. [`integral_subsamplingCdfTheta`](Subsampling.lean#L156): `E[U_n(x)] = J_b(x, P)`.

Theorem 2.1 (pp. 2033–2034), in [`Theorem2_1.lean`](Theorem2_1.lean): "Assume Assumption A. Also
assume `τ_b/τ_n → 0`, `b → ∞` and `b/n → 0` as `n → ∞`. Let `x` be a continuity point of
`J(·, P)`." The ratio `τ_b/τ_n` presupposes `τ_n ≠ 0`, which the statements assume from some `n` on.

| Part | Lean | Status |
| --- | --- | --- |
| (i) `L_n(x) → J(x, P)` in probability | [`theorem2_1_i`](Theorem2_1.lean#L374) | proved |
| (ii) if `J(·, P)` is continuous, `sup_x \|L_n(x) − J_n(x, P)\| → 0` in probability | [`theorem2_1_ii`](Theorem2_1.lean#L424) | proved |
| (iii) if `J(·, P)` is continuous at `c(1 − α, P)`, `Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1 − α)} → 1 − α` | [`Theorem2_1_iii`](Coverage.lean#L44) | false: [`not_theorem2_1_iii`](Coverage.lean#L519) |
| (iv) if `Σ_n exp{−d[n/b]} < ∞` for every `d > 0` and `τ_b(T_n − θ(P)) → 0` almost surely, (i) and (ii) hold with probability one | [`theorem2_1_iv_i`](Theorem2_1.lean#L479), [`theorem2_1_iv_ii`](Theorem2_1.lean#L526) | proved |

Part (iv) uses, of the hypotheses of the theorem, Assumption A and `b → ∞` only; its Lean
statements drop `τ_b/τ_n → 0`, `b/n → 0` and `τ_n ≠ 0`, and are more general than printed.

## Part (iii) is false

[`Theorem2_1_iii`](Coverage.lean#L44) states (2.3) under the hypotheses of the theorem, for
`0 < α < 1`, a symmetric statistic and positive `τ_n` (for which the interval
`[T_n − τ_n⁻¹c_n(1 − α), ∞)` covers `θ(P)` exactly on the event of (2.3)), with
`c_n(1 − α) = inf{x : L_n(x) ≥ 1 − α}` ([`subsamplingQuantile`](Subsampling.lean#L91)) and
`c(1 − α, P) = inf{x : J(x, P) ≥ 1 − α}` ([`limitQuantile`](Subsampling.lean#L96)).
[`not_theorem2_1_iii`](Coverage.lean#L519) refutes it. Continuity of `J(·, P)` at `c(1 − α, P)`
does not prevent `J(·, P)` from staying at the level `1 − α` on an interval to the right of
`c(1 − α, P)` and jumping at its end; `c_n(1 − α)` can then fall at the jump with a probability that
does not vanish.

The counterexample, with `α = 1/2`: the observations are uniform on `[0, 1]`, `θ(P) = 0`, `τ_n = n`
and `b = ⌊n^{1/4}⌋`. For `m ≥ 1`, `g_m(x) = (max_i x_i)^m` is uniform on `[0, 1]` under `P^m`
([`Coverage.map_g`](Coverage.lean#L178)); with `ε_m = 1/(4(m + 1))` and `q_m = 1/2 − ε_m`, the statistic is
`T_m(x) = W_m(g_m(x))/m`, where `W_m(u) = u − q_m − 1` for `u ≤ q_m` and `W_m(u) = 0` otherwise.
`J_m(P)` puts the mass `1/2 + ε_m` at `0` and spreads the rest uniformly on `[−q_m − 1, −1]`; it
converges weakly to the law `J` with the mass `1/2` at `0` and uniform with mass `1/2` on
`[−3/2, −1]` ([`Coverage.assumptionA`](Coverage.lean#L239)). So `c(1/2, P) = −1`, `J(·, P)` is continuous there, and
`J(x, P) = 1/2` on `[−1, 0)`. The proportion of subsets `Y_i` with `g_b(Y_i) > q_b` is a U-statistic
of mean `1/2 + ε_b`; by (2.4) for `−U_n` it exceeds `1/2` with probability at least
`1 − exp(−2[n/b]ε_b²) ≥ 1 − exp(−b/32)`. On that event every `x < τ_n T_n` has `L_n(x) < 1/2`
([`Coverage.le_subsamplingQuantile`](Coverage.lean#L408)), so `τ_n T_n ≤ c_n(1/2)`, and the probability in (2.3) tends to
`1` ([`Coverage.tendsto_coverage`](Coverage.lean#L473)), not to `1/2`.

Politis and Romano prove (iii) by reference: "The proof of (iii) is very similar to the proof of
Theorem 1 of Beran (1984) given our result (i)." Beran (1984) is not available here. From (i), at
continuity points `x < c(1 − α, P)` the subsampling distribution stays below `1 − α`, so that
`c_n(1 − α) ≥ c(1 − α, P) − ε` with probability tending to one, and
`liminf Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1 − α)} ≥ 1 − α`. The matching upper bound needs
`c_n(1 − α)` to stay below `c(1 − α, P) + ε`, or below the end of the interval on which `J(·, P)`
equals `1 − α`, with `J(·, P)` continuous there. So (iii) holds when `J(x, P) > 1 − α` for every
`x > c(1 − α, P)`, or when `J(·, P)` is continuous at `sup{x : J(x, P) ≤ 1 − α}` as well. These
corrected statements are not formalized here.

## How DEPP uses it

DEPP (p. 22) cites Theorem 2.2.1 of Politis, Romano, Wolf (1999) for the convergence of the
subsampling distribution, which is parts (i) and (ii) of Theorem 2.1 here (the book's statement is
taken from this, its first publication: [`../PolitisRomanoWolf1999/README.md`](../PolitisRomanoWolf1999/README.md)).
DEPP's claim, [`Depp.subsampling_tendsto`](../../Uncertainty.lean#L151) and
[`Depp.subsampling_tendsto_uniformly`](../../Uncertainty.lean#L181), and its subsample size
`m = n / log^{0.1}(n)` with `τ_n = √n`, [`Depp.subsampling_tendsto_sqrt`](../../Uncertainty.lean#L198),
follow. DEPP does not use part (iii).

## The proofs

The proofs of (i), (ii) and (iv) are Politis and Romano's, step by step.

- **(2.4)**, which Politis and Romano quote, is proved by Hoeffding's argument for U-statistics
  ([`ProbabilityTheory.measureReal_uStat_sub_ge_le`](../../Basic/Probability/UStatistic.lean#L356)):
  `U_n(x)` is the average, over the permutations of the indices, of the mean of the kernel on
  `[n/b]` disjoint blocks; by the convexity of `exp` its moment generating function is at most the
  average of theirs, and each block mean is a mean of independent variables with values in
  `[0, 1]`, to which Hoeffding's lemma (Mathlib) applies. Every subset of size `b` is the image of a
  block under the same number of permutations, so the representation holds for kernels that are not
  symmetric. The version for `t < 0` applies it to the kernel of `−U_n(x)`.
- **(i).** `U_n(x) − J_b(x, P) → 0` in probability by (2.4) on both sides, since `[n/b] → ∞`
  ([`tendstoInMeasure_subsamplingCdfTheta_sub`](Theorem2_1.lean#L211)), and `J_b(x, P) → J(x, P)` at
  continuity points by Assumption A and the portmanteau theorem. "Replacing `θ(P)` by `T_n` is
  permissible because `τ_b(T_n − θ(P))` is of order `τ_b/τ_n → 0`": `τ_n(T_n − θ(P))` is tight,
  through the tails of `J(·, P)` at continuity points, so the event `E_n = {τ_b|θ(P) − T_n| ≤ ε}`
  has probability tending to one ([`tendstoInMeasure_normalized_error`](Theorem2_1.lean#L234)). On
  `E_n`, `U_n(x − ε) ≤ L_n(x) ≤ U_n(x + ε)`
  ([`subsamplingCdfTheta_le_subsamplingCdf_le`](Theorem2_1.lean#L132)), and `ε` is taken small with
  `x ± ε` continuity points of `J(·, P)` ([`exists_continuousAt_cdf_sub_add`](Theorem2_1.lean#L158)).
- **(ii).** Given a subsequence, a further subsequence along which `L_n(r) → J(r, P)` almost surely
  for all rationals `r` at once ([`MeasureTheory.exists_strictMono_forall_tendsto_ae`](../../Basic/Probability/ConvergenceInMeasure.lean#L24):
  the `j`-th index makes the first `j` sequences `2^{-j}`-close to their limits outside a set of
  measure at most `2^{-j}`, and the Borel–Cantelli lemma does the rest). Monotonicity then gives the
  convergence at every point ("`L_{n_{k_j}}` tends weakly to `J(x, P)`"), and Pólya's theorem
  ([`tendsto_iSup_abs_sub_of_tendsto`](../../Basic/Probability/CDF.lean#L77), `pr1994:polya`) makes it
  uniform; applied to `J_n(·, P) → J(·, P)`, it replaces `J(x, P)` by `J_n(x, P)` in (2.2)
  ([`tendsto_iSup_abs_sub_samplingCdf`](Theorem2_1.lean#L296)). The criterion "every subsequence has
  a further subsequence converging almost surely" gives the convergence in probability (Mathlib's
  `exists_seq_tendstoInMeasure_atTop_iff`); it needs the supremum in (2.2) to be measurable, which it
  is, as the supremum over the rationals of right-continuous functions.
- **(iv).** "Follow the same argument, using the added assumptions and the Borel–Centelli [sic]
  lemma on the inequality (2.4)": the summability makes `Σ_n Prob_P{|U_n(y) − J_b(y, P)| ≥ t}`
  finite, so that `U_n(y) → J(y, P)` almost surely at continuity points `y`
  ([`ae_tendsto_subsamplingCdfTheta_sub`](Theorem2_1.lean#L336)); with `τ_b(T_n − θ(P)) → 0` almost
  surely, `E_n` holds from some `n` on, and the sandwich of (i) at the countably many points
  `x ± δ_k` gives `L_n(x) → J(x, P)` almost surely. For (ii), the convergence at all rationals and
  Pólya's theorem.

The general mathematics is in [`Depp/Basic/Probability/`](../../Basic/Probability):
Hoeffding's inequality for U-statistics, the convergence of distribution functions under weak
convergence with Pólya's theorem, and the common almost surely convergent subsequence.
