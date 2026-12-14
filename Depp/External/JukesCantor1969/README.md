# Jukes, Cantor 1969

T. H. Jukes, C. R. Cantor, *Evolution of protein molecules*, in H. N. Munro (ed.), Mammalian
Protein Metabolism III, Academic Press (1969) 21–132,
[doi:10.1016/B978-1-4832-3211-9.50009-7](https://doi.org/10.1016/B978-1-4832-3211-9.50009-7).

## The statements

- The model (p. 99): "all single base changes are equally probable". [`Model.lean`](Model.lean) builds it on a
  rooted tree: a uniform state at the root and, along a branch of length `t` (in expected changes
  per site), the transition probabilities `jcProb t`, independently on the branches.
- [`External.JukesCantor1969.pathLength_eq_log`](Consistency.lean#L103) (`jukes1969:mu`, p. 100): "the mean number of base
  differences at a single position on the mRNA, μ, is related to the observed fraction of residues
  with single base differences, p, by the expression μ = 3/4 ln (3/(3 − 4p))", with `μ` the length of
  the path between two taxa and `p` the probability that their states at a site differ.
- [`External.JukesCantor1969.jcDistance_tendsto`](Consistency.lean#L129): for sequences of independent sites, almost surely,
  the Jukes–Cantor distance `−3/4 ln(1 − 4/3 p_L)` of the proportion `p_L` of the first `L` sites at
  which two sequences differ converges to the length of the path between them, for every pair of
  taxa. [`jcDistance_eq`](Consistency.lean#L112) gives the distance in the source's form.

## How the paper uses it

DEPP, p. 19: "These distances can converge to additivity if computed under the correct statistical
model. For example, under the Jukes and Cantor (1969) (JC) model, 3/4 ln(1 − 4/3 h) asymptotically
converges to additivity where h is the hamming distance between sequences." This is
[`Depp.jc_consistency`](../../Background.lean#L189), from [`jcDistance_tendsto`](Consistency.lean#L129) and the bridge
[`Depp.pathLength_eq_rootedMetric`](../../Background.lean#L168) to the distances of the tree.

## The proofs

Jukes and Cantor give the relation without a proof ("It can be shown"). It is proved here through
the replacement form of the model: along a branch of length `t` the state is replaced, with
probability `1 − e^{-4t/3}`, by a uniform state ([`jcProb_eq`](Model.lean#L53)). The state of a taxon is then the
uniform state of the lowest replaced branch above it, or of the root, and these states have the law
of the model ([`sum_inputProb_states_eq`](Model.lean#L425)). Two taxa can differ only if a branch between them is
replaced, and then they differ with probability `3/4`; so they differ with probability
`3/4 (1 − e^{-4μ/3})` ([`sum_inputProb_pattern_ne`](Model.lean#L320)), which is the relation. The convergence is the
strong law of large numbers (Mathlib's `ProbabilityTheory.strong_law_ae`) applied to the indicators
of a difference, with the continuity of the logarithm.
