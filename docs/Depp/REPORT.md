# Audit of the paper and the formalization

Paper: Y. Jiang, M. Balaban, Q. Zhu, S. Mirarab, *DEPP: Deep Learning Enables Extending Species
Trees using Single Genes*, Systematic Biology 72(1) (2023) 17–34,
[doi:10.1093/sysbio/syac031](https://doi.org/10.1093/sysbio/syac031) (Advance Access 29 April
2022). The paper has no TeX source: quotations and page numbers are those of the published PDF. The
paper has no numbered results; its mathematical claims are statements in running text, each given a
label here ([`docs/Depp/paper_routes.tsv`](paper_routes.tsv)), which the Lean docstrings name. Layer and Rhodes (2017)
is cited with the numbering of its published version (Definition 1, Lemma 1, Theorems 1 and 2).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved. Section 9 lists what the paper says
  that is not a mathematical claim.
- The results of other works that the claims rest on are proved (Section 2):
  - Layer and Rhodes' embedding, their Lemma 1 and Theorem 1, by their arguments, and their
    Theorem 2 with the remark after it, from the formalization of their paper in lean4-layer2017;
  - the uniqueness of the tree of an additive matrix, from the library `Phylogenetics`;
  - the Jukes–Cantor model on a rooted tree, the relation of Jukes and Cantor between the length of
    a path and the probability of a difference, and the convergence of the Jukes–Cantor distance,
    by the strong law of large numbers of Mathlib;
  - Theorem 2.2.1 of Politis, Romano and Wolf (1999), from its first publication, Theorem 2.1 of
    Politis and Romano (1994), whose parts (i), (ii) and (iv) and inequality (2.4) are proved by
    their arguments;
  - the central limit theorem, from Mathlib.
- `lake build` succeeds; the only `sorry`s are in the Challenge, by design; there is no `axiom`.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Depp/Challenge.lean`](../../palomar/Depp/Challenge.lean), states the main claims in Mathlib's vocabulary;
  Comparator accepts the Solution, under the Lean and nanoda kernels.
- Some claims are formalized together with what makes them precise: the uniqueness of the tree of an
  additive matrix holds for the unrooted tree (E2), DEPP's subsample size `m` is the number of sites
  kept (E6), and the value 17 of the HGT sum is attained only on six taxa (E7).
- The paper gives no proofs. The cited results are proved by the arguments that Section 2 names;
  Section 7 lists where these differ from their sources' own.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E7: the HGT sum is at least 17 branches, but no balanced tree attains 17: on six taxa only a caterpillar does, and the paper's trees give at least 18. E8: the Discussion says Layer and Rhodes do not state that `n − 1` dimensions are necessary; their Theorem 2, with the remark after it, does. |
| Imprecisions | E2: "it matches a unique tree" holds for the unrooted tree with positive edge lengths, not for the rooted `T` of the paper. E5: an LR embedding has a coordinate for each edge, not `n − 1`; inserting a leaf divides one coordinate and adds one. |
| Inconsistencies | E6: `m` sites are said to be masked, while the theorem and the factor `√(m/n)` that motivate `m` make it the number of sites kept. |
| Citations | E2: Buneman's note of 1974 does not state the uniqueness for which it is cited. E3: the result credited to de Vienne et al. (2012) is in their 2011 paper. |
| Misprints | E1: the Jukes–Cantor distance is printed without its minus sign, and with `h` called the Hamming distance where the proportion of differing sites is meant. E4: Eq. (1) weights the diagonal pairs by `1/0`. E9: minor slips. |
| Missing hypotheses | Section 4: binary trees for the bound 17; positive branch lengths for the `n − 1` dimensions and for the uniqueness of the tree. |
| Redundant hypotheses | None in the paper's claims (Section 5). |
| Use of cited results | Layer and Rhodes: used correctly on p. 20, misdescribed on p. 31 (E8). Buneman: cited for what the note does not state (E2). Jukes and Cantor: misprinted (E1). Politis et al.: the subsample size satisfies the theorem's conditions only if `m` is the number of sites kept (E6); the paper says it has no proof of the theorem's assumption for its estimator. |
| Errors of the cited sources | Theorem 2.1(iii) of Politis and Romano (1994) is false as printed (Section 2). DEPP does not use it. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The square root embedding, Definition 1 | p. 20, for the insertion of a leaf (beyond the statement: the construction) | Layer, Rhodes 2017 | [`External.LayerRhodes2017.sqrtEmbedding`](../../Depp/External/LayerRhodes2017/Embedding.lean#L68), [`External.LayerRhodes2017.sqrtCoord`](../../Depp/External/LayerRhodes2017/Embedding.lean#L63) | the source's construction, for the taxa, with a taxon as base node |
| Lemma 1 | through Theorem 1 | Layer, Rhodes 2017 | [`External.LayerRhodes2017.lemma1`](../../Depp/External/LayerRhodes2017/Embedding.lean#L81), [`External.LayerRhodes2017.lemma1_ne_zero`](../../Depp/External/LayerRhodes2017/Embedding.lean#L92) | the source's |
| Theorem 1, last claim | through the configuration | Layer, Rhodes 2017 | [`External.LayerRhodes2017.theorem1`](../../Depp/External/LayerRhodes2017/Embedding.lean#L162) | the source's (Lemma 1 and Pythagoras) |
| Configuration in `ℝ^(n-1)` (end of Section 2) | p. 20, "there exists a collection of points … in the R^{n−1}" | de Vienne, Aguileta, Ollier 2011; Layer, Rhodes 2017 | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L171) | Layer and Rhodes': the affine span of `n` points has dimension at most `n − 1` |
| Theorem 2 | p. 20, "requires n−1 dimensions"; p. 31 | Layer, Rhodes 2017 | [`External.LayerRhodes2017.theorem2`](../../Depp/External/LayerRhodes2017/Embedding.lean#L399), [`External.LayerRhodes2017.theorem2_affineIndependent`](../../Depp/External/LayerRhodes2017/Embedding.lean#L377) | from lean4-layer2017's Theorem 2 for the nodes of a tree, [`Layer2017.theorem2_affineIndependent`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Features.lean#L148) (the source's induction), on the tree of the split family as a graph ([`External.LayerRhodes2017.sqrtEmbedding_eq`](../../Depp/External/LayerRhodes2017/Embedding.lean#L321)) |
| The remark after Theorem 2 | p. 20, p. 31 | Layer, Rhodes 2017 | [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L415) | from lean4-layer2017's [`Layer2017.card_le_of_configuration`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Features.lean#L240), on the same tree, whose distances between the taxa are the tree metric ([`External.LayerRhodes2017.treeDist_label`](../../Depp/External/LayerRhodes2017/Embedding.lean#L356)) |
| The four-point condition; Theorem 2 of the note | p. 19, where the note is cited for the uniqueness of the tree, which it does not state (E2) | Buneman 1974 | [`External.Buneman1974.four_point`](../../Depp/External/Buneman1974/FourPoint.lean#L36), [`External.Buneman1974.theorem2`](../../Depp/External/Buneman1974/FourPoint.lean#L42) | the library `Phylogenetics`; its proof of Theorem 2 joins neighbours instead of following Buneman's induction (Section 7) |
| The Jukes–Cantor model (p. 99), on a rooted tree | p. 19 | Jukes, Cantor 1969 | [`External.JukesCantor1969.siteLaw`](../../Depp/External/JukesCantor1969/Consistency.lean#L46), [`External.JukesCantor1969.jcProb`](../../Depp/External/JukesCantor1969/Model.lean#L47) | the model built from independent replacements along the branches, with the law of the model ([`External.JukesCantor1969.sum_inputProb_states_eq`](../../Depp/External/JukesCantor1969/Model.lean#L425)) |
| "μ = 3/4 ln (3/(3 − 4p))" (p. 100) | p. 19 | Jukes, Cantor 1969 | [`External.JukesCantor1969.pathLength_eq_log`](../../Depp/External/JukesCantor1969/Consistency.lean#L103) | stated by Jukes and Cantor without proof; two taxa differ only if a branch between them is replaced, and then with probability `3/4` ([`External.JukesCantor1969.sum_inputProb_pattern_ne`](../../Depp/External/JukesCantor1969/Model.lean#L320)) |
| The convergence of the Jukes–Cantor distance | p. 19 | Jukes, Cantor 1969; the strong law of large numbers | [`External.JukesCantor1969.jcDistance_tendsto`](../../Depp/External/JukesCantor1969/Consistency.lean#L129) | Mathlib's strong law, applied to the indicators of a difference, and the continuity of the logarithm |
| Assumption 2.2.1 for a sample mean, with `τ_n = √n` | p. 22 | Politis, Romano, Wolf 1999; the central limit theorem | [`External.PolitisRomanoWolf1999.assumption2_2_1_sampleMean`](../../Depp/External/PolitisRomanoWolf1999/Rate.lean#L42) | Mathlib's central limit theorem |
| Theorem 2.2.1 | p. 22 | Politis, Romano, Wolf 1999, stated from Politis, Romano 1994, Theorem 2.1(i), (ii) | [`External.PolitisRomanoWolf1999.theorem2_2_1_i`](../../Depp/External/PolitisRomanoWolf1999/Subsampling.lean#L58), [`External.PolitisRomanoWolf1999.theorem2_2_1_ii`](../../Depp/External/PolitisRomanoWolf1999/Subsampling.lean#L74) | Politis and Romano's Theorem 2.1(i) and (ii), through [`External.PolitisRomanoWolf1999.assumption2_2_1_iff_assumptionA`](../../Depp/External/PolitisRomanoWolf1999/Subsampling.lean#L34) |
| Inequality (2.4) | through Theorem 2.1 | Politis, Romano 1994, quoting Hoeffding | [`External.PolitisRomano1994.equation2_4`](../../Depp/External/PolitisRomano1994/Subsampling.lean#L166), [`External.PolitisRomano1994.equation2_4_neg`](../../Depp/External/PolitisRomano1994/Subsampling.lean#L180) | Hoeffding's argument for U-statistics ([`ProbabilityTheory.measureReal_uStat_sub_ge_le`](../../Depp/Basic/Probability/UStatistic.lean#L356), in [`Depp/Basic/`](../../Depp/Basic)) |
| Theorem 2.1(i), (ii) | through Theorem 2.2.1 | Politis, Romano 1994 | [`External.PolitisRomano1994.theorem2_1_i`](../../Depp/External/PolitisRomano1994/Theorem2_1.lean#L374), [`External.PolitisRomano1994.theorem2_1_ii`](../../Depp/External/PolitisRomano1994/Theorem2_1.lean#L424) | the source's, step by step, with Pólya's theorem ([`tendsto_iSup_abs_sub_of_tendsto`](../../Depp/Basic/Probability/CDF.lean#L77), in [`Depp/Basic/`](../../Depp/Basic)) |
| Theorem 2.1(iv) | not used | Politis, Romano 1994 | [`External.PolitisRomano1994.theorem2_1_iv_i`](../../Depp/External/PolitisRomano1994/Theorem2_1.lean#L479), [`External.PolitisRomano1994.theorem2_1_iv_ii`](../../Depp/External/PolitisRomano1994/Theorem2_1.lean#L526) | the source's: the Borel–Cantelli lemma on (2.4) |
| Theorem 2.1(iii) | not used | Politis, Romano 1994 | [`External.PolitisRomano1994.not_theorem2_1_iii`](../../Depp/External/PolitisRomano1994/Coverage.lean#L519) | false as printed: a counterexample (below) |

Layer and Rhodes (2017) is a paper of the collection's catalogs (`layer2017`), formalized in
lean4-layer2017, which this repository requires. Its theorems are stated for a tree given as a
graph, and for all its nodes. Theorem 2 and the remark after it are proved from them, on the tree
of the split family as a graph ([`Depp/External/LayerRhodes2017/README.md`](../../Depp/External/LayerRhodes2017/README.md)). Lemma 1, Theorem 1 and the
configuration in `ℝ^(n-1)` are stated here for any family of sides closed under complement with
nonnegative lengths, which need not be a tree, and are proved by Layer and Rhodes' arguments.

The uniqueness of the unrooted tree of a tree metric with positive edge lengths, for which DEPP
cites Buneman (1974), is the library's [`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Metric.lean#L386), which the
library attributes to Buneman (1971) and proves by his argument on quartets; [`Depp.additive_unique`](../../Depp/Background.lean#L127)
uses it directly.

The book of Politis, Romano and Wolf (1999) is not available here. Its Theorem 2.2.1 is stated from
the theorem's first publication, Theorem 2.1 of D. N. Politis, J. P. Romano, *Large sample confidence
regions based on subsamples under minimal assumptions*, Ann. Statist. 22(4) (1994) 2031–2050, parts
(i) and (ii), which give the convergence of the subsampling distribution that DEPP cites; the book's
own statement is not compared. Jukes and Cantor (1969) is a paper of the collection's catalogs
(`jukes1969`), and this repository formalizes the part of it that DEPP uses.

### Errors of the cited sources

**Politis and Romano (1994), Theorem 2.1(iii)** (p. 2034): "Let `c_n(1 − α) = inf{x : L_n(x) ≥ 1 −
α}`. Correspondingly, define `c(1 − α, P) = inf{x : J(x, P) ≥ 1 − α}`. If `J(·, P)` is continuous at
`c(1 − α, P)`, then (2.3) `Prob_P{τ_n[T_n − θ(P)] ≤ c_n(1 − α)} → 1 − α`". This is false as printed,
even for a symmetric statistic and positive `τ_n`: [`External.PolitisRomano1994.not_theorem2_1_iii`](../../Depp/External/PolitisRomano1994/Coverage.lean#L519)
refutes [`External.PolitisRomano1994.Theorem2_1_iii`](../../Depp/External/PolitisRomano1994/Coverage.lean#L44), the statement (2.3) under all the hypotheses of
the theorem. In the counterexample, with `α = 1/2`, the observations are uniform on `[0, 1]`,
`θ(P) = 0`, `τ_n = n` and `b = ⌊n^{1/4}⌋`; the limit law puts the mass `1/2` at `0` and is uniform with
mass `1/2` on `[−3/2, −1]`. Then `c(1/2, P) = −1` is a continuity point, but `J(x, P) = 1/2` on
`[−1, 0)` and jumps at `0`, and with probability tending to one `τ_n T_n ≤ c_n(1/2)`, so that the
probability in (2.3) tends to `1`. Politis and Romano prove (iii) by reference to Theorem 1 of Beran
(1984). The README of [`Depp/External/PolitisRomano1994/`](../../Depp/External/PolitisRomano1994) discusses when (iii) holds; these corrected
statements are not formalized. DEPP uses the convergence of the subsampling distribution, parts (i)
and (ii), and not the coverage of part (iii).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The distances of a rooted tree are those of its unrooted tree | throughout | [`Depp.rootedMetric_eq_treeMetric`](../../Depp/Trees/Rooted.lean#L78) |
| `n` points of a Euclidean space have a congruent copy in `ℝ^(n-1)` | p. 20 | [`exists_euclideanSpace_fin_dist_eq`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Basic/Analysis/InnerProductSpace/Configuration.lean#L48) (lean4-layer2017) |
| Families with the same distances are affinely independent together | p. 20 | [`AffineIndependent.of_forall_dist_eq`](https://github.com/formal-phylogenetics/lean4-layer2017/blob/4cdbc4f434cc54c76e59f761119312449780a806/Layer2017/Basic/Analysis/InnerProductSpace/Configuration.lean#L101) (lean4-layer2017) |
| A resolved quartet tree is one of three on four taxa | p. 19 | [`Phylogenetics.card_treesOn`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Splits.lean#L373) |
| The strong law of large numbers | p. 19, "asymptotically converges" | Mathlib's `ProbabilityTheory.strong_law_ae` |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| de Vienne et al. (2012) | p. 20, twice | The reference is to the wrong paper (E3); the result itself is correct. |
| Layer, Rhodes 2017 | p. 20 | Correct: their configuration lies in `ℝ^(n-1)`, and their Theorem 2 makes `n − 1` necessary. The description of their embedding is imprecise (E5). |
| Layer, Rhodes 2017 | p. 31 | Misdescribed (E8). |
| Buneman 1974 | p. 19 | The note does not state the uniqueness for which it is cited (E2). The uniqueness holds for unrooted trees with positive edge lengths, not for the rooted tree of the paper. |
| Jukes, Cantor 1969 | p. 19 | Misprinted (E1). With the minus sign and the proportion of differing sites, the claim holds ([`Depp.jc_consistency`](../../Depp/Background.lean#L189)). |
| Politis, Romano, Wolf 1999, Assumption 2.2.1 and Theorem 2.2.1 | p. 22 | The theorem holds in the form of its first publication (the book itself is not available here). The choice `m = n / log^{0.1}(n)` meets its conditions `b → ∞`, `b/n → 0` only if `m` is the size of the subsample (E6). The paper says it has no proof that its estimator satisfies Assumption 2.2.1. |
| Central limit theorem | p. 22 | Correct for means of independent, identically distributed variables with finite variance, which is how it is formalized (Section 6). |

The other citations give context and are used in no claim: the methods compared (EPA-ng, APPLES and
APPLES-II, INSTRAL), the subsampling procedure of Rachtman et al. that DEPP adapts, the software, the
data sets, the neural network components, and the literature of the introduction and the
discussion.

## 3. Errors and gaps in the paper

### E1. Jukes–Cantor distance, p. 19

"These distances can converge to additivity if computed under the correct statistical model. For
example, under the Jukes and Cantor (1969) (JC) model, 3/4 ln(1 − 4/3 h) [sic] asymptotically
converges to additivity where h is the hamming distance between sequences." The JC distance is
`−3/4 ln(1 − 4/3 p)`, with `p` the proportion of sites at which the sequences differ. The sentence
mixes two readings of `h`. With `h` a proportion, as the formula needs, the printed expression is at
most `0` for `h < 3/4` and converges to minus the tree distance: only the sign is missing. With `h`
the Hamming distance, a count, as the sentence defines it, the expression is undefined as soon as
the sequences differ at a site: at `h ≥ 1`, `1 − 4/3 h < 0`. With the sign and the proportion, the
claim holds: for sequences of independent sites that evolve under the JC model on a rooted tree with
positive branch lengths, the JC distances converge almost surely to the distances of the tree, which
are additive ([`Depp.jc_consistency`](../../Depp/Background.lean#L189), from
[`External.JukesCantor1969.jcDistance_tendsto`](../../Depp/External/JukesCantor1969/Consistency.lean#L129)).

### E2. "it matches a unique tree" (Buneman 1974), p. 19

"Let T denote a rooted phylogenetic tree … A distance matrix may or may not be equal to that of some
tree, but when it does match a tree, it matches a unique tree and is called additive (Buneman
1974)." The distances determine the unrooted tree, when its edge lengths are positive
([`Depp.additive_unique`](../../Depp/Background.lean#L127)), not the rooted one: `((0,1),2)` with all branches of length 1 and
`(0,(1,2))` with branches of lengths ½, ½, 1 and 2 above `0`, `12`, `1` and `2` both give
`d(0,1) = 2`, `d(0,2) = d(1,2) = 3` ([`Depp.rooted_not_unique`](../../Depp/Background.lean#L153)). The root can sit anywhere on the
unrooted tree. Nothing in the paper depends on the root, so its results are unaffected; the sentence
is imprecise, and correct for the unrooted tree.

The citation: Buneman's note, *A note on the metric properties of trees*, J. Combin. Theory Ser. B
17 (1974) 48–50, states that the distances of a tree satisfy the four-point condition and proves, in
its Theorem 2, that a metric satisfying it is the metric of a tree. It does not state that the tree
is unique. The uniqueness is the library's
[`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Metric.lean#L386),
which the library attributes to Buneman (1971), and the formalization states what the note proves
([`External.Buneman1974.four_point`](../../Depp/External/Buneman1974/FourPoint.lean#L36),
[`External.Buneman1974.theorem2`](../../Depp/External/Buneman1974/FourPoint.lean#L42)).

### E3. The credit for the square root embedding, p. 20

"As de Vienne et al. (2012) showed and Layer and Rhodes (2017) elaborated, for any tree T, there
exists a collection of points …", and again: "The square root is to match the theory by de Vienne et
al. (2012) and Layer and Rhodes (2017)." The reference list's de Vienne et al. 2012 is *Phylo-MCOA*
(Mol. Biol. Evol. 29:1587–1598), which uses the square root transformation and cites for it D. M. de
Vienne, G. Aguileta, S. Ollier, *Euclidean nature of phylogenetic distance matrices*, Syst. Biol. 60
(2011) 826–832 ("taking their square root does not affect the results (de Vienne et al. 2011)"). The
result is in the 2011 paper. Layer and Rhodes call its argument incomplete, in their introduction,
and explain the gap in their footnote 1: the doubly centered matrix of the distances was identified
with the covariance matrix of a diffusion on the tree, while the correct relation, through a double
centering of that covariance matrix, was not established. They then give a complete argument, which
the formalization follows. H-DEPP (Jiang, Tabaghi, Mirarab 2022) repeats the attribution to
Phylo-MCOA.

### E4. The weights of Eq. (1), p. 20

Eq. (1) sums `(1/d_ij)(‖Φ(s_i) − Φ(s_j)‖₂ − √d_ij)²` over all `i, j`, and `d_ii = 0`. The sum is
meant over `i ≠ j`. The diagonal terms are `0 × (1/0)`; in Lean `1/0 = 0`, which gives the intended
sum ([`DeppChallenge.weightedLoss`](../../palomar/Depp/Challenge.lean#L107)).

### E5. Inserting a leaf in an LR embedding, p. 20

"In LR embeddings, adding a leaf would require simply dividing one of the n−1 dimensions into two
dimensions, leaving the rest of the embeddings intact." Layer and Rhodes' embedding has one
coordinate for each edge of the tree (`2n − 3` on an unrooted binary tree with `n` taxa), not
`n − 1`; the `n − 1` dimensions are those of the affine span of the taxa, which carry no edge
labels. Inserting a leaf on an edge `e` divides `e` into two edges and adds a pendant edge: the
old taxa's coordinate on `e` becomes a pair, the old coordinate times a fixed unit vector of the
plane of the two halves, their other coordinates are unchanged, and their coordinate on the new
pendant edge is `0`. So the substance of the remark, that the rest of the embedding is intact,
holds, with one dimension divided into two and one more added ([`Depp.lr_insertion`](../../Depp/Embedding/Insertion.lean#L601)). The remark is
imprecise, not wrong.

### E6. The subsample size, pp. 21–22

"For each query, we randomly select m sites and mask them as gaps", with `m = n/log^{0.1}(n)`, the
correction `D̃_i = √(m/n)(D̂_i − D̄) + D`, and the motivation that "the distribution of
τ_b(θ̂_b − θ_n) [sic: θ̂_n] converges to that of τ_n(θ̂_n − θ) as n → ∞ as long as b → ∞ and
b/n → 0 (see Theorem 2.2.1 in Politis et al. 1999)". In that theorem `b` is the size of the
subsample, and the factor `τ_b/τ_n = √(b/n)` is that of `b`. With `m` sites masked, the subsamples
have `n − m` sites and `(n − m)/n = 1 − log^{−0.1}(n) → 1`, against `b/n → 0`, and the factor
would be `√((n − m)/n)`. With `m` the number of sites kept, the choice satisfies the theorem's
conditions ([`Depp.subsampleSize_tendsto_atTop`](../../Depp/Uncertainty.lean#L46), [`Depp.subsampleSize_div_tendsto_zero`](../../Depp/Uncertainty.lean#L67)), the factor
is `√(m/n)` ([`Depp.subsampleCorrection_eq`](../../Depp/Uncertainty.lean#L84)), and the theorem gives the convergence of the subsampling
distribution under Assumption 2.2.1 with `τ_n = √n` ([`Depp.subsampling_tendsto_sqrt`](../../Depp/Uncertainty.lean#L198)). The
formalization reads `m` so. The released code of DEPP (github.com/yueyujiang/DEPP) has no
subsampling routine that settles the question.

Whether the results still hold: under the printed reading the cited theorem does not apply, and
under the other it applies only to an estimator that satisfies Assumption 2.2.1, which the paper
says it cannot prove for its own. The paper evaluates its support values empirically, so its
experimental results do not depend on the reading of `m`.

### E7. The value 17 and the "balanced" topology, p. 23

"For the five nearest species in the gene tree to the query q (denote them by N5), we compute the
sum of their path length (number of branches) to q in the species tree. Note that this sum can never
be less than 17, which is the value obtained if N5 are the five closest leaves to q in the species
tree and the topology is identical and balanced."

The bound holds, for binary species trees, whether the branches are counted in the rooted tree or in
its unrooted tree, and for any five taxa other than `q` ([`Depp.hgt_sum_ge_seventeen`](../../Depp/Evaluation/HGT.lean#L91),
[`Depp.hgt_sum_ge_seventeen_unrooted`](../../Depp/Evaluation/HGT.lean#L98)). Seen from `q`, the other taxa of an unrooted binary tree, at
`e_i` edges, satisfy Kraft's equality `Σ_i 2^{−e_i} = ½`, and `2^{−e} ≥ (5 − e)/16` for every
natural `e`, with equality at `e = 3, 4`; so five taxa have `Σ e_i ≥ 17`, with equality only when
their weights exhaust the sum, that is, when the tree has exactly six taxa and the distances are
`3, 3, 3, 4, 4`. The tree attaining it, with the internal splits `12|0345`, `345|012`, `45|0123`, is a
caterpillar. On a rooted binary tree the taxa across the root from `q` carry half their weight, the
sum of the weights is less than `½`, and the sum of five distances is at least 18; on an unrooted
binary tree with seven taxa or more, a sixth taxon takes some of the weight, with the same
conclusion ([`Depp.hgt_sum_ge_eighteen`](../../Depp/Evaluation/HGT.lean#L117), [`Depp.hgt_sum_ge_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L124)). Both bounds are
attained ([`Depp.hgt_sum_eq_seventeen`](../../Depp/Evaluation/HGT.lean#L106), [`Depp.hgt_sum_eq_eighteen`](../../Depp/Evaluation/HGT.lean#L148),
[`Depp.hgt_sum_eq_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L157)).

No balanced tree attains 17. On six taxa, the balanced tree with three cherries gives
`2 + 4 + 4 + 4 + 4 = 18`. On the paper's species trees (200 taxa or more), a balanced neighbourhood
of `q` puts its five closest taxa at `2, 4, 4, 6, 6` branches, which sum to 22. Counting the internal
nodes on the paths instead of the branches lowers each term by one: the balanced value becomes
`1 + 3 + 3 + 5 + 5 = 17`, but the bound then fails, since the minimum is 13 on rooted trees and 12 on
unrooted ones. So the sentence is wrong under either count; under the count of branches that the
paper names, the bound 17 holds.

On the paper's species trees (rooted, with 200 or more taxa), the HGT level `(−17 + Σ e_{q,i})/5`
is therefore at least `1/5` ([`Depp.one_fifth_le_hgtLevel`](../../Depp/Evaluation/HGT.lean#L181)), and the value `0` that "means the query
is placed in a similar context" is never attained. The measure is shifted by a constant, so its use
for ranking queries is unaffected.

### E8. "LR embedding … does not state that n−1 dimensions are necessary", p. 31

"Note that LR embedding states that n−1 dimensions are sufficient, but it does not state that n−1
dimensions are necessary." Layer and Rhodes' Theorem 2 states that for any set `L` of `n` nodes,
"Ψ(L) spans an affine space of dimension exactly n−1", after the sentence "the following theorem
shows that embedded taxa always span spaces of the maximum dimension possible", and the remark after
it that "any other point configuration of n points with the same pairwise distances can be obtained
from it by a unique Euclidean isometry of R^{n−1}". So they do state it, for trees with positive edge
lengths: no configuration of the taxa in fewer than `n − 1` dimensions has distances `√d_ij`
([`Depp.lr_necessity`](../../Depp/Discussion.lean#L34)). The paper says as much on p. 20 ("The Layer and Rhodes (2017) (LR)
formulation requires n−1 dimensions").

Whether the results still hold: no result of the paper depends on this remark. Its practical point,
that far fewer dimensions suffice in practice, is about approximate embeddings, on which Layer and
Rhodes say nothing.

### E9. Minor slips

- p. 31: "with 200 species, we have (200 choose 2) = 19,900 observed pairwise distances for
  training": the arithmetic is right ([`Depp.pairs_200`](../../Depp/Discussion.lean#L28)). The data set has 200 ingroup species
  (p. 22), and with the 10 queries removed its reference trees have 190 taxa, or 191 with an
  outgroup, which gives 17,955 or 18,145 pairs. An imprecision at most.
- pp. 21–22: `n` is the length of the sequences in *Uncertainty calculation*, and the number of taxa
  elsewhere.
- p. 23: "we removed 5% of species (10 and 500 for simulations with 200 and 10,000 backbone taxon
  [sic] and ≈ 445 for real data)": 5% of the 10,575 species of the Web of Life tree is about 529,
  and the paper does not say how ≈ 445 relates to it.
- Fig. 2e: the caption measures HGT by `Σ_{i∈N5} e_{q,i}`, the text by `(−17 + Σ_{i∈N5} e_{q,i})/5`,
  and the caption writes `e_{q,n}` for `e_{q,i}`.
- p. 22: "by central theorem limit [sic], for any estimator that can be described as the sum of
  independent random variables, τ_n = √n is the correct choice": the theorem needs the sum
  normalized (a mean), with a finite variance and identical distributions or a Lindeberg condition
  (Section 6).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 23, the bound 17 | The species tree is binary | A star tree: every taxon at 2 branches from `q`, sum `10` | [`IsBinaryHierarchy`](../../palomar/Depp/Challenge.lean#L70), [`IsBinaryTree`](../../palomar/Depp/Challenge.lean#L85) |
| p. 20, "requires n−1 dimensions" | Positive branch lengths (Layer and Rhodes assume them) | Two taxa on a cherry with pendant edges of length `0` are at distance `0`: the `n` taxa embed in `n − 2` dimensions | `0 < ℓ C` for every branch |
| p. 19, "it matches a unique tree" | Positive branch lengths | On four taxa, the resolved quartet tree `01\|23` with an internal edge of length `0` has the matrix of the star tree with the same pendant lengths, and of the other two resolutions | [`Depp.IsAdditive`](../../Depp/Background.lean#L52) and [`Depp.additive_unique`](../../Depp/Background.lean#L127) ask for positive edge lengths |

## 5. Redundant hypotheses

The paper's claims have no formal hypotheses beyond the readings of Section 6, and none of these is
unused. The formalization's uniqueness of the tree of an additive matrix holds on any number of taxa
([`Depp.additive_unique`](../../Depp/Background.lean#L127)), while the library theorem it uses asks for two taxa or more: on fewer, the
unrooted trees are empty. Of the cited results, Theorem 2.1(iv) of Politis and Romano uses, of the
hypotheses of their theorem, Assumption A and `b → ∞` only; its Lean statements drop `τ_b/τ_n → 0`,
`b/n → 0` and `τ_n ≠ 0`.

## 6. How the formalization reads the paper

- **Trees.** The paper's rooted tree `T` is a hierarchy of clusters of `Phylogenetics`, with the
  length `ℓ C` of the branch above each cluster `C ≠ X`, and `d_ij` is `rootedMetric H ℓ i j`, the
  total length of the branches above the clusters containing exactly one of `i`, `j`. Unrooted trees
  are split families, with [`Phylogenetics.treeMetric`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Metric.lean#L40), and [`Depp.rootedMetric_eq_treeMetric`](../../Depp/Trees/Rooted.lean#L78) bridges
  the two. Additive matrices are those of unrooted trees with positive edge lengths, or equivalently
  of rooted trees with positive branch lengths ([`Depp.isAdditive_iff_rooted`](../../Depp/Background.lean#L57)).
- **The Jukes–Cantor model** (p. 19). The sites are independent and identically distributed, each
  with the law of the JC model on the rooted tree `T`, with branch lengths in expected substitutions
  per site ([`External.JukesCantor1969.siteLaw`](../../Depp/External/JukesCantor1969/Consistency.lean#L46)); `h` is the proportion of the first `L` sites at
  which two sequences differ ([`External.JukesCantor1969.pDistance`](../../Depp/External/JukesCantor1969/Consistency.lean#L50)); "converges to additivity" is
  read as: almost surely, for every pair of taxa, the JC distance converges to `d_ij` as `L → ∞`,
  and the matrix `(d_ij)` is additive ([`Depp.jc_consistency`](../../Depp/Background.lean#L189)).
- **The embedding.** `Φ` maps the sequences, of any type `α`, to `EuclideanSpace ℝ (Fin k)`; the
  sequence of taxon `i` is `s i`.
- **"If sequences are a function of the tree"** (p. 20) is read as: the tree distances are a function
  of the sequences, equivalently taxa with the same sequence are at distance `0`
  ([`Depp.distances_function_of_sequences_iff`](../../Depp/Embedding/Existence.lean#L100)). This is exactly the condition for an embedding of the
  sequences that matches the tree ([`Depp.exists_sequence_embedding_iff`](../../Depp/Embedding/Existence.lean#L73)). The literal reading, that
  the sequences are determined by the tree, does not give such an embedding: two taxa far apart may
  share a sequence, as the paper itself notes on p. 26.
- **Loss.** Eq. (1) and the unweighted loss sum over all ordered pairs, with `1/0 = 0` (E4).
- **Layer and Rhodes.** Their results are formalized for the taxa, with a taxon as base node; they
  state them for all nodes. The insertion of a leaf is strictly inside an edge, dividing it into
  halves of positive lengths `a + b = w(e)`.
- **Default size.** `defaultEmbeddingSize n = 2^⌊½ log₂(100 n)⌋₊`, with the real logarithm in base 2
  and the floor of a nonnegative real; [`Depp.defaultEmbeddingSize_eq`](../../Depp/Embedding/Size.lean#L57) gives the same number with
  natural-number logarithm and division. The rule gives 128 for `164 ≤ n ≤ 655` and 512 for
  `2622 ≤ n ≤ 10485` taxa: 128 for the reference trees of the 200-taxon data set, and 512 for those
  of the 10,000-taxon data set and of the Web of Life data (10,575 species less ≈ 445 queries, or
  less 529), the sizes that the paper uses. For the full tree of 10,575 species the rule gives 1024
  ([`Depp.defaultEmbeddingSize_10575`](../../Depp/Embedding/Size.lean#L110)).
- **Subsampling.** `m = n/log^{0.1}(n)` is the number of sites kept (E6), with the natural logarithm
  (the paper names no base; the limits hold in any base). The estimator is a statistic of
  independent observations with a common law, and the subsampling distribution is taken over all
  the subsets of size `b` of the sample, as in Politis and Romano; DEPP draws `r = 200` of them. The
  variance claim, "The √(m/n) term adjusts for the increased variance of estimates obtained from
  fewer data points", is formalized for means of independent, identically distributed variables
  with finite variance: `√(m/n)` times the error of the mean of `m` of them has the variance of the
  error of the mean of `n` ([`Depp.variance_subsample_correction`](../../Depp/Uncertainty.lean#L108)).
- **The central limit theorem** (p. 22) is formalized for the mean of independent, identically
  distributed variables with finite variance, as Politis et al.'s Assumption 2.2.1 with `τ_n = √n`
  and a normal limit law ([`Depp.clt_rate`](../../Depp/Uncertainty.lean#L128)).
- **The HGT sum** (p. 23) is formalized for any five taxa other than `q`, counting branches in the
  rooted species tree ([`DeppChallenge.branchCount`](../../palomar/Depp/Challenge.lean#L96)) and in its unrooted tree
  ([`DeppChallenge.splitCount`](../../palomar/Depp/Challenge.lean#L101)).
- **MAG coverage** (p. 24): with `M ⊆ N` and nonnegative lengths and coverages, the coverage lies in
  `[0, 1]`.

## 7. Departures from the paper's proofs

The paper gives no proofs, so no formal proof departs from one of the paper's. Where the argument
that proves a cited result differs from its source's own:

| Result | The source's argument | The formalization's | Why |
| --- | --- | --- | --- |
| Buneman 1974, Theorem 2 | Buneman's induction, through the triple that maximizes `d(p,r) + d(q,r) − d(p,q)` | The library's, by joining neighbours ([`Phylogenetics.FourPoint.exists_tree_of_isFourPoint`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/FourPoint.lean#L802)) | A cited result may be proved by a theorem of a library; no claim of DEPP uses it |

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result uses only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
[`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound) ([`Depp.pairs_200`](../../Depp/Discussion.lean#L28) only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext)).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Three quartet topologies | [`Depp.three_quartet_topologies`](../../Depp/Introduction.lean#L24) | none |
| Not every matrix is additive | [`Depp.exists_not_isAdditive`](../../Depp/Background.lean#L117) | none |
| An additive matrix matches a unique tree | [`Depp.additive_unique`](../../Depp/Background.lean#L127) | none (the library's [`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Metric.lean#L386)) |
| The rooted tree is not unique | [`Depp.rooted_not_unique`](../../Depp/Background.lean#L153) | none |
| The JC distances converge to additivity | [`Depp.jc_consistency`](../../Depp/Background.lean#L189) | [`External.JukesCantor1969.pathLength_eq_log`](../../Depp/External/JukesCantor1969/Consistency.lean#L103) |
| The square root embedding | [`Depp.sqrt_embedding`](../../Depp/Embedding/Existence.lean#L62), [`Depp.sqrt_embedding_unrooted`](../../Depp/Embedding/Existence.lean#L54) | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L171) |
| An embedding of the sequences | [`Depp.exists_sequence_embedding_iff`](../../Depp/Embedding/Existence.lean#L73), [`Depp.distances_function_of_sequences_iff`](../../Depp/Embedding/Existence.lean#L100), [`Depp.exists_loss_eq_zero`](../../Depp/Embedding/Existence.lean#L153) | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L171) |
| The estimated distance | [`Depp.estimated_distance`](../../Depp/Embedding/Existence.lean#L175) | none |
| `n − 1` dimensions are needed | [`Depp.card_sub_one_le_of_sqrt_embedding`](../../Depp/Embedding/Dimension.lean#L50), [`Depp.card_sub_one_le_of_sqrt_embedding_unrooted`](../../Depp/Embedding/Dimension.lean#L41) | [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L415) |
| `n − 1` dimensions are needed and enough; after insertion; the loss | [`Depp.exists_sqrt_embedding_iff`](../../Depp/Embedding/Dimension.lean#L61), [`Depp.not_sqrt_embedding_after_insertion`](../../Depp/Embedding/Dimension.lean#L73), [`Depp.exists_loss_eq_zero_iff`](../../Depp/Embedding/Dimension.lean#L92) | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L171), [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L415) |
| Inserting a leaf in an LR embedding | [`Depp.lr_insertion`](../../Depp/Embedding/Insertion.lean#L601) | none (it uses the definitions `sqrtEmbedding`, `sqrtCoord`) |
| The default size | [`Depp.defaultEmbeddingSize_spec`](../../Depp/Embedding/Size.lean#L33), [`Depp.defaultEmbeddingSize_eq`](../../Depp/Embedding/Size.lean#L57), [`Depp.defaultEmbeddingSize_eq_128_iff`](../../Depp/Embedding/Size.lean#L65), [`Depp.defaultEmbeddingSize_eq_512_iff`](../../Depp/Embedding/Size.lean#L85), [`Depp.defaultEmbeddingSize_10575`](../../Depp/Embedding/Size.lean#L110), `Depp.embedding_gap` | none |
| The subsample size and its correction | [`Depp.subsampleSize_tendsto_atTop`](../../Depp/Uncertainty.lean#L46), [`Depp.subsampleSize_div_tendsto_zero`](../../Depp/Uncertainty.lean#L67), [`Depp.subsampleCorrection_eq`](../../Depp/Uncertainty.lean#L84), [`Depp.variance_subsample_correction`](../../Depp/Uncertainty.lean#L108) | none |
| The rate `√n` | [`Depp.clt_rate`](../../Depp/Uncertainty.lean#L128) | [`External.PolitisRomanoWolf1999.assumption2_2_1_sampleMean`](../../Depp/External/PolitisRomanoWolf1999/Rate.lean#L42) |
| The subsampling distribution converges | [`Depp.subsampling_tendsto`](../../Depp/Uncertainty.lean#L151), [`Depp.subsampling_tendsto_sqrt`](../../Depp/Uncertainty.lean#L198) | [`External.PolitisRomanoWolf1999.theorem2_2_1_i`](../../Depp/External/PolitisRomanoWolf1999/Subsampling.lean#L58) |
| The subsampling distribution converges uniformly | [`Depp.subsampling_tendsto_uniformly`](../../Depp/Uncertainty.lean#L181) | [`External.PolitisRomanoWolf1999.theorem2_2_1_ii`](../../Depp/External/PolitisRomanoWolf1999/Subsampling.lean#L74) |
| The HGT sum | [`Depp.hgt_sum_ge_seventeen`](../../Depp/Evaluation/HGT.lean#L91), [`Depp.hgt_sum_ge_seventeen_unrooted`](../../Depp/Evaluation/HGT.lean#L98), [`Depp.hgt_sum_eq_seventeen`](../../Depp/Evaluation/HGT.lean#L106), [`Depp.hgt_sum_ge_eighteen`](../../Depp/Evaluation/HGT.lean#L117), [`Depp.hgt_sum_ge_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L124), [`Depp.hgt_sum_eq_eighteen`](../../Depp/Evaluation/HGT.lean#L148), [`Depp.hgt_sum_eq_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L157), [`Depp.hgtLevel_nonneg`](../../Depp/Evaluation/HGT.lean#L172), [`Depp.one_fifth_le_hgtLevel`](../../Depp/Evaluation/HGT.lean#L181) | none |
| MAG coverage | [`Depp.magCoverage_mem_Icc`](../../Depp/Evaluation/Coverage.lean#L29) | none |
| 19,900 pairs | [`Depp.pairs_200`](../../Depp/Discussion.lean#L28) | none |
| `n − 1` dimensions are necessary (Discussion) | [`Depp.lr_necessity`](../../Depp/Discussion.lean#L34) | [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L415) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each formal proof uses with
those the paper's claim rests on. It passes, with the differences recorded in
[`docs/Depp/route_differences.tsv`](route_differences.tsv), each with its reason: the consequence for the loss of Eq. (1),
[`Depp.exists_loss_eq_zero_iff`](../../Depp/Embedding/Dimension.lean#L92), uses the embedding of the sequences.

## 9. Not formalized

- **Context.** The placement of a query by APPLES's dynamic program, "which uses dynamic programming
  to find the placement with the minimum Σ D_i^{−2}(D_i − d_qi(T))²" (p. 21), describes a cited
  method; its correctness is the result of Balaban et al. (2020), a paper of this hub's catalog. The
  statistical consistency of INSTRAL under incomplete lineage sorting (p. 25) is cited to interpret
  an experiment.
- **Definitions with no claim:** the encodings of sequences, the neural network and its training,
  the loss of Eq. (2), the mixture `(1 − α)D_i + αD_i^R` of distances, and the mean of per-gene
  distances in the interquartile range.
- **Empirical results:** the experiments, their figures and tables, and the case study.

## 10. The paper in the literature

Searched on 2026-12-13 (web search for the works citing DEPP and for formalizations of the square
root embedding; the papers of this hub's catalog).

### Before the paper

- De Vienne, Aguileta, Ollier (Syst. Biol. 60, 2011) observed that the square roots of the distances
  between the taxa of a tree are Euclidean (through the covariance matrix of Brownian motion on the
  tree, according to Layer and Rhodes), and used the configuration for principal coordinates
  analysis; their 2012 paper (Mol. Biol. Evol.), which DEPP cites, applies it to detect outlier
  genes and species.
- Layer and Rhodes (J. Math. Biol. 74, 2017) gave the direct construction formalized here, proved
  that `n` taxa span exactly `n − 1` dimensions (Theorem 2), and related the configuration to the
  splits of the tree and to NJ and BIONJ. They note that the existence of the configuration also
  follows from general theorems of distance geometry.
- Buneman (1971, 1974) proved that a tree metric determines its unrooted tree and characterized tree
  metrics by the four-point condition.
- APPLES (Balaban, Sarmashghi, Mirarab, Syst. Biol. 69, 2020) places a query by weighted least
  squares on its distances to the reference taxa, and APPLES-II (Balaban et al., Mol. Ecol. Resour.
  22, 2022) scales it by divide and conquer; DEPP feeds the distances of its embedding to APPLES-II
  (p. 22).
- Rachtman, Sarmashghi, Bafna, Mirarab (Cell Systems 13, 2022; cited by DEPP as forthcoming)
  proposed the subsampling procedure that DEPP adapts, for assembly-free genomic distances. They
  subsample `b = n^α` reads, with `α = 9/10` by default, and correct the subsampled distances by
  `√(b/n)`, on the ground of Theorem 2.2.1 of Politis et al.; they write that "a more accurate choice
  of τ_n requires further theoretical work". DEPP keeps the correction and takes
  `m = n/log^{0.1}(n)` instead: `m/n = log^{−0.1}(n)` is 0.82 at `n = 1000`, where `n^{−0.1}` is
  0.50.

### Concurrent work

None found: no other work embedded sequences in Euclidean space to match the square roots of the
distances of a fixed reference tree for placement within a year of DEPP's first version (bioRxiv,
January 2021).

### Since the paper

- H-DEPP (Jiang, Tabaghi, Mirarab, Biology 11:1256, 2022) replaces the Euclidean embedding by a
  hyperbolic one, the direction DEPP's discussion proposes; the authors report lower distance
  errors, better updates of species trees, and placements that are not always better.
- Hasan, Balaban, Biswas, Bayzid, Mirarab (Biology 11:1212, 2022) compute support for the
  placements of APPLES-2 by bootstrapping, by parametric sampling and by subsampling sites, with
  `b = n^{0.9}` by default and the correction `√(b/n)` applied to the normalized Hamming distances
  before the JC correction. Subsampling gives higher support than bootstrapping for correct and
  incorrect placements alike, and they conclude that bootstrapping is the more accurate.
- C-DEPP (Jiang et al., Bioinformatics 40, 2024) scales DEPP to very large reference trees by
  training models on subtrees.
- Rachtman, Jiang, Mirarab (Mol. Ecol. Resour., 2025) apply the approach to alignment-free
  distances from k-mer frequencies.

None of these revisits the mathematical claims audited here.

### Formalizations

None found outside the collection, of DEPP, of the square root embedding of tree metrics, or of
the subsampling theorem. In the collection, the library `Phylogenetics` formalizes Buneman's
theorems, which this formalization uses, and the repository lean4-layer2017 formalizes Layer and
Rhodes (2017) for every node of a tree. This repository requires it, and proves from its theorems
Theorem 2 and the remark after it for the taxa
([`Depp/External/LayerRhodes2017/README.md`](../../Depp/External/LayerRhodes2017/README.md)).

## 11. What's next

### Open directions

- **Few dimensions with small distortion.** The paper finds that `k` far below `n − 1` works in
  practice, while an exact embedding needs `n − 1` dimensions
  ([`Depp.card_sub_one_le_of_sqrt_embedding`](../../Depp/Embedding/Dimension.lean#L50)). Since the
  configuration is Euclidean, the Johnson–Lindenstrauss lemma gives, for the fixed set of reference
  taxa, an embedding in `O(ε^{−2} log n)` dimensions whose squared distances are within a factor
  `1 ± ε` of the squared Euclidean distances of the configuration, which are the tree distances
  `d_ij`; its distances are then within a factor `√(1 ± ε)` of `√d_ij`. The constants are far from
  the paper's sizes: with Dasgupta and Gupta's bound `k ≥ 4 ln n/(ε²/2 − ε³/3)`, `ε = 0.5` needs
  about 250 dimensions at `n = 190`, more than `n − 1`, and about 440 at `n = 10,000`, while
  `ε = 0.1` needs about 4,500 and 7,900. In the worst case the square roots of tree metrics do no
  better: the star tree with equal pendant lengths gives a regular simplex, for which Alon (2003)
  shows that `Ω(ε^{−2} log n / log(1/ε))` dimensions are needed. What remains open is what placement
  needs, which may be less than a near-isometry: the distortion that APPLES-II's placement
  tolerates, for queries outside the embedded set, and the dimension that this requires on given
  trees. Johnson–Lindenstrauss is not in Mathlib.
- **The calibration of the subsampling support.** The paper says it has no proof that its distances
  converge at rate `√n`, or are consistent. A first aim: a model of sequences and of the learned map
  under which DEPP's distances satisfy Assumption 2.2.1 with `τ_n = √n`. Theorem 2.2.1 then also
  needs the sites to be independent and identically distributed, and the network's output on a
  masked sequence to be the statistic computed on the kept sites, while the paper notes that
  convolutional networks "do not treat input as i.i.d." (p. 21). For a mean of `n` independent,
  identically distributed observations of variance `σ²`, the mean of a subsample of `b` of them
  drawn without replacement deviates from the full mean with variance `(1/b − 1/n)σ²`, and the
  factor `√(b/n)` gives `(1 − b/n)σ²/n` instead of the variance `σ²/n` of the full mean; given the
  data, the same holds with `σ²` the variance of the `n` observed values, with divisor `n − 1`. The
  correction is exact only as `b/n → 0`, which `b/n = log^{−0.1}(n)` approaches very slowly (0.82 at
  `n = 1000`, 0.77 at `n = 10^6`). The factor `√(b/(n − b))`, the scaling of the delete-`d`
  jackknife (Shao and Wu, Ann. Statist. 17, 1989), makes it exact for means. This computation is not
  checked in Lean.
- **Hyperbolic embeddings** (the paper's discussion): taken up by H-DEPP (Section 10).

### Simpler proofs

- **The configuration in `ℝ^(n-1)`.** With a base taxon `r`, the Gram matrix of the vectors from `r`
  is `G_xy = (d(r,x) + d(r,y) − d(x,y))/2`, the length of the path shared by the paths from `r` to
  `x` and to `y`, that is `Σ_A w_A 1[x ∈ A] 1[y ∈ A]` over the sides `A` away from `r`: a sum of
  positive semidefinite matrices of rank one, and a square root of `G` gives the configuration in
  one step. This is Layer and Rhodes' Theorem 1, Eq. (1), with `v₁ = v₃ = r`, and the covariance
  argument that Layer and Rhodes ascribe to de Vienne et al., with the base taxon as root, which
  needs no double centering. Checked only on paper.
- **Theorem 2 of Layer and Rhodes, for the taxa**, without induction: the coordinate of the pendant
  edge of each taxon is nonzero at that taxon and constant on the other taxa, so the vectors
  `Ψ(x) − Ψ(x₀)` from a fixed taxon `x₀` each have a coordinate that is nonzero on that vector only,
  and are linearly independent. Layer and Rhodes' induction, which lean4-layer2017 follows, also
  covers internal nodes. Checked in Lean, at commit b38ac89 of this repository.

### The formalization

- [`Depp/Basic/`](../../Depp/Basic) holds general lemmas, each with the Mathlib file it could go to
  ([`Depp/Basic/README.md`](../../Depp/Basic/README.md)): on U-statistics with
  Hoeffding's inequality for them, on distribution functions under weak convergence with Pólya's
  theorem, and on convergence in measure.
- [`Depp/External/LayerRhodes2017/`](../../Depp/External/LayerRhodes2017) states the square root embedding of a tree metric for its
  taxa, on split families, and builds the tree of a split family as a graph, on which
  lean4-layer2017's theorems apply. These belong in `Phylogenetics`, with the rest of the theory of
  tree metrics, once another repository needs them.
- [`Depp/External/JukesCantor1969/`](../../Depp/External/JukesCantor1969) builds the Jukes–Cantor model on a rooted tree and the
  consistency of the JC distance, which formalizations of other papers that use sequence models
  could reuse; the collection's foundations place sequence models in the library `Phylogenetics`.
- [`Depp/External/PolitisRomano1994/`](../../Depp/External/PolitisRomano1994) formalizes the subsampling theorem of Politis and Romano. The
  corrected forms of its part (iii) are not formalized.
