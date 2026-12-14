# Audit of the paper and the formalization

Paper: Y. Jiang, M. Balaban, Q. Zhu, S. Mirarab, *DEPP: Deep Learning Enables Extending Species
Trees using Single Genes*, Systematic Biology 72(1) (2023) 17–34,
[doi:10.1093/sysbio/syac031](https://doi.org/10.1093/sysbio/syac031) (Advance Access 29 April
2022). The paper has no TeX source: the audit was made against the published PDF. Page numbers are
the journal's. The paper has no numbered results; its mathematical claims are statements in running
text, each given a label here ([`docs/Depp/paper_routes.tsv`](paper_routes.tsv)), which the Lean docstrings name.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved, except two cited results that are not
  formalized yet (Section 9): the convergence of the Jukes–Cantor distance (p. 19) and Theorem 2.2.1
  of Politis, Romano, Wolf (1999) (p. 22).
- The results that the claims rest on are proved: Layer and Rhodes' embedding, Lemma 2.1, Theorems
  2.2 and 3.1, by their arguments; Buneman's uniqueness, from the library `Phylogenetics`; the
  central limit theorem, from Mathlib (Section 2).
- Nothing is assumed. `lake build` succeeds; the only `sorry`s are in the Challenge, by design;
  there is no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Depp/Challenge.lean`](../../palomar/Depp/Challenge.lean), states the main claims in Mathlib's vocabulary;
  Comparator accepts the Solution, under the Lean and nanoda kernels.
- No statement of the paper had to change. Two of its claims are formalized together with what
  makes them precise: the uniqueness of the tree of an additive matrix holds for the unrooted tree
  only (E2), and the value 17 of the HGT sum is attained only on six taxa (E7).
- The paper gives no proofs, so there is no proof of the paper's to depart from. The formal proofs
  of cited results follow their sources, with one difference of form (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E2: "matches a unique tree" holds for the unrooted tree, not for the rooted `T` of the paper. E7: the HGT sum is at least 17, but 17 is attained only by an unrooted tree with six taxa, not on the paper's trees (minimum 18). E8: the Discussion says Layer and Rhodes do not state that `n − 1` dimensions are necessary; their Theorem 3.1 does. |
| Inconsistencies | E5: an LR embedding has a coordinate for each edge, not `n − 1`; inserting a leaf divides one coordinate and adds one. E6: `m` sites are said to be masked, while the theorem and the factor `√(m/n)` that motivate `m` make it the number of sites kept. |
| Citations | E3: the result credited to de Vienne et al. (2012) is in their 2011 paper. |
| Misprints | E1: the Jukes–Cantor distance is printed without its minus sign, with `h` the Hamming distance instead of the proportion of differing sites. E4: Eq. (1) weights the diagonal pairs by `1/0`. E9: minor slips. |
| Missing hypotheses | Section 4: binary trees for the bound 17; positive branch lengths for the `n − 1` dimensions. |
| Redundant hypotheses | None in the paper's claims (Section 5). |
| Use of cited results | Layer and Rhodes: used correctly on p. 20, misdescribed on p. 31 (E8). Buneman: uniqueness of the unrooted tree only (E2). Politis et al.: the subsample size satisfies the theorem's conditions only if `m` is the number of sites kept (E6); the paper says it has no proof of the theorem's assumption for its estimator. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The square root embedding, Definition 2.1 | p. 20, for the insertion of a leaf (beyond the statement: the construction) | Layer, Rhodes 2017 | [`External.LayerRhodes2017.sqrtEmbedding`](../../Depp/External/LayerRhodes2017/Embedding.lean#L55), `sqrtCoord` | the source's construction, for the taxa, with a taxon as base node |
| Lemma 2.1 | through Theorem 2.2 | Layer, Rhodes 2017 | [`External.LayerRhodes2017.lemma2_1`](../../Depp/External/LayerRhodes2017/Embedding.lean#L68), `lemma2_1_ne_zero` | the source's |
| Theorem 2.2, last claim | through the configuration | Layer, Rhodes 2017 | [`External.LayerRhodes2017.theorem2_2`](../../Depp/External/LayerRhodes2017/Embedding.lean#L149) | the source's (Lemma 2.1 and Pythagoras) |
| Configuration in `ℝ^(n-1)` (end of Section 2) | p. 20, "there exists a collection of points … in the R^{n−1}" | de Vienne, Aguileta, Ollier 2011; Layer, Rhodes 2017 | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L158) | Layer and Rhodes': the affine span of `n` points has dimension at most `n − 1` |
| Theorem 3.1 | p. 20, "requires n−1 dimensions"; p. 31 | Layer, Rhodes 2017 | [`External.LayerRhodes2017.theorem3_1`](../../Depp/External/LayerRhodes2017/Embedding.lean#L231), `theorem3_1_affineIndependent` | the source's pendant-edge coordinates (Section 7) |
| The remark after Theorem 3.1 | p. 20, p. 31 | Layer, Rhodes 2017 | [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L243) | the source's: configurations with the same distances are affinely independent together |
| Uniqueness of the tree of an additive matrix | p. 19 | Buneman 1974 | [`External.Buneman1974.tree_unique`](../../Depp/External/Buneman1974/Uniqueness.lean#L32) | the library's [`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Metric.lean#L386) (Buneman 1971's argument by quartets) |
| Assumption 2.2.1 for a sample mean, with `τ_n = √n` | p. 22 | Politis, Romano, Wolf 1999; the central limit theorem | [`External.PolitisRomanoWolf1999.assumption2_2_1_sampleMean`](../../Depp/External/PolitisRomanoWolf1999/Rate.lean#L42) | Mathlib's central limit theorem |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The distances of a rooted tree are those of its unrooted tree | throughout | [`Depp.rootedMetric_eq_treeMetric`](../../Depp/Trees/Rooted.lean#L78) |
| `n` points of a Euclidean space have a congruent copy in `ℝ^(n-1)` | p. 20 | [`exists_euclideanSpace_fin_dist_eq`](../../Depp/Basic/Analysis/InnerProductSpace/Configuration.lean#L45) ([`Depp/Basic/`](../../Depp/Basic)) |
| Families with the same distances are affinely independent together | p. 20 | [`AffineIndependent.of_forall_dist_eq`](../../Depp/Basic/Analysis/InnerProductSpace/Configuration.lean#L98) ([`Depp/Basic/`](../../Depp/Basic)) |
| A resolved quartet tree is one of three on four taxa | p. 19 | [`Phylogenetics.card_treesOn`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L373) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| de Vienne et al. (2012) | p. 20 | The reference is to the wrong paper (E3); the result itself is correct. |
| Layer, Rhodes 2017 | p. 20 | Correct: their configuration lies in `ℝ^(n-1)`, and their Theorem 3.1 makes `n − 1` necessary. The description of their embedding is imprecise (E5). |
| Layer, Rhodes 2017 | p. 31 | Misdescribed (E8). |
| Buneman 1974 | p. 19 | Correct for unrooted trees with positive edge lengths; not for the rooted tree of the paper (E2). The note itself could not be read: its content is not compared with this use. |
| Jukes, Cantor 1969 | p. 19 | Misprinted (E1); the corrected statement is the standard consistency of the JC distance. Not formalized (Section 9). |
| Politis, Romano, Wolf 1999, Assumption 2.2.1 and Theorem 2.2.1 | p. 22 | The choice `m = n / log^{0.1}(n)` meets the theorem's `b → ∞`, `b/n → 0` only if `m` is the size of the subsample (E6). The paper says it has no proof that its estimator satisfies Assumption 2.2.1. |
| Central limit theorem | p. 22 | Correct for means of independent, identically distributed variables with finite variance, which is how it is formalized (Section 6). |

The other citations give context and are used in no claim: the methods compared (EPA-ng, APPLES and
APPLES-II, INSTRAL), the software, the data sets, the neural network components, and the
literature of the introduction and the discussion.

## 3. Errors and gaps in the paper

### E1. Jukes–Cantor distance, p. 19

The paper prints "under the Jukes and Cantor (1969) (JC) model, ¾ ln(1 − (4/3) h) asymptotically
converges to additivity where h is the hamming distance between sequences". The JC distance is
`−¾ ln(1 − (4/3) p)`, with `p` the proportion of sites at which the sequences differ (the
p-distance), not the Hamming distance, which counts them. As printed the expression is at most `0`
for `h < 3/4`, and converges to minus the tree distance. With the sign and `p`, the claim is the
standard consistency of the JC distance. The claim is not formalized (Section 9).

### E2. "it matches a unique tree", p. 19

"Let T denote a rooted phylogenetic tree … A distance matrix may or may not be equal to that of some
tree, but when it does match a tree, it matches a unique tree and is called additive (Buneman
1974)." The distances determine the unrooted tree, when its edge lengths are positive
([`Depp.additive_unique`](../../Depp/Background.lean#L114)), not the rooted one: `((0,1),2)` with all branches of length 1 and
`(0,(1,2))` with branches of lengths ½, ½, 1 and 2 above `0`, `12`, `1` and `2` both give
`d(0,1) = 2`, `d(0,2) = d(1,2) = 3` ([`Depp.rooted_not_unique`](../../Depp/Background.lean#L140)). The root can sit anywhere on the
unrooted tree. Nothing in the paper depends on the root, so its results are unaffected.

### E3. The credit for the square root embedding, p. 20

"As de Vienne et al. (2012) showed and Layer and Rhodes (2017) elaborated, for any tree T, there
exists a collection of points …". The reference list's de Vienne et al. 2012 is *Phylo-MCOA* (Mol.
Biol. Evol. 29:1587–1598), which uses the square root transformation and cites for it D. M. de
Vienne, G. Aguileta, S. Ollier, *Euclidean nature of phylogenetic distance matrices*, Syst. Biol.
60 (2011) 826–832. The result is in the 2011 paper, whose argument Layer and Rhodes call incomplete
(their footnote 1) before giving a complete one. The formalization proves it by Layer and Rhodes'
argument.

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
holds, with one dimension divided into two and one more added ([`Depp.lr_insertion`](../../Depp/Embedding/Insertion.lean#L601)).

### E6. The subsample size, pp. 21–22

"For each query, we randomly select m sites and mask them as gaps", with `m = n/log^{0.1}(n)`, the
correction `D̃_i = √(m/n)(D̂_i − D̄) + D`, and the motivation that "the distribution of
`τ_b(θ̂_b − θ_n)` converges to that of `τ_n(θ̂_n − θ)` as `n → ∞` as long as `b → ∞` and
`b/n → 0` (see Theorem 2.2.1 in Politis et al. 1999)". In that theorem `b` is the size of the
subsample, and the factor `τ_b/τ_n = √(b/n)` is that of `b`. With `m` sites masked, the subsamples
have `n − m` sites and `(n − m)/n = 1 − log^{−0.1}(n) → 1`, against `b/n → 0`, and the factor
would be `√((n − m)/n)`. With `m` the number of sites kept, the choice satisfies the theorem's
conditions ([`Depp.subsampleSize_tendsto_atTop`](../../Depp/Uncertainty.lean#L41), [`Depp.subsampleSize_div_tendsto_zero`](../../Depp/Uncertainty.lean#L62)) and the
factor is `√(m/n)` ([`Depp.subsampleCorrection_eq`](../../Depp/Uncertainty.lean#L79)). The formalization reads `m` so. The released
code of DEPP (github.com/yueyujiang/DEPP) has no subsampling routine that settles the question. The
quoted sentence also has `θ_n` for `θ̂_n`.

### E7. The value 17 is attained only on six taxa, and not by a balanced tree, p. 23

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
caterpillar, not the balanced tree on six taxa with three cherries, which gives `2 + 4 + 4 + 4 + 4 = 18`.
On a rooted binary tree the taxa across the root from `q` carry half their weight, the sum of the
weights is less than `½`, and the sum of five distances is at least 18; on an unrooted binary tree
with seven taxa or more, a sixth taxon takes some of the weight, with the same conclusion
([`Depp.hgt_sum_ge_eighteen`](../../Depp/Evaluation/HGT.lean#L117), [`Depp.hgt_sum_ge_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L124)). Both bounds are attained
([`Depp.hgt_sum_eq_seventeen`](../../Depp/Evaluation/HGT.lean#L106), [`Depp.hgt_sum_eq_eighteen`](../../Depp/Evaluation/HGT.lean#L148), [`Depp.hgt_sum_eq_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L157)).

On the paper's species trees (rooted, with 200 or more taxa), the HGT level `(−17 + Σ e_{q,i})/5`
is therefore at least `1/5` ([`Depp.one_fifth_le_hgtLevel`](../../Depp/Evaluation/HGT.lean#L181)), and the value `0` that "means the query
is placed in a similar context" is never attained. The measure is shifted by a constant, so its use
for ranking queries is unaffected.

### E8. "LR embedding … does not state that n−1 dimensions are necessary", p. 31

"Note that LR embedding states that n−1 dimensions are sufficient, but it does not state that n−1
dimensions are necessary." Layer and Rhodes' Theorem 3.1 states that the images of `n` taxa "span an
affine space of dimension exactly n−1", after the sentence "the following theorem shows that
embedded taxa always span spaces of the maximum dimension possible", and the remark after it that
"any other point configuration of n points with the same pairwise distances can be obtained from it
by a unique Euclidean isometry of R^{n−1}". So they do state it, for trees with positive edge
lengths: no configuration of the taxa in fewer than `n − 1` dimensions has distances `√d_ij`
([`Depp.lr_necessity`](../../Depp/Discussion.lean#L34)). The paper says as much on p. 20 ("The LR formulation requires n−1
dimensions").

### E9. Minor slips

- p. 31: "with 200 species, we have (200 choose 2) = 19,900 observed pairwise distances": the
  arithmetic is right ([`Depp.pairs_200`](../../Depp/Discussion.lean#L28)), but the reference trees of the 200-taxon data set have 190
  taxa after the 10 queries are removed, which gives 17,955 pairs.
- p. 22: `n` is the length of the sequences in *Uncertainty calculation*, and the number of taxa
  elsewhere.
- p. 23: "we removed 5% of species (10 and 500 for simulations with 200 and 10,000 backbone taxon and
  ≈ 445 for real data)": 5% of the 10,575 species of the Web of Life tree is about 529.
- Fig. 2e: the caption measures HGT by `Σ_{i∈N5} e_{q,i}`, the text by `(−17 + Σ_{i∈N5} e_{q,i})/5`,
  and the caption writes `e_{q,n}` for `e_{q,i}`.
- p. 22: "by central limit theorem, for any estimator that can be described as the sum of
  independent random variables, τ_n = √n": the theorem needs the sum normalized (a mean), with a
  finite variance and identical distributions or a Lindeberg condition (Section 6).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 23, the bound 17 | The species tree is binary | A star tree: every taxon at 2 branches from `q`, sum `10` | [`IsBinaryHierarchy`](../../palomar/Depp/Challenge.lean#L70), [`IsBinaryTree`](../../palomar/Depp/Challenge.lean#L85) |
| p. 20, "requires n−1 dimensions" | Positive branch lengths (Layer and Rhodes assume them) | Two taxa on a cherry with pendant edges of length `0` are at distance `0`: the `n` taxa embed in `n − 2` dimensions | `0 < ℓ C` for every branch |

## 5. Redundant hypotheses

The paper's claims have no formal hypotheses beyond the readings of Section 6, and none of these is
unused. The formalization's uniqueness of the tree of an additive matrix holds on any number of taxa
([`Depp.additive_unique`](../../Depp/Background.lean#L114)), while the library theorem it uses asks for two taxa or more: on fewer, the
unrooted trees are empty.

## 6. How the formalization reads the paper

- **Trees.** The paper's rooted tree `T` is a hierarchy of clusters of `Phylogenetics`, with the
  length `ℓ C` of the branch above each cluster `C ≠ X`, and `d_ij` is `rootedMetric H ℓ i j`, the
  total length of the branches above the clusters containing exactly one of `i`, `j`. Unrooted trees
  are split families, with [`Phylogenetics.treeMetric`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Metric.lean#L40), and [`Depp.rootedMetric_eq_treeMetric`](../../Depp/Trees/Rooted.lean#L78) bridges
  the two. Additive matrices are those of unrooted trees with positive edge lengths, or equivalently
  of rooted trees with positive branch lengths ([`Depp.isAdditive_iff_rooted`](../../Depp/Background.lean#L44)).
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
  natural-number logarithm and division. The sizes 128 and 512 that the paper uses are those of the
  rule for `164 ≤ n ≤ 655` and `2622 ≤ n ≤ 10485` taxa; for the full Web of Life tree (10,575
  species) the rule gives 1024, and the paper sets 512.
- **Subsampling.** `m = n/log^{0.1}(n)` is the number of sites kept (E6), with the natural logarithm
  (the paper names no base; the limits hold in any base). The variance claim, "the √(m/n) term
  adjusts for the increased variance of estimates obtained from fewer data points", is formalized
  for means of independent, identically distributed variables with finite variance: `√(m/n)` times
  the error of the mean of `m` of them has the variance of the error of the mean of `n`
  ([`Depp.variance_subsample_correction`](../../Depp/Uncertainty.lean#L103)).
- **The central limit theorem** (p. 22) is formalized for the mean of independent, identically
  distributed variables with finite variance, as Politis et al.'s Assumption 2.2.1 with `τ_n = √n`
  and a normal limit law ([`Depp.clt_rate`](../../Depp/Uncertainty.lean#L123)).
- **The HGT sum** (p. 23) is formalized for any five taxa other than `q`, counting branches in the
  rooted species tree ([`DeppChallenge.branchCount`](../../palomar/Depp/Challenge.lean#L96)) and in its unrooted tree
  ([`DeppChallenge.splitCount`](../../palomar/Depp/Challenge.lean#L101)).
- **MAG coverage** (p. 24): with `M ⊆ N` and nonnegative lengths and coverages, the coverage lies in
  `[0, 1]`.

## 7. Departures from the paper's proofs

The paper gives no proofs, so no formal proof departs from one of the paper's. The proofs of cited
results follow their sources, with one difference of form:

| Result | The source's argument | The formalization's | Why |
| --- | --- | --- | --- |
| Layer, Rhodes 2017, Theorem 3.1 | Induction on the number of nodes: remove a leaf `w` of the subtree spanned by the nodes; the coordinate of its pendant edge is positive at `w` and `0` on the others, so `w` is off the affine span of the others | The same coordinates, for all the taxa at once: the vectors `Ψ(x) − Ψ(x₀)` each have a coordinate that is nonzero on that vector only, so they are linearly independent | A cited result may be proved by any sound argument; this one is Layer and Rhodes' idea without the induction, and is named in the docstring |

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result uses only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
[`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound) ([`Depp.pairs_200`](../../Depp/Discussion.lean#L28) only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext)).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Three quartet topologies | [`Depp.three_quartet_topologies`](../../Depp/Introduction.lean#L24) | – |
| Not every matrix is additive | [`Depp.exists_not_isAdditive`](../../Depp/Background.lean#L104) | – |
| An additive matrix matches a unique tree | [`Depp.additive_unique`](../../Depp/Background.lean#L114) | [`External.Buneman1974.tree_unique`](../../Depp/External/Buneman1974/Uniqueness.lean#L32) |
| The rooted tree is not unique | [`Depp.rooted_not_unique`](../../Depp/Background.lean#L140) | – |
| The square root embedding | [`Depp.sqrt_embedding`](../../Depp/Embedding/Existence.lean#L62), [`Depp.sqrt_embedding_unrooted`](../../Depp/Embedding/Existence.lean#L54) | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L158) |
| An embedding of the sequences | [`Depp.exists_sequence_embedding_iff`](../../Depp/Embedding/Existence.lean#L73), [`Depp.distances_function_of_sequences_iff`](../../Depp/Embedding/Existence.lean#L100), [`Depp.exists_loss_eq_zero`](../../Depp/Embedding/Existence.lean#L153) | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L158) |
| The estimated distance | [`Depp.estimated_distance`](../../Depp/Embedding/Existence.lean#L175) | – |
| `n − 1` dimensions are needed | [`Depp.card_sub_one_le_of_sqrt_embedding`](../../Depp/Embedding/Dimension.lean#L50), [`Depp.card_sub_one_le_of_sqrt_embedding_unrooted`](../../Depp/Embedding/Dimension.lean#L41) | [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L243) |
| `n − 1` dimensions are needed and enough; after insertion; the loss | [`Depp.exists_sqrt_embedding_iff`](../../Depp/Embedding/Dimension.lean#L61), [`Depp.not_sqrt_embedding_after_insertion`](../../Depp/Embedding/Dimension.lean#L73), [`Depp.exists_loss_eq_zero_iff`](../../Depp/Embedding/Dimension.lean#L92) | [`External.LayerRhodes2017.exists_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L158), [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L243) |
| Inserting a leaf in an LR embedding | [`Depp.lr_insertion`](../../Depp/Embedding/Insertion.lean#L601) | – (uses the definitions `sqrtEmbedding`, `sqrtCoord`) |
| The default size | [`Depp.defaultEmbeddingSize_spec`](../../Depp/Embedding/Size.lean#L33), [`Depp.defaultEmbeddingSize_eq`](../../Depp/Embedding/Size.lean#L57), [`Depp.defaultEmbeddingSize_eq_128_iff`](../../Depp/Embedding/Size.lean#L65), [`Depp.defaultEmbeddingSize_eq_512_iff`](../../Depp/Embedding/Size.lean#L85), [`Depp.defaultEmbeddingSize_10575`](../../Depp/Embedding/Size.lean#L110), `Depp.embedding_gap` | – |
| The subsample size and its correction | [`Depp.subsampleSize_tendsto_atTop`](../../Depp/Uncertainty.lean#L41), [`Depp.subsampleSize_div_tendsto_zero`](../../Depp/Uncertainty.lean#L62), [`Depp.subsampleCorrection_eq`](../../Depp/Uncertainty.lean#L79), [`Depp.variance_subsample_correction`](../../Depp/Uncertainty.lean#L103) | – |
| The rate `√n` | [`Depp.clt_rate`](../../Depp/Uncertainty.lean#L123) | [`External.PolitisRomanoWolf1999.assumption2_2_1_sampleMean`](../../Depp/External/PolitisRomanoWolf1999/Rate.lean#L42) |
| The HGT sum | [`Depp.hgt_sum_ge_seventeen`](../../Depp/Evaluation/HGT.lean#L91), [`Depp.hgt_sum_ge_seventeen_unrooted`](../../Depp/Evaluation/HGT.lean#L98), [`Depp.hgt_sum_eq_seventeen`](../../Depp/Evaluation/HGT.lean#L106), [`Depp.hgt_sum_ge_eighteen`](../../Depp/Evaluation/HGT.lean#L117), [`Depp.hgt_sum_ge_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L124), [`Depp.hgt_sum_eq_eighteen`](../../Depp/Evaluation/HGT.lean#L148), [`Depp.hgt_sum_eq_eighteen_unrooted`](../../Depp/Evaluation/HGT.lean#L157), [`Depp.hgtLevel_nonneg`](../../Depp/Evaluation/HGT.lean#L172), [`Depp.one_fifth_le_hgtLevel`](../../Depp/Evaluation/HGT.lean#L181) | – |
| MAG coverage | [`Depp.magCoverage_mem_Icc`](../../Depp/Evaluation/Coverage.lean#L29) | – |
| 19,900 pairs | [`Depp.pairs_200`](../../Depp/Discussion.lean#L28) | – |
| `n − 1` dimensions are necessary (Discussion) | [`Depp.lr_necessity`](../../Depp/Discussion.lean#L34) | [`External.LayerRhodes2017.card_le_of_configuration`](../../Depp/External/LayerRhodes2017/Embedding.lean#L243) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each formal proof uses with
those the paper's claim rests on; it passes, with one difference recorded in
[`docs/Depp/route_differences.tsv`](route_differences.tsv): the consequence for the loss of Eq. (1),
[`Depp.exists_loss_eq_zero_iff`](../../Depp/Embedding/Dimension.lean#L92), uses the embedding of the sequences.

## 9. Not formalized

- **The convergence of the Jukes–Cantor distance** (p. 19, `bg:jc-consistency`, with E1). It needs
  the Jukes–Cantor model of sequence evolution on a tree, which no library of the collection has
  yet: the joint law of the states at the leaves, its two-leaf marginal
  `P(differ) = ¾(1 − e^{−4d/3})`, independent sites, and the strong law of large numbers. Where this
  model is built (in the library `Phylogenetics`, where the collection's foundations live, or here)
  is the maintainer's decision.
- **Theorem 2.2.1 of Politis, Romano, Wolf (1999)** (p. 22): the subsampling distribution converges
  to the limit law of Assumption 2.2.1 when `b → ∞` and `b/n → 0`. It needs the theory of
  subsampling (U-statistics of high degree, Hoeffding's bound, weak convergence at continuity
  points). The paper uses it as motivation, "under forgiving conditions", for an estimator for which
  it says it has no proof of the assumption.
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

- De Vienne, Aguileta, Ollier (Syst. Biol. 60, 2011) observed that the square roots of the
  distances between the taxa of a tree are Euclidean, through the covariance matrix of Brownian
  motion on the tree, and used the configuration for principal coordinates analysis; their 2012
  paper (Mol. Biol. Evol.), which DEPP cites, applies it to detect outlier genes and species.
- Layer and Rhodes (J. Math. Biol. 74, 2017) gave the direct construction formalized here, proved
  that `n` taxa span exactly `n − 1` dimensions (Theorem 3.1), and related the configuration to the
  splits of the tree and to NJ and BIONJ. They note that the existence of the configuration also
  follows from general theorems of distance geometry.
- Buneman (1971, 1974) proved that a tree metric determines its unrooted tree and characterized tree
  metrics by the four-point condition.
- APPLES (Balaban, Sarmashghi, Mirarab, Syst. Biol. 69, 2020) places a query by weighted least
  squares on its distances to the reference taxa; DEPP feeds it the distances of its embedding.

### Concurrent work

None found: no other work embedded sequences in Euclidean space to match the square roots of the
distances of a fixed reference tree for placement within a year of DEPP's first version (bioRxiv,
January 2021).

### Since the paper

- H-DEPP (Jiang, Tabaghi, Mirarab, Biology 11:1256, 2022) replaces the Euclidean embedding by a
  hyperbolic one, the direction DEPP's discussion proposes; the authors report lower distance
  errors, better updates of species trees, and placements that are not always better.
- C-DEPP (Jiang et al., Bioinformatics 40, 2024) scales DEPP to very large reference trees by
  training models on subtrees.
- Rachtman, Jiang, Mirarab (Mol. Ecol. Resour., 2025) apply the approach to alignment-free
  distances from k-mer frequencies.

None of these revisits the mathematical claims audited here.

### Formalizations

None found, of DEPP, of the square root embedding of tree metrics, or of the subsampling theorem.
The library `Phylogenetics` formalizes Buneman's theorems, which this formalization uses.

## 11. What's next

### Open directions

- **Few dimensions with small distortion.** The paper finds that `k` far below `n − 1` works in
  practice, while an exact embedding needs `n − 1` dimensions ([`Depp.card_sub_one_le_of_sqrt_embedding`](../../Depp/Embedding/Dimension.lean#L50)).
  Since the configuration is Euclidean, the Johnson–Lindenstrauss lemma gives an embedding in
  `O(ε^{−2} log n)` dimensions whose distances are within a factor `1 ± ε` of `√d_ij`, a number of
  the order of the paper's `k` for its trees. To aim for: the trade-off between `k` and the distortion
  for the square roots of tree metrics, which may beat Johnson–Lindenstrauss on trees, and what
  distortion APPLES's placement tolerates. In the way: Johnson–Lindenstrauss is not in Mathlib.
- **The rate of the subsampling estimator.** The paper says it has no proof that its distances
  converge at rate `√n`, or are consistent. To aim for: a model of sequences and of the learned map
  under which DEPP's distances satisfy Assumption 2.2.1 with `τ_n = √n`; then Theorem 2.2.1 applies.
  For subsamples drawn without replacement, the deviation of a subsample mean from the full mean has
  variance `(1/b − 1/n)σ²`, so the factor `√(b/n)` gives `(1 − b/n)σ²/n`: the correction is exact
  only as `b/n → 0`, which `b/n = log^{−0.1}(n)` approaches very slowly (`0.82` at `n = 1000`,
  `0.77` at `n = 10^6`). This computation is not checked in Lean.
- **Hyperbolic embeddings** (the paper's discussion): taken up by H-DEPP (Section 10).

### Simpler proofs

- **The configuration in `ℝ^(n-1)`.** With a base taxon `r`, the Gram matrix of the vectors from `r`
  is `G_xy = (d(r,x) + d(r,y) − d(x,y))/2`, the length of the path shared by the paths from `r` to
  `x` and to `y`, that is `Σ_A w_A 1[x ∈ A] 1[y ∈ A]` over the sides `A` away from `r`: a sum of
  positive semidefinite matrices of rank one. A square root of `G` gives the configuration in one
  step. This is the covariance argument of de Vienne et al., with the base taxon as root. Checked
  only on paper.
- **Theorem 3.1 of Layer and Rhodes**, without induction (Section 7). Checked in Lean.

### The formalization

- The two items of Section 9.
- [`Depp/Basic/`](../../Depp/Basic) holds four lemmas on finite configurations in inner product spaces
  ([`Depp/Basic/README.md`](../../Depp/Basic/README.md)), for `Mathlib/Analysis/InnerProductSpace/`.
- [`Depp/External/LayerRhodes2017/`](../../Depp/External/LayerRhodes2017) formalizes the square root embedding of a tree metric for its
  taxa, which the formalizations of H-DEPP and C-DEPP would reuse; it belongs in the hub's library
  `PhyloPlacement` once a second paper needs it, or in `Phylogenetics` with the rest of the theory
  of tree metrics. Its extension to the internal nodes of a tree needs trees with explicit vertices
  rather than split families.
