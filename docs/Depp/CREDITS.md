# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of DEPP, a paper of the
  catalog of the hub of phylogenetic placement.
- Formalization: Claude (Anthropic), model `claude-opus-5-5`, in Claude Code 2.1.346 (VS Code
  extension), in one session; `claude-haiku-5-5` served the sub-agents that read web pages. There was
  no earlier draft.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection rooted at
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. Independent agents (`claude-opus-5-5`) checked the
  statements and the Challenge against the paper and Layer and Rhodes' source before the proofs
  were finished, the report against the paper and the literature (in the first round, and again
  once the second round's report was complete), and, in the second round, the statements of
  Politis and Romano's theorem against their paper.

## First formalization (2026-12-13)

How it was made:

- The main session read the paper (the published PDF; there is no TeX source), wrote the inventory
  of its claims, and fetched the TeX source of Layer and Rhodes (arXiv). Three sub-agents read web
  pages: Phylo-MCOA (de Vienne et al. 2012), Buneman's note of 1974 (not readable), and DEPP's code.
- The main session wrote the statements of every claim and the Challenge; an independent agent
  checked them against the paper; its corrections were applied before the statements were
  committed.
- The main session wrote every proof, compiling against a local Lean toolchain; no sub-agent wrote
  Lean.
- The main session wrote the audit, the route check, the Comparator configuration and the
  documents; an independent agent checked the report.

Figures, from 2026-12-13 19:31 PST (UTC−8) to the commit that completes [`REPORT.md`](REPORT.md):

- elapsed time: 1.1 hours to the first version of the report;
- sub-agents: 5, at most 3 running at once, 0.3 hours of working time in all;
- tool calls: 213 in the main session, 76 in the sub-agents;
- tokens: main session 0.42 M output, 0.74 M input, 92 M cache reads; sub-agents 0.10 M output,
  0.42 M input, 7 M cache reads;
- model calls: `claude-opus-5-5` 202 (main session) and 48 (sub-agents), `claude-haiku-5-5` 14
  (sub-agents).

The figures are those of the session transcript (`session_stats.py` of the skill). They leave out
the time of the builds of the dependencies made by other repositories, whose compiled files were
reused.

## Second round (2026-12-13, from 20:45 PST)

At 20:45 the maintainer answered the decisions that the first round left open: build the
Jukes–Cantor model in this repository, and formalize Theorem 2.2.1 of Politis, Romano and Wolf. The
maintainer also supplied Buneman's note of 1974. The independent check of the report, launched in
the first round, asked for corrections, and Layer and Rhodes (2017) became a paper of the catalogs
of its own, formalized in lean4-layer2017.

How it was made:

- The main session read Buneman's note and restated what it proves ([`Depp/External/Buneman1974/`](../../Depp/External/Buneman1974)),
  and built the Jukes–Cantor model on a rooted tree and the consistency of its distance
  ([`Depp/External/JukesCantor1969/`](../../Depp/External/JukesCantor1969), [`Depp.jc_consistency`](../../Depp/Background.lean#L189)).
- A sub-agent (`claude-opus-5-5`) formalized Theorem 2.1 of Politis and Romano (1994): Hoeffding's
  inequality for U-statistics, inequality (2.4), parts (i), (ii) and (iv), the counterexample to
  part (iii), and DEPP's subsampling claim. A sub-agent that it launched (`claude-opus-5-5`) checked
  its statements against a scan of the paper before the proofs. A sub-agent (`claude-haiku-5-5`)
  had looked for the theorem's statement on the web.
- A sub-agent (`claude-opus-5-5`) renamed Layer and Rhodes' results to their published numbering
  and to the labels of lean4-layer2017, and brought the README, the report, these credits and the
  Palomar metadata up to date, with the corrections of the independent check of the report.
- Over the same period, the main session and other sub-agents (`claude-opus-5-5`) formalized Layer
  and Rhodes (2017) in its own repository, lean4-layer2017.
- After the report was complete, an independent sub-agent (`claude-opus-5-5`) reviewed it again,
  with the README and the Palomar metadata, against the paper, the cited sources and the literature.
  Another sub-agent applied its fixes to these documents and to a docstring of
  [`Depp/Background.lean`](../../Depp/Background.lean), without changing any Lean statement, and
  confirmed on the publisher's page of Phylo-MCOA its citation of de Vienne et al. (2011) for the
  square root transformation.

Figures, from 2026-12-13 20:45 PST (UTC−8), the maintainer's answer, to the commit that completes
[`REPORT.md`](REPORT.md), at 22:44:

- elapsed time: 2.0 hours;
- the sub-agents of this repository's work: 4, at most 2 running at once, 1.5 hours of working time
  in all, 333 tool calls; tokens: 0.58 M output, 1.48 M input, 105 M cache reads; model calls:
  `claude-opus-5-5` 317, `claude-haiku-5-5` 4;
- the main session: 298 tool calls; tokens: 0.58 M output, 0.94 M input, 146 M cache reads; model
  calls: `claude-opus-5-5` 285.

The main session worked on this repository and on lean4-layer2017 in turns over the same period,
and its figures cannot be separated between the two: they cover both. The sub-agents of
lean4-layer2017 (5 of them, 1.5 hours of working time, 316 tool calls), and the end of the first
round's checks of the report and of the follow-up papers (0.3 hours), are left out of the sub-agent
figures, as are the review of the complete report and its fixes, which came after. The figures are
those of the session transcript, taken with `session_stats.py` of the skill and its functions for
each group of sub-agents.

## Requiring lean4-layer2017 (2026-12-14)

The maintainer asked that this repository require lean4-layer2017, the collection's formalization of
Layer and Rhodes (2017), and prove from its theorems the results of that paper that
[`Depp/External/LayerRhodes2017/`](../../Depp/External/LayerRhodes2017) states. A sub-agent (`claude-opus-5-5`) of the maintainer's session
added the requirement, built the tree of a split family as a graph, proved Theorem 2 and the remark
after it from lean4-layer2017's theorems, and brought the documents up to date. Lemma 1, Theorem 1
and the configuration in `ℝ^(n-1)`, stated for families of splits that need not be trees, keep their
proofs by Layer and Rhodes' arguments. The lemmas on configurations of points in Euclidean space,
which this repository and lean4-layer2017 both held in their `Basic/`, are taken from
lean4-layer2017.
