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
- Review: no person has reviewed the proofs. An independent agent (`claude-opus-5-5`) checked the
  statements and the Challenge against the paper and Layer and Rhodes' source before the proofs
  were finished; another checked the report against the paper and the literature.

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
