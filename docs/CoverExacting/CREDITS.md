# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3, commit `0d03686`.
- Review: no person has reviewed the statements or the proofs. Sub-agents other than the writer (Claude Opus 5.6) checked the statements, the proofs, the cited results, the findings and the account of the literature.

## First formalization (2026-12-26)

How it was made:

- The main session read the TeX source and the sources that the paper cites, made the inventory of the claims and citations, and chose the setting: an arbitrary model of first-order ZFC, with the package [lean4-set-model](https://github.com/vltanh/lean4-set-model).
- The main session wrote the definitions, the statements and the Challenge. One sub-agent compared them with the paper and its sources before the proofs were written.
- The main session wrote the proofs of the paper's results and of the cited results, the general set theory under them, and the Solution.
- One sub-agent compared the proofs with the paper's arguments. After its report, the claims in the proofs of Proposition 3.1 and Theorem 3.2 were proved again through the paper's intermediate steps.
- One sub-agent compared the cited results with their sources. After its report, the attributions of the arguments for Solovay's fact, the `ω`-Jónsson functions and the characterization by embeddings were corrected.
- One sub-agent searched the literature. The main session wrote the report.
- One sub-agent checked the findings, the README, the metadata and the notes on the sources, against the paper, the available sources and the code. It found sentences that claimed too much, a misquotation, and the misplaced hypothesis `I₀` of the report's E9. After its report the missing bridge lemma for successor cardinals of an inner model was added.
- One sub-agent checked the account of the literature, the open directions and the simpler proofs. It found that known results already separate cover exacting and ultraexacting cardinals up to consistency.
- Two more sub-agents worked on ideas for further work.
- The main session ran the build, the audit, the route check and Comparator on the final commits.

Figures, from the start (2026-12-26 08:35 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26 10:23 PST):

| | |
| --- | --- |
| Elapsed time | 1.8 h |
| Sub-agents | 8, at most 3 at once |
| Working time of the sub-agents, summed | 1.5 h |
| Tool calls | 373 by sub-agents, 345 by the main session |
| Tokens of the sub-agents | 0.41M output, 2.47M input, 23M cache reads |
| Tokens of the main session | 0.66M output, 2.34M input, 53M cache reads |
| Model calls | Claude Opus 5.6: 386 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after that commit: these credits, the metadata of the submission and the last checks.

## The general set theory from SetModel (2026-12-26)

The general set theory of the first formalization, with the Kunen inconsistency and Solovay's splitting, became part of the package [lean4-set-model](https://github.com/vltanh/lean4-set-model), in its folder `SetModel/Embeddings/`, and the project takes it from there.
