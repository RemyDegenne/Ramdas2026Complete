# Ramdas2026Complete

A Lean 4 formalization of *A complete characterization of sequential testability and change
detectability in i.i.d. models* (Aaditya Ramdas, arXiv:2609.05752, 2026), main text, on top of
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[LML](https://github.com/LeanMachineLearning/LML), [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and [Mathlib](https://github.com/leanprover-community/mathlib4). Made from
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template).

- Website: https://RemyDegenne.github.io/Ramdas2026Complete/, with the blueprint, the referee site and the
  literature links (which declarations formalize which results of the paper). CI builds it on each
  push to `main`. `scripts/formalize.sh` also commits the literature links, as
  `literature/annotations.jsonl`, when the paper is formalized and after the final bump.
- The paper: `source/`. Errors found in it, with their corrections: `notes/paper-errata.md`.
- The paper's results: `Ramdas2026Complete/Ram2026/`, one file per result, listed with their status in
  `formalization.yaml`; comparator challenges in `comparator/`.
- Library-shaped material: `Ramdas2026Complete/ForLMLExplore/`, which Tau Ceti workers port to LMLExplore;
  `PAPER_ROADMAP.md` says where each item goes.

## Status

Phase 1 is done (2026-12-04): 46 headline statements of the main text, with comparator challenges,
checked against the paper by the formalizing agent (no human yet). Lemma 2.3 is proved from
LMLExplore and Example 5.1 directly. Power-one testing (Theorem 3.1, Corollaries 3.2 and 3.6) is
proved, which completes Examples 5.2 and 5.3. The assembly chapter (Example 3.11, Propositions
3.14, 3.15, 3.17, 3.18, Lemma 3.16, Example 3.21) is proved, with its design decisions in
`notes/assembly.md`, and so are Propositions 3.8 and 3.10, Corollary 3.9 and Proposition 4.7, the
information lower bound for detection delays (`notes/detection-rates.md`). In the rates chapter,
Lemma 3.22, Theorem 3.23, Propositions 3.24, 3.25 and 3.27 and Corollaries 3.26 and 3.28 are
proved (`notes/rates.md`), the converse of Proposition 3.24 and Corollary 3.28 through the bets on
restarted alarms of Theorem 4.8; (3.17) needs the paper's `τ ≥ 1`, which its frozen Lean statement
missed (`notes/statement-corrections.md`). The change-detection chapter (Lemma 4.2,
Proposition 4.5, Theorem 4.6, Corollaries 4.15 and 4.19, Examples 4.14, 4.18 and 4.21) is proved,
with a calibrated restarted block-bet e-detector and the deterministic clock of Remark 4.13
(`notes/detection.md`). Theorem 4.8, the sharp detection rates, is proved, its converse through
bets on restarted alarms, and so are Corollaries 4.9 and 4.10 (`notes/detection-rates.md`). The
others are left to phase 2. The
design decisions of power-one testing are in `notes/power-one.md`. The blueprint has one chapter
per area (power-one
testing, geometry, assembly, rates, change detection, detection rates, applications), so that
parallel rounds of `scripts/formalize.sh` work on disjoint chapters. No error of the paper was
found at the statement check.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments go
to `lake build`.

## Working on it

The workflow is the `formalize-paper` skill of the `lml` Claude Code plugin
([lml-claude](https://github.com/LeanMachineLearning/lml-claude)). Phase 1 (outline, blueprint,
statements) is done in a Claude Code session. After it, `scripts/formalize.sh`, in a terminal or
tmux, proves the rest and sends the reusable parts to LMLExplore, with one agent or, as the end of
phase 1 chose (`--agents N` changes it), several agents on independent areas of the blueprint, each
in its own worktree under `.tauceti/slots/`. `scripts/formalize.sh ui` follows it in the browser,
during a run or after it: the rounds and their slots, the commits, the pull requests to LMLExplore,
the Tau Ceti workers and the costs, on one timeline.
