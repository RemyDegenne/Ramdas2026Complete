# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Ramdas2026Complete/`.

**Status.** 46 challenges, generated at the end of phase 1 (2026-12-04). `lemma_2_3` is proved, and
`scripts/comparator-verify.sh lemma_2_3` passed, sandboxed, on 2026-12-04; the full run waits for
the end of phase 2.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Ramdas2026Complete.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Lemma 2.3 (bounded stopping times suffice) | `lemma_2_3` |
| Theorem 3.1 (finite-block characterization of power-one testing), Corollaries 3.2, 3.6 | `theorem_3_1`, `corollary_3_2`, `corollary_3_6` |
| Proposition 3.8, Corollary 3.9, Proposition 3.10 (geometry, uniform testability) | `proposition_3_8`, `corollary_3_9`, `proposition_3_10` |
| Example 3.11, Propositions 3.14, 3.15, Lemma 3.16, Propositions 3.17, 3.18, Example 3.21 (assembly, degree two) | `example_3_11`, `proposition_3_14`, `proposition_3_15`, `lemma_3_16`, `proposition_3_17`, `proposition_3_18`, `example_3_21` |
| Lemma 3.22, Theorem 3.23 (simultaneous optimal growth) | `lemma_3_22`, `theorem_3_23` |
| Propositions 3.24, 3.25, Corollary 3.26 | `proposition_3_24`, `proposition_3_24_sharp`, `proposition_3_24_converse`, `proposition_3_25_a`, `proposition_3_25_b`, `proposition_3_25_compact`, `corollary_3_26` |
| Proposition 3.27, Corollary 3.28 (rate profiles) | `proposition_3_27_i`, `proposition_3_27_ii`, `proposition_3_27_iii`, `corollary_3_28` |
| Lemma 4.2, Proposition 4.5 (e-detectors) | `lemma_4_2`, `proposition_4_5` |
| Theorem 4.6 (change detectability), Corollaries 4.15, 4.19 | `theorem_4_6`, `theorem_4_6_detector`, `corollary_4_15`, `corollary_4_15_detector`, `corollary_4_19` |
| Proposition 4.7, Theorem 4.8, Corollaries 4.9, 4.10 (sharp detection rates) | `proposition_4_7`, `proposition_4_7_asymptotic`, `theorem_4_8`, `corollary_4_9`, `corollary_4_10`, `corollary_4_10_klInf` |
| Examples 4.14, 4.18, 4.21 | `example_4_14`, `example_4_18`, `example_4_21` |
| Examples 5.1–5.3 (goodness-of-fit, two-sample, independence) | `example_5_1`, `example_5_2`, `example_5_3` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
