# Corrections of the headline statements

Errors found in the project's own headline statements after phase 1, where the paper is right: a
Lean statement that misses a hypothesis the paper states or leaves implicit, or misreads the paper.
Each entry gives the frozen statement, the problem, the evidence and its Lean check, when it was
found, and the decision of the user. The errors of the paper itself are in `paper-errata.md`.

## Proposition 3.24: sequential tests take values at least 1

- **Statement:** `Ramdas2026Complete.proposition_3_24`, as frozen at the end of phase 1.
- **Problem:** [Ram26, Definition 2.1] defines a sequential test as a stopping time with values in
  `{1, 2, …} ∪ {∞}`, and Proposition 3.24 (3.17) is about such tests. The Lean statement only asks
  `IsLevelStoppingTime τ … (ENNReal.ofReal α)`, which allows `τ = 0`. For the empty null, the
  test `τ = 0` is a level-`α` sequential test with `𝔼_{Q^∞} τ = 0`, while `Γ(Q) = ∞`
  (`bipolarRate_empty`) and `∞ * 0 = 0` in `EReal`: the conclusion
  `log (1/α) ≤ Γ(Q) 𝔼_{Q^∞} τ` reads `log (1/α) ≤ 0`, which is false. For a nonempty null the
  statement holds (a test equal to `0` everywhere has null probability `1` of rejecting, and a test
  equal to `0` with positive `Q^∞`-probability is equal to `0` everywhere, as `{τ = 0}` is an event
  of no observation), so the paper's result is not affected.
- **Evidence:** `Ramdas2026Complete.exists_counterexample_proposition_3_24`
  (`Ramdas2026Complete/Ram2026/Proposition3_24.lean`) checks the counterexample on `𝓧 = Unit`,
  `Q = δ_()`, `α = 1/2`. The round proved the statement with the hypothesis `∀ ω, 1 ≤ τ ω` of the
  paper as `proposition_3_24_of_one_le`, in the same file.
- **Found:** round of 2026-12-04, slot 1 (chap:rates).
- **Decision:** 2026-12-04, the user: add the hypothesis `hτ1 : ∀ ω, 1 ≤ τ ω` of
  [Ram26, Definition 2.1] to `proposition_3_24`, right after `hτ`. The proof of
  `proposition_3_24_of_one_le` became the proof of `proposition_3_24`, and the lemma was removed;
  the counterexample stays, to show that the hypothesis is needed. The relation stays `hasPart`.
  Applied in the commit `fix(statements): add τ ≥ 1 to Proposition 3.24 (3.17)`, with the
  regenerated challenge `comparator/Challenge_proposition_3_24.lean`.

[Ram26] A. Ramdas, *A complete characterization of sequential testability and change
detectability in i.i.d. models*, arXiv:2609.05752v2.
