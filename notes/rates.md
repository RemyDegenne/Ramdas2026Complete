# Simultaneous optimal growth: design decisions (chap:rates)

Round of 2026-12-04, slot 1: Lemma 3.22, Theorem 3.23, Corollary 3.26, Proposition 3.24 (3.18) and
Proposition 3.27 (i) of [Ram26].

- **The e-process of Lemma 3.22 is the paper's offset construction**, not the time mixture of
  `ProbabilityTheory.timeMixture` used for Theorem 3.1 (`notes/power-one.md`): the expected sample
  size (3.11) asks for a mixture weight `w_j` that does not depend on the time, which the time
  mixture's weights `1 / (n (n + 1))` do not give. The product of a bet over the blocks of an
  offset `s` is a test supermartingale on the clock `s + k m`; it is lifted to the filtration of the
  observations, `0` off the block ends, by LMLExplore's `IsEProcess.extend`, and averaged over the
  offsets (`ProbabilityTheory.offsetBlockBet`). The cash-hedged mixture is
  `ProbabilityTheory.expBlockMixture`, in `ForLMLExplore/EValues/BipolarRate/OffsetBlockBet.lean`.
- **The weights are `w_j = 2^{-(j+1)} exp (-N_j B_j)` with `N_j = ⌈2^j B_j^6⌉`**, instead of the
  paper's `N_j = ⌈j² (m_j + B_j)⁴⌉` and `ω_j = 2^{-j} exp (-N_j B_j)`. With `exp (-y) ≤ 6 / y³`,
  Hoeffding's inequality bounds the probability that the bet `j` exceeds `2^{-(j+1)} e^{n (r + ε)}`
  at time `n > N_j` by `48 ε^{-6} n^{-2} 2^{-j}`, summable over `j` and `n` at once, which avoids
  the geometric series of the paper's argument. The upper bound on the growth is then
  Borel–Cantelli over the times `n`, for the union over `j` of the bad events.
- **Lemma 3.22 for any probability measure `Q`.** The statement is for every probability measure,
  as in the paper; the integrability of the bets comes from their boundedness, so no hypothesis on
  `Q` is needed.
- **The binary bets of an event** (`Ramdas2026Complete.exists_isBoundedBet_lt_integral_log_of_lt_klPlus`,
  in `Ram2026/BoundedBet.lean`) are indexed by `Option (ℕ ⊕ ℚ)`: the constant `1`, the bets
  `1 + L 𝟙_A` (only when `π_m(A) = 0`, otherwise the constant `1`), and the bets
  `(b / a) 𝟙_A + ((1 - b) / (1 - a)) 𝟙_Aᶜ` (only when `0 < a < b < 1`). Only the inequality
  `kl₊ ≤ sup` is proved, by continuity of the expected log payoff in `b` at `b = Q^m(A)`; the
  reverse inequality is not needed, since every bounded bet has rate at most `Γ`.
- **Theorem 3.23 (iv) ⇒ (ii)** uses the truncated logarithms `truncLog k ((1 + E_n) / 2)` of
  LMLExplore (`ENNReal.truncLog`, `eintegral_le_of_forall_min_le`,
  `eintegral_min_log_le_integral_truncLog_sub`), which give countably many bounded bets, independent
  of `Q`, whose rates dominate the lower expected growth rate of any e-process
  (`Ramdas2026Complete.exists_isBoundedBet_growthRate_le_iSup`). The same lemma gives Proposition
  3.27 (i).
- **Theorem 3.23 (iii) ⇒ (i)** uses the events `{E_n ≥ e^{n r}}` for all `n ≥ 1` and `r ∈ ℚ` (not
  only `r > 0`), indexed through a surjection from `ℕ`; the events with `r ≤ 0` do no harm.
- **Proposition 3.24 (3.17)** needs the hypothesis `τ ≥ 1` of [Ram26, Definition 2.1], which the
  frozen Lean statement missed; the user added it on 2026-12-04, see
  `notes/statement-corrections.md`. The proof is Wald's inequality; `τ ≥ 1` gives `𝔼 τ ≥ 1` for
  the case `Γ(Q) = ∞`.
- **Proposition 3.24 (3.18)** takes the threshold tests `inf {n ≥ 1 | E_n ≥ 1/α}` of the e-process
  of Lemma 3.22; they are level-`α` tests since they stop after the hitting time from `0`. The
  lower bound is LMLExplore's `toENNReal_log_inv_div_bipolarRate_le_lintegral` at every level, the
  upper bound (3.11) for every bet of positive mean.
- **Left for later rounds:** the converse of Proposition 3.24 and (2) ⇒ (1) of Corollary 3.28, which
  need the tests repeated on fresh portions of the sequence; Proposition 3.25; Proposition 3.27 (ii)
  and (iii).

No error of the paper was found in these proofs.

[Ram26] A. Ramdas, *A complete characterization of sequential testability and change
detectability in i.i.d. models*, arXiv:2609.05752v2.
