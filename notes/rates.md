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

Round of 2026-12-04, slot 1 (second round on chap:rates): Proposition 3.25 (a), (b) and its compact
case, Proposition 3.27 (ii) and (iii).

- **Oracle processes on countable classes.** [Ram26] takes them from the point-alternative result
  of Ram and Ramdas; here `Ramdas2026Complete.hasRateRecovery_of_countable` takes countable rate
  recovery on any countable class from LMLExplore's
  `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_countable` (through the third
  condition of `exists_attainsBipolarRate_tfae`, whose bounded functions `g` give the bets `e^g`),
  and Theorem 3.23 makes it a cash-hedged process.
- **Mixtures (3.22) are not built by hand**: the closure of attainable profiles under countable
  suprema, Proposition 3.27 (i), already gives a cash-hedged process whose rate dominates every
  member of a countable family (`exists_isCashHedged_forall_growthRate_le`). Patching a countable
  deficit set is a mixture of two (`exists_isCashHedged_growthRate_le_of_countable`).
- **Scalar optima of (iii)**: the suprema and infima over cash-hedged processes are approached by
  sequences (`exists_seq_tendsto_sSup`, `exists_seq_tendsto_sInf` in `EReal`), and one mixture
  dominates the whole sequence. The case `Δ* = ∞` of the paper needs no separate argument.
- **Proposition 3.25 (a) without Lindelöf's theorem**: the family is indexed by a center `R` of the
  countable dense set, a radius `1 / (k + 1)` and a rational level `r`, with a bet whose payoff
  exceeds `r` on the whole ball when one exists. The payoffs are Lipschitz in total variation,
  `|𝔼_{Q^m} log g - 𝔼_{R^m} log g| ≤ B m d_TV(Q, R)`.
- **Proposition 3.25 (b) with boxes instead of Csiszár's bound.** The weak neighbourhoods are boxes
  `|∫ f_i dR - ∫ f_i dQ| ≤ ε` of finitely many bounded continuous functions
  (`ProbabilityTheory.exists_forall_lt_klInf_of_lowerSemicontinuousAt`, by LMLExplore's
  contradiction argument), whose null probabilities LMLExplore's
  `ofReal_exp_mul_measure_pi_le_one` bounds by `e^{-n c}`; this replaces the nonasymptotic Sanov
  bound for convex sets. Second countability of the weak topology is LMLExplore's
  `instSecondCountableTopologyProbabilityMeasure` (separable pseudo-metrizable spaces), and the
  countable subcover `TopologicalSpace.isOpen_iUnion_countable`. The bets are
  `1/2 + (1/2) e^{n c} 1_A` (`exists_isBoundedBet_sub_log_two_le`), with the weak law of large
  numbers `one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le` on the boxes of half width.
Round of 2026-12-04, slot 2 (third round on chap:rates): the converse of Proposition 3.24 and
Corollary 3.28, which complete the chapter.

- **The converse without the law of large numbers.** [Ram26] repeats the test `τ_α` at the levels
  `e^{-ℓ}` on fresh portions of the sequence and applies the law of large numbers to the
  completion times. Here the tests at the levels `1/k` are alarm times with
  `P^∞(τ ≤ t) ≤ P^∞(τ < ∞) ≤ 1/k ≤ t / k`, and the restarted alarm bets of the proof of Theorem 4.8
  (`Ramdas2026Complete.restartedAlarmWealth`, in `Ram2026/Theorem4_8.lean`, see
  `notes/detection-rates.md`) apply as they are: their expected logarithm is bounded through
  Wald's identity, and at a large `k`, with `q = ⌈𝔼_Q τ_{1/k}⌉ + 1`, they reach
  `(log k - log (𝔼_Q τ_{1/k} + 2) - 1) / 𝔼_Q τ_{1/k}`. The plan of the previous round (bets on the
  events `{S_k ≤ N}` and a weak law for the restarted rounds) was not needed.
- **One lemma for both directions (2) ⇒ (1).** `exists_isBoundedBet_le_iSup_of_restartedAlarm`
  states the restart argument for any family of alarm times `T_k`, `k ≥ 2`, with
  `P^∞(T_k ≤ t) ≤ t / k`. From it, `exists_isBoundedBet_le_iSup_of_isLevelStoppingTime` gives bets
  dominating any positive profile `r` from tests with `limsup 𝔼_Q τ_α / log (1/α) ≤ 1 / r(Q)`:
  with `r = Γ` and `hasRateRecovery_of_le_iSup` it is the converse of Proposition 3.24, and with
  Proposition 3.27 (i) it is Corollary 3.28 (2) ⇒ (1). `Proposition3_24.lean` imports
  `Theorem4_8.lean` for the restarted alarm bets.
- **Duplication left for a cleanup.** In the same round, slot 1 stated the detection form of the
  argument for a profile, `exists_isBoundedBet_le_iSup_of_limsup_le` in `Theorem4_8.lean` (alarms
  with fixed-horizon ARL validity and Lorden delays), with the restart argument inline. It is
  `exists_isBoundedBet_le_iSup_of_restartedAlarm` for the alarms `T_k` at the integer scales, with
  `𝔼_Q T_k ≤ J_Q(T_k)`. A later round can move `exists_isBoundedBet_le_iSup_of_restartedAlarm`
  into `Theorem4_8.lean` (or a file of the restarted alarm bets that both import) and derive the
  detection form from it; this round left `Theorem4_8.lean`, claimed by slot 1, unchanged.
- **Tests take values at least `1`.** The statements of the converse and of Corollary 3.28 do not
  ask `τ ≥ 1`; for a nonempty null and `α < 1`, it follows: the event `τ = 0` is in the trivial
  σ-algebra `piLT 0`, and `τ = 0` everywhere would give size `1`
  (`one_le_of_isLevelStoppingTime`). The empty null has `Γ = ∞` and is recovered by the constant
  bets `e^j` (`hasRateRecovery_empty`).
- **(1) ⇒ (3) of Corollary 3.28** is the upper bound of the proof of `proposition_3_24_sharp`,
  now the lemma `exists_isCashHedged_limsup_le` for any bets, with `1 / s(Q)` for
  `s(Q) = sup_j (1 / m j) 𝔼 log (g j)`; `proposition_3_24_sharp` uses it with `s = Γ`.
- **Corollary 3.28 does not use `r ≤ Γ`**: attainability, the tests of (2) and the threshold tests
  of (3) are equivalent for every profile `r > 0` on `𝒬`.

No error of the paper was found in these proofs.

[Ram26] A. Ramdas, *A complete characterization of sequential testability and change
detectability in i.i.d. models*, arXiv:2609.05752v2.
