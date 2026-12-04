# Sharp detection rates: design decisions (chap:detection-rates)

Round of 2026-12-04, slot 4: Proposition 4.7 of [Ram26]. Theorem 4.8 and Corollaries 4.9, 4.10
wait for Theorem 4.6 (chap:detection) and for Theorem 3.23, Propositions 3.25 and 3.27
(chap:rates).

- **Proposition 4.7 goes through the Wald inequality at the bipolar rate, not through renewal.**
  [Ram26] restarts the alarm after each false alarm, bounds the probability under the null that
  `k` runs end by time `n`, and applies the law of large numbers to the run lengths under `Q`.
  Formalizing this needs the independence of the successive run lengths (a strong Markov property
  of i.i.d. sequences at stopping times) and the law of large numbers for them. The fixed-horizon
  bounds already give, by summation by parts, `𝔼_P[ρ ^ T 𝟙{T < ∞}] ≤ ρ / ((1 - ρ) γ)` for every
  null `P` (`MeasureTheory.setLIntegral_pow_toNat_le_div`, the Laplace bound (4.26) of the paper's proof
  with `ρ = e^{-λ}`), so that `Y = γ (1 - ρ) / ρ · ρ ^ T` is an e-variable at the stopping time
  `T`. LMLExplore's `ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate` gives
  `𝔼_Q log Y ≤ Γ(Q) 𝔼_Q T`, which is the paper's bound
  `Γ(Q) μ ≥ log γ + log (e^λ - 1) - λ μ` directly
  (`ProbabilityTheory.log_add_log_add_mul_log_le_mul_bipolarRate`). The optimization over `ρ` is
  the paper's: `ρ = (μ - 1) / μ` for `μ > 1`, `ρ → 0` for `μ = 1`.
- **Proposition 3.24 is not used.** The blueprint of phase 1 had `\uses{prop:3-24}` for
  Proposition 4.7; neither the paper's proof nor the Lean proof uses it, so Proposition 4.7 does
  not wait for chap:rates. The `\uses` now lists the lemmas of the Lean proof.
- **Generality of the library form** (`ForLMLExplore/EValues/InformationBound/AlarmTime.lean`):
  any stopping time of `Filtration.piLT`, the false-alarm bounds for every `n` (an alarm time of
  the paper is at least `1`, so the case `n = 0` is free, `measure_le_div_of_isAlarmTime`),
  `γ > 0` instead of `γ ≥ 1`, `T ≥ 1` only almost surely under `Q` (for `μ ≥ 1`), and the
  asymptotic bound also for `Γ(Q) = 0`, where it says `𝔼_Q T_γ / log γ → ∞`. The headline
  statements keep the paper's hypotheses (they are frozen); `0 < Γ(Q)` of
  `proposition_4_7_asymptotic` is unused.
- **The Lorden delay.** The asymptotic form of the library bounds `𝔼_{Q^∞} T_γ / log γ`; the
  paper's form follows from `J_Q(T) ≥ 𝔼_{Q^∞} T`, the term `ν = 1` (no pre-change observation) of
  the robust Lorden delay (`Ramdas2026Complete.lintegral_le_lordenDelay`), which needs a nonempty
  null, a consequence of `Γ(Q) < ∞`.
- **Placement.** The round of slot 1 claimed `ForLMLExplore/EValues/BipolarRate/`, so the library
  file went to `ForLMLExplore/EValues/InformationBound/`; a port puts it next to
  `EValues/BipolarRate/StoppingTime.lean`, whose Wald inequality it applies.

## Theorem 4.8 (round of 2026-12-04, slot 3)

- **Claim.** Theorem 4.8 alone: it needs Theorems 3.23 and 4.6 and Proposition 4.7, all proved.
  Corollaries 4.9 and 4.10 need Propositions 3.27 (ii), (iii) and 3.25, which the round of slot 1
  had claimed, so they stay for later.
- **(ii) ⇒ (i) without the law of large numbers, and without Proposition 3.24.** [Ram26] restarts
  `T_m`, takes the events `{T_m^(1) + ⋯ + T_m^(k) ≤ n}` and applies the law of large numbers to the
  run lengths under `Q` ("as in Proposition 3.24"). The Lean proof uses neither the law of large
  numbers nor the converse of Proposition 3.24 (which slot 1 had claimed). The bet on `n`
  observations restarts the alarm `T_k`, capped at `q k`, each time it rings (LMLExplore's
  `ProbabilityTheory.restartTime`), and pays `k / q` per completed run and `ρ = (q - 1) / q` per
  observation, with a factor `1 / (n + 1)`: `(n + 1)⁻¹ (k / q) ^ N_n ρ ^ n`. It is an e-variable
  because it is at most the average over `j ≤ n` of the products of the first `j` payoffs on the
  event that they end by time `n`, each an e-variable by LMLExplore's
  `ProbabilityTheory.isEVar_indicator_restartPayoff`, the payoff `(k / q) ρ ^ min(T, qk)` having
  null mean at most `(k / q) ((q - 1) / k + ρ ^ {qk}) ≤ 1` by the Laplace bound of Proposition 4.7.
  Its expected logarithm under `Q` is linear in `𝔼 N_n`, and Wald's identity at the first run that
  ends after `n` gives `n + 1 ≤ 𝔼 min(T, qk) (1 + 𝔼 N_n)` (the elementary renewal bound). So
  `(1/n) 𝔼_Q log → log (k / q) / μ_k + log ρ`, which with `q = ⌈μ_k⌉ + 1` is at least
  `(log k - log (μ_k + 2) - 1) / μ_k`, the paper's (4.24) with `μ + 2` for `μ`.
- **The cap.** `restartTime` takes rounds of finite duration, so the alarm is capped at `M = q k`;
  the cap costs `ρ ^ M ≤ e^{-k} ≤ 1 / k` in the null mean, absorbed by paying `k / q` instead of
  `k / (q - 1)` per run. No union bound over the runs is needed.
- **Where.** The restart count, the renewal bound and the e-variable are library-shaped:
  `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`. The choice of the parameters, the
  bounded bets of `HasRateRecovery` and the asymptotics are in `Ram2026/Theorem4_8.lean`.
- **(i) ⇒ (iii).** The detector of Theorem 4.6 (`Ramdas2026Complete.calibratedDetector`) built on
  the recovering bets themselves, not on the e-process of Lemma 3.22: each bet of positive mean
  `a` on `m` observations gives `J_Q(T_γ) ≤ (m / a) log γ + O(1)` by
  `Ramdas2026Complete.lordenDelay_calibratedDetector_le`, and `Γ(Q) = sup a / m`. The lower bound
  is Proposition 4.7 (asymptotic form) when `Γ(Q) < ∞`, and trivial when `Γ(Q) = ∞`. The
  hypothesis `Γ(Q) > 0` is used only in (ii) ⇒ (i).
- **Degenerate cases.** An empty observation space has no alternative; against the empty null,
  `Γ = ∞` and the constant bets `e^j` recover it (`Ramdas2026Complete.hasRateRecovery_empty`).

## Corollaries 4.9 and 4.10 (round of 2026-12-04, slot 1)

- **Corollary 4.9 is Theorem 4.8 for a profile.** The two halves of the proof of Theorem 4.8 are
  now stated for a profile `r` in place of `Γ`: `Ramdas2026Complete.exists_detector_of_le_iSup`
  (bets whose rates dominate `r` give a calibrated detector with delay `(1 + o(1)) log γ / r(Q)`)
  and `Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_limsup_le` (a fixed-horizon valid family
  with this delay gives such bets, by the restarted alarm bets). The Theorem 4.8 forms are
  one-line specializations, with `Γ ≥ sup` of the bets by (3.6) for rate recovery. The paper
  proves Corollary 4.9 "as Theorem 4.8, with Proposition 3.27"; the Lean proof does not use
  Proposition 3.27, nor the hypothesis `r ≤ Γ` of the statement (which makes the delay bound sharp
  by Proposition 4.7, but is not needed for the equivalences).
- **Corollary 4.10** is Proposition 3.25 (rate recovery, and `Γ = Φ` on a Polish space) and
  Theorem 4.8, (i) ⇒ (iii). The case of a weakly compact null disjoint from `𝒬` needs `Φ > 0` on
  `𝒬`: `ProbabilityTheory.klInf_pos_of_isCompact`
  (`ForLMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean`), since the lower semicontinuous
  `P ↦ KL(Q, P)` attains its infimum on the compact null at some `P₀ ≠ Q`. A port puts it in
  LMLExplore's `EValues/BipolarRate/WeakSemicontinuity.lean`, next to
  `lowerSemicontinuous_klInf_of_isCompact`.
