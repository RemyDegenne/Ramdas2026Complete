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
