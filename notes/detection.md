# Change detection: design decisions (chap:detection)

Round of 2026-12-04, slot 2: Lemma 4.2, Proposition 4.5, Theorem 4.6, Corollaries 4.15 and 4.19,
Examples 4.14, 4.18 and 4.21 of [Ram26].

- **No auxiliary randomization.** [Ram26, proof of Theorem 4.6] calibrates the restarted
  e-detector with an exponential clock `Γ_t = U_1 + … + U_t` on a product extension. The Lean
  statements use the coordinate filtration of the observations, so the construction uses the
  deterministic clock `Γ_t = t` of [Ram26, Remark 4.13]: `ProbabilityTheory.calibrateDetector ρ D`
  is `(1 - ρ) D_t + ρ t`, an e-detector as a convex combination of two e-detectors, and its
  threshold rule at `γ` rings by `⌈(1 + η) γ⌉`, which gives the upper calibration bound
  `(1 + η) γ + 1` pathwise.
- **The restarted products without conditional expectations.** [Ram26, (4.13)] is a conditional
  optional sampling statement given `𝓕_{k-1}`. `ProbabilityTheory.setLIntegral_stoppedValue_restartBlockProd_le`
  proves the equivalent unconditional statement, the integral over every event of the first `j`
  observations, by induction along the block grid with LMLExplore's independence of the first `t`
  observations and the shifted sequence (`lintegral_mul_comp_shift_iterate`). The mixtures are then
  LMLExplore's `IsEProcessFrom`, and LMLExplore's `isEDetector_shiryaevRoberts` gives the
  e-detector.
- **Bets from Theorem 3.1.** The bets of the restarted detector are those of the proof of
  Theorem 3.1 (`ProbabilityTheory.exists_bets_of_scores`, `exp (g_i)` with `|g_i| ≤ log 2`), with
  weights `2⁻¹ ^ (i + 1)`, instead of the paper's `1 + λ h_m` over rational `λ`. `B_Q = N_i / a` is
  independent of `η`, as in the statement.
- **Delay.** The Lorden delay is bounded pathwise: after any change and any pre-change history,
  the alarm rings at most `N_i σ(y)` observations after the change, where `σ(y)` only depends on
  the post-change sequence `y` (`lordenDelay_calibratedDetector_le_of_hitting`); Wald's bound
  along blocks (LMLExplore's `lintegral_hittingAfter_sum_seqBlock_le`) bounds `𝔼 σ`. The essential
  supremum over histories is bounded by a supremum over all histories.
- **The converse** uses the tests `γ⁻¹ ∑_{t < γ} 𝟙{T ≤ t}` of `γ` observations (the paper uses
  `γ - 1`; the extra observation is not read), and Theorem 3.1 (v) ⇒ (iv). An empty null is
  handled separately: the size of a test is then `⊥`.
- **Corollary 4.19** uses the bets `1 + ∞ 𝟙_{B_m}`, e-variables since `B_m` is null under the null.
  The detector is infinite from the end of the first post-change block in which `B_m` occurs, so
  the delay is at most `2 n_m / Q^{n_m}(B_m)` for every `γ` (Wald's bound with level `1`). The
  paper uses bounded bets `1 + ℓ 𝟙_{B_m}` with weights of order `ℓ⁻²` and waits for three
  successes, for `3 n_m / Q^{n_m}(B_m)`.
- **Corollary 4.15** reuses the bet of [Ram26, proof of Proposition 3.10], now the lemma
  `exists_bet_of_testSize_lt` of `Ram2026/Proposition3_10.lean`, as the single component of the
  restarted detector.
- **Example 4.21.** `Γ(Q) = 0` is proved through the effective null: `P_k^n = 2^n Q^n` restricted
  to the event `E_k` that every observation has bit `k` equal to `1`, the events `E_k` are pairwise
  independent under `Q^n`, so `P_k^n(A) → Q^n(A)` for every `A` by Bessel's inequality
  (`ProbabilityTheory.tendsto_measureReal_inter_of_pairwise`, library-shaped, in
  `ForLMLExplore/Probability/Independence/PairwiseLimit.lean`), and the effective null is closed
  under setwise convergence. The paper uses the `L²` convergence of averages of the densities. The
  alarm family is the paper's, with the selector `J = ⌊1 / U_1⌋ - 1` and its probabilities as the
  weights.
- **Example 4.18.** A law `Q` on `[0, 1]` with `Q²(X_1 ≠ X_2) = 0` takes only the values `0` and
  `1` (`Q(s) Q(sᶜ) = 0`), so it is a point mass by Mathlib's `IsZeroOneMeasure.exists_eq_dirac` on
  a standard Borel space. The delay is computed with the geometric number of pairs inspected,
  which gives exactly the paper's `2 / β_Q`.
- **Unused hypotheses.** `proposition_4_5` does not use that the members of the null are
  probability measures; the frozen statement keeps the hypothesis.
