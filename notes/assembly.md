# The assembly chapter: design decisions

Round of 2026-12-04, slot 2: Example 3.11, Propositions 3.14, 3.15, 3.17, 3.18, Lemma 3.16 and
Example 3.21 of [Ram26] (`chap:assembly`).

- **From scores to certificates without Theorem 3.1.** The paper concludes Propositions 3.14,
  3.15, 3.17 and 3.18 through condition (vi) of Theorem 3.1 (countably many separating bounded
  scores), whose proof goes through e-processes. Here `Ram2026/ScoreCertificates.lean` proves the
  implication (vi) ⇒ (iv) directly, by the amplification of Remark 3.13: the event that the sum of
  a score over `k` independent blocks exceeds `k δ / 2` has null probability at most `1/4` and
  probability at least `3/4` under every `Q` with `𝔼_{Q^n} h ≥ δ` (Hoeffding's inequality,
  LMLExplore's `measureReal_le_abs_sum_sub_integral_le`, on the blocks `seqBlock`). The event uses
  `k n + 1` observations, the last one unused, so that its length is at least 1 even when `n = 0`.
  The chapter therefore does not wait on Theorem 3.1.
- **Proposition 3.15** is proved directly, not from Proposition 3.14: the sets `{Q | 𝔼_{Q^n} h > 0}`
  of the subbase of Proposition 3.14 need not be weakly open, so weak Lindelöfness does not give
  Lindelöfness in that topology. The proof uses the weakly open sets of continuous scores, with
  Mathlib's `ProbabilityMeasure.continuous_pi` and LMLExplore's second countability of the weak
  topology.
- **Proposition 3.17.** The paper builds the scores from the kernel `1{x = y}` and assembles them
  through Proposition 3.15 on the discrete topology. Here the scores are explicit and countable
  from the start: `c - ∑_{(z, a) ∈ F} (1{x = z} - a) (1{y = z} - a)`, indexed by a finite set `F` of
  points with rational weights and a rational `c`, kept when `c ≤ ∑ (P {z} - a)²` on the null.
  The `ℓ¹` distance of the statement is Tau Ceti's `tvDist` (`tvDist_eq_tsum_abs_singleton`).
- **Proposition 3.18.** The paper uses a countable characteristic kernel `∑ 2^{-j} f_j(x) f_j(y)`.
  Here compactness of the null gives finitely many bounded continuous functions separating `Q`
  from every law of the null, and the finite feature kernel built from them suffices. The first
  claim holds on any pseudo-metrizable Borel space (`exists_certificate_two_of_isCompact`); only
  the second, through Proposition 3.15, uses the Polish structure.
- **Lemma 3.16** does not use the symmetry `hks` or the positive definiteness `hkpd` of `k`: since
  `0 < r_Q ≤ MMD_k(P, Q)`, `MMD_k²(P, Q) ≥ r_Q²` holds anyway. The frozen statement keeps them;
  the proof carries `@[nolint unusedArguments]` and `set_option linter.unusedVariables false in`.
- No error of the paper was found in this chapter.
