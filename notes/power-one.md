# Power-one testing: design decisions (chap:power-one)

Round of 2026-12-04, slot 1: Theorem 3.1, Corollaries 3.2 and 3.6 of [Ram26].

- **The e-process of (vi) ⇒ (iii) is a time mixture, not an offset average.** [Ram26] averages,
  for each bet `1 + λ h_m`, the products over the blocks of the `N_m` offsets, and mixes the
  averages over `(m, λ)`. The formalization uses instead the time mixture
  (`ProbabilityTheory.timeMixture`) of the bets of the countable family
  (`ProbabilityTheory.familyBet`), the construction of LMLExplore's
  `BipolarRate/AttainsRate.lean`, whose bets are private there; the public copy is
  `ForLMLExplore/EValues/BipolarRate/FamilyBet.lean`. It tends to `∞` because
  `liminf (1/n) log E_n ≥ (1/N) 𝔼 log G > 0`, and Wald's bound along the blocks of one bet
  gives Corollary 3.2. R7 asks for the same construction to be public in LMLExplore; a port
  merges the two.
- **The bets are `log (1 + h_m / (2 C_m (k + 1)))`, `k : ℕ`**, instead of rational `λ` in
  `(0, -1/inf h_m)`: they are bounded by `log 2` and the factors are at least `1/2`, and
  `log (1 + u) ≥ u - 2 u²` for `u ≥ -1/2` gives a positive drift for `k` large.
- **The reduced clock of (vi) ⇒ (viii) is `t_k = ⌊√k⌋²`**, with the product of the family bets
  on the blocks `[j², (j + 1)²)` of observations (`ProbabilityTheory.sqBlockProd`), instead of
  the interleaving `t_k = ∑ i, ⌊k / (2^i N_i)⌋ N_i` of [Ram26]. Each block is independent of
  the observations before it, so the product is a test supermartingale on the sampled
  filtration; it tends to `∞` by Borel–Cantelli, since the bets of `n` observations are below
  `2` with summable probabilities (LMLExplore's `tsum_measure_sum_seqBlock_lt_mul_ne_top`).
- **Thresholds `τ ≥ 1`.** The paper's tests are at least `1` because `E_0 ≤ 1 < 1/α` under the
  null; the Lean tests take `max τ 1`, which rejects on the same event, so no argument about
  `E_0` is needed (and the empty null needs no special case).
- **(vii) ⇒ (vi)** reads the kernel of degree `n` on `n + 1` observations, so that the degrees
  are at least `1` as (vi) asks, also for kernels of degree `0`.
- **Corollary 3.6, (iv) ⇒ one-observation events.** A finite-block event lies in the σ-algebra
  of countably many rectangles (`MeasurableSet.exists_countable_measurableSet_generateFrom_pi`);
  the finite intersections of their sides are the countable family, by the π-λ theorem.

No error of the paper was found in these proofs.

[Ram26] A. Ramdas, *A complete characterization of sequential testability and change
detectability in i.i.d. models*, arXiv:2609.05752v2.
