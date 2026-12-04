# Blueprint outline: A complete characterization of sequential testability and change detectability in i.i.d. models

A. Ramdas, arXiv:2609.05752v2 (`[Ram26]`). Main text, Sections 2–5; the paper has no appendix.
Not formalized: the remarks, Example 3.29 (it rests on Theorem 1 of Lalley and Nobel, an external
indistinguishability theorem), the numerical and order-of-magnitude asides, and alarms with
auxiliary randomization (by [Ram26, Remark 4.13] the deterministic clock suffices for every
construction, so the converse directions are stated for non-randomized alarms, a special case).

## Modelling

- Observations in a measurable space `𝓧`; null `Pcal` and alternatives `Qcal : Set (Measure 𝓧)`
  with every member a probability measure (hypotheses `hP`, `hQ`). i.i.d. laws are Mathlib's
  `Measure.infinitePi (fun _ : ℕ ↦ R)` on `ℕ → 𝓧`; `n`-sample laws `Measure.pi` on `Fin n → 𝓧`.
- Filtration: LMLExplore's `Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)` (time `n` has seen the first `n`
  observations, the paper's `𝓕_n`). Sequential tests: `IsLevelStoppingTime` with `τ ≥ 1`;
  e-processes: `IsEProcess` for `iidNull Pcal`; e-detectors: `IsEDetector` with `D 0 = 0`;
  threshold rules: Mathlib's `hittingAfter … 1`.
- Rates: `Γ(Q)` is LMLExplore's `bipolarRate Q Pcal` (defined with all e-variables; the paper's
  bounded factors give the same value), `Φ(Q)` is `klInf Q Pcal`, both in `EReal`; expected logs use
  Statlib's `∫ᵉ`; `1/Γ` is `(bipolarRate Q Pcal).toENNReal⁻¹` (`1/∞ = 0`).
- New definitions (`Ram2026/Defs.lean`): `nullSize` (`π_n`), `testSize`, `HasPowerOneTest`,
  `HasFiniteBlockCertificates` (Theorem 3.1 (iv), the form other results refer to),
  `IsBoundedEstimable`, `IsBoundedBet` (`𝒢_m`), `klPlus`, `HasRateRecovery` ((3.15)),
  `centeredKernel`, `mmdSq`, `growthRate`, `IsCashHedged`, `IsAttainableProfile`, `IsBlockMixture`,
  `blockHull` (weak-* closed convex hulls as functionals approximated on finite families of
  bounded measurable functions), `hullTVDist`, `appendSeq`, `robustARL`, `IsAlarmTime`,
  `IsOptionallyARLValid`, `IsFixedHorizonARLValid`, `lordenDelay` (the ess sup of the conditional
  delay, written through Fubini as an ess sup over pre-change histories of an integral over the
  post-change observations), `IsCalibratedARL`.
- Families of alarms are indexed by real scales `γ ≥ 1` (`γ → ∞` is `atTop` on `ℝ`); levels of
  test families by real `α ∈ (0, 1)`.

## Part I: one chapter per area

| Chapter | Results | Lean files | Depends on |
|---|---|---|---|
| `chap:power-one` | Lemma 2.3 (proved), Theorem 3.1, Corollaries 3.2, 3.6 | `Lemma2_3`, `Theorem3_1`, `Corollary3_2`, `Corollary3_6` | `lem:block-mixture`, `lem:block-events` |
| `chap:geometry` | Proposition 3.8, Corollary 3.9, Proposition 3.10 | `Proposition3_8`, `Corollary3_9`, `Proposition3_10` | Theorem 3.1 (Corollary 3.9 only) |
| `chap:assembly` | Example 3.11, Propositions 3.14, 3.15, 3.17, 3.18, Lemma 3.16, Example 3.21 | `Example3_11`, `Proposition3_14`, `Proposition3_15`, `Lemma3_16`, `Proposition3_17`, `Proposition3_18`, `Example3_21` | definitions only |
| `chap:rates` | Lemma 3.22, Theorem 3.23, Propositions 3.24, 3.25, 3.27, Corollaries 3.26, 3.28 | `Lemma3_22`, `Theorem3_23`, `Proposition3_24`, `Proposition3_25`, `Corollary3_26`, `Proposition3_27`, `Corollary3_28` | `lem:block-mixture` |
| `chap:detection` | Lemma 4.2, Proposition 4.5, Theorem 4.6, Corollaries 4.15, 4.19, Examples 4.14, 4.18, 4.21 | `Lemma4_2`, `Proposition4_5`, `Theorem4_6`, `Corollary4_15`, `Corollary4_19`, `Example4_14`, `Example4_18`, `Example4_21` | Theorem 3.1, Proposition 3.10, `lem:restart` |
| `chap:detection-rates` | Proposition 4.7, Theorem 4.8, Corollaries 4.9, 4.10 | `Proposition4_7`, `Theorem4_8`, `Corollary4_9`, `Corollary4_10` | `chap:rates`, `chap:detection` |
| `chap:applications` | Examples 5.1–5.3 | `Example5_1`, `Example5_2`, `Example5_3` | Corollary 3.6 (statement) |

## Part II: `chap:prerequisites`

`lem:block-events` (rejection events of a stopping time as finite-block events),
`lem:block-mixture` (block-offset averages of block bets, countable mixtures, strong law along
blocks: LMLExplore's `isEVar_seqBlockProd`, `timeMixture`, `isEProcess_tsum_mul`, the private
`familyBet` machinery of `BipolarRate/AttainsRate.lean`), `lem:restart` (restarted e-processes as
e-detectors: `isEDetector_shiryaevRoberts`, `IsEProcessFrom`).

## Areas

Four areas can start at once: `chap:power-one`, `chap:geometry` (Propositions 3.8 and 3.10),
`chap:assembly` and `chap:rates`; `chap:applications` is independent too. `chap:detection` waits
for Theorem 3.1 and `chap:detection-rates` for `chap:rates` and `chap:detection`.
