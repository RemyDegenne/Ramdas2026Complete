# Paper roadmap: A complete characterization of sequential testability and change detectability in i.i.d. models

Paper: RemyDegenne/Ramdas2026Complete · LMLExplore 7e956c406b0c · LMLRoadmaps 942eb2f42a39 · Refreshed 2026-12-04

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Sequential tests at a level, e-processes and their threshold tests | exists | `ProbabilityTheory.IsLevelStoppingTime` | – | |
| R2 | The intrinsic growth rate, the KL projection and the upper bounds on growth | exists | `ProbabilityTheory.bipolarRate` | – | |
| R3 | One e-process attaining the rate on countable and dominated classes | exists | `ProbabilityTheory.exists_attainsBipolarRate_tfae` | – | |
| R4 | E-detectors, Shiryaev–Roberts and CUSUM | exists | `ProbabilityTheory.IsEDetector` | – | |
| R5 | Power-one testing: the finite-block characterization, logarithmic expected sample sizes, simple nulls | target | EValues 6.2 | PR #781 | `Ram2026/Lemma2_3.lean`, `Ram2026/Theorem3_1.lean`, `Ram2026/Corollary3_2.lean`, `Ram2026/Corollary3_6.lean`, `ForLMLExplore/EValues/BipolarRate/FamilyBet.lean`, `ForLMLExplore/EValues/PowerOne/FiniteBlock.lean`, `ForLMLExplore/MeasureTheory/MeasurableSpace/CountableGenerators.lean` |
| R6 | Simultaneous attainment of the intrinsic rate: rate recovery by events and bets, sharp expected stopping times, the raw KL projection | target | EValues 6.1 | proved | `Ram2026/BoundedBet.lean`, `Ram2026/Lemma3_22.lean`, `Ram2026/Theorem3_23.lean`, `Ram2026/Proposition3_24.lean`, `Ram2026/Corollary3_26.lean` |
| R7 | The countable block-bet e-process with a cash reserve, everywhere finite, with its expected-sample-size bound | refactor | `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup` | PR #782 | `ForLMLExplore/EValues/BipolarRate/OffsetBlockBet.lean`, `Ram2026/Lemma3_22.lean` |
| R8 | Rate recovery for alternatives separable in total variation or with lower semicontinuous KL projection; attainable rate profiles | staged | S1 | proved | `Ram2026/Proposition3_25.lean`, `Ram2026/Proposition3_27.lean`, `Ram2026/Corollary3_28.lean`, `ForLMLExplore/EValues/BipolarRate/WeakNeighbourhood.lean` |
| R9 | The fixed-block minimax identity, the geometric characterization and uniform sequential testability | staged | S2 | proved | `Ram2026/Proposition3_8.lean`, `Ram2026/Corollary3_9.lean`, `Ram2026/Proposition3_10.lean`, `ForLMLExplore/EValues/BlockTest.lean` |
| R10 | Countable assembly criteria and two-observation certificates | staged | S3 | proved | `Ram2026/ScoreCertificates.lean`, `Ram2026/Proposition3_14.lean`, `Ram2026/Proposition3_15.lean`, `Ram2026/Lemma3_16.lean`, `Ram2026/Proposition3_17.lean`, `Ram2026/Proposition3_18.lean` |
| R11 | Universal sequential goodness-of-fit, two-sample and independence certificates | staged | S3 | proved | `Ram2026/Example5_1.lean`, `Ram2026/Example5_2.lean`, `Ram2026/Example5_3.lean` |
| R12 | Change detectability: optional-horizon and fixed-horizon ARL validity, the Lorden delay, universality of e-detectors, the characterization by finite-block certificates | staged | S4 | proved | `Ram2026/Lemma4_2.lean`, `Ram2026/Proposition4_5.lean`, `Ram2026/Theorem4_6.lean`, `Ram2026/Corollary4_15.lean`, `Ram2026/Corollary4_19.lean`, `ForLMLExplore/EValues/Detection/Basic.lean`, `ForLMLExplore/EValues/Detection/BlockRestart.lean` |
| R13 | Sharp detection rates: the information lower bound and its attainment | staged | S4 | proved | `Ram2026/Proposition4_7.lean`, `Ram2026/Theorem4_8.lean`, `Ram2026/Corollary4_9.lean`, `Ram2026/Corollary4_10.lean`, `ForLMLExplore/EValues/InformationBound/AlarmTime.lean`, `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`, `ForLMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean` |
| R14 | Examples of assembly: two observations, the countable–cocountable obstruction | paper | | proved | `Ram2026/Example3_11.lean`, `Ram2026/Example3_21.lean` |
| R15 | Examples of detection: mean changes, vacuous ARL comparisons, ordinary ARL | paper | | proved | `Ram2026/Example4_14.lean`, `Ram2026/Example4_18.lean`, `Ram2026/Example4_21.lean` |

## Notes

- R5: EValues 6.2 asks for [Ram26, Theorem 3.1] for i.i.d. data on any measurable space, with the
  equivalent forms listed there, [Ram26, Corollary 3.2] and [Ram26, Corollary 3.6]. The port keeps
  the paper's generality: any null and any alternatives of probability measures, the filtration
  `Filtration.piLT`. `ForLMLExplore/EValues/BipolarRate/FamilyBet.lean` is the private block-bet
  construction of `BipolarRate/AttainsRate.lean` made public, with new lemmas (positivity,
  divergence, summable small bets, the expected hitting time of one bounded member): a port moves
  it into `AttainsRate.lean` as public API rather than duplicating it (see R7). The reduced-clock
  supermartingale of `ForLMLExplore/EValues/PowerOne/FiniteBlock.lean` uses the clock
  `⌊√k⌋²` and blocks `[j², (j + 1)²)`, not the paper's interleaving. PR #781 ports [Ram26,
  Theorem 3.1] (`EValues/PowerOne/FiniteBlock.lean`, and `familyBet` made public in
  `EValues/BipolarRate/AttainsRate.lean`); [Ram26, Corollaries 3.2, 3.6] follow in later pull
  requests of the item, on top of it.
- R6: EValues 6.1's "classes on which one e-process attains the rate" is [Ram26, Theorem 3.23]
  through [EVR26, Note 55]; LMLExplore has (ii) ⇔ (iii) almost surely
  (`exists_attainsBipolarRate_tfae`). The port adds the event form (i) through the one-sided
  binary divergence, the convergence in expectation and the cash reserve. Lemma 3.22, Theorem
  3.23, Corollary 3.26 and Proposition 3.24 are proved; `Ram2026/BoundedBet.lean` holds the
  bounded block bets and the binary bets of an event [Ram26, (3.6), (3.8), (3.9)]. The converse of
  Proposition 3.24 uses the restarted alarm bets of `Ram2026/Theorem4_8.lean` (R13), which a port
  needs first: the tests at the levels `1/k` are alarm times with `P^∞(τ ≤ t) ≤ t / k`.
- R7: the block-bet construction of `BipolarRate/AttainsRate.lean` (`familyBet` and its lemmas) is
  private; [Ram26, Lemma 3.22] needs it public, with `E_n ≥ 1/2`, finiteness everywhere and the
  explicit bound (3.11) on the expected sample size. It is proved with the paper's offset
  construction rather than the time mixture of `familyBet`, whose weights depend on the time:
  `ForLMLExplore/EValues/BipolarRate/OffsetBlockBet.lean` (offset block bets, lifted with
  `IsEProcess.extend`, and their cash-hedged mixture, with its growth rate almost surely and in
  expectation and the bound (3.11)). It does not change `familyBet`; a port adds the file next to
  `AttainsRate.lean`. LMLExplore PR #782 adds it there, as
  `LMLExplore/EValues/BipolarRate/OffsetBlockBet.lean`, from commit `30d4d95` of this repository.
- R8: [Ram26, Proposition 3.27 (i)] is proved (`Ram2026/Proposition3_27.lean`), from Lemma 3.22
  and the bounded bets that dominate the expected growth of an e-process
  (`exists_isBoundedBet_growthRate_le_iSup`, `Ram2026/Theorem3_23.lean`); (ii) and (iii) through
  the closure under countable suprema and the oracle processes of countable classes
  (`hasRateRecovery_of_countable`, from LMLExplore's `exists_isEProcess_attainsBipolarRate_of_countable`).
  Proposition 3.25 is proved: (a) by the Lipschitz bound of expected log payoffs in total
  variation, (b) with LMLExplore's `bipolarRate_eq_klInf_of_lowerSemicontinuousAt`, the second
  countability of the weak topology and the Sanov-type bound `ofReal_exp_mul_measure_pi_le_one`
  on boxes of bounded continuous functions; `ForLMLExplore/EValues/BipolarRate/WeakNeighbourhood.lean`
  holds the boxes, and a port puts the lemma in `EValues/BipolarRate/WeakSemicontinuity.lean`.
  Corollary 3.28 is proved, through the converse of Proposition 3.24 (R6) for a profile `r`.
- R9: `ForLMLExplore/EValues/BlockTest.lean` states the block test of LMLExplore's
  `EValues/BipolarRate/SequentialTest.lean` for a given bet, with a bound on the expected number of
  observations under every alternative of positive mean; a port makes the private lemmas of that
  file public and adds this form there. Propositions 3.8 and 3.10 are proved, and Corollary 3.9
  through condition (vi) of [Ram26, Theorem 3.1], so that its port comes after R5.
- R10: `Ram2026/ScoreCertificates.lean` turns countably many admissible bounded scores into
  finite-block certificates directly, by Hoeffding's inequality on independent blocks
  ([Ram26, Remark 3.13]), so the assembly results do not depend on [Ram26, Theorem 3.1]. The port
  of S3 can state its results with this lemma, before R5. Examples 5.2 and 5.3 (R11) can reach
  their certificates through `hasFiniteBlockCertificates_of_scores` instead of Theorem 3.1.
- R11: the three examples are proved in their files. Examples 5.2 and 5.3 reach the certificates
  through `hasFiniteBlockCertificates_of_integral_ne_zero` (`Ram2026/Example5_2.lean`), which
  applies [Ram26, Theorem 3.1] (vi) ⇒ (iv), proved since `theorem_3_1` is. Example
  5.1 uses Tau Ceti's `MeasurableSpace.exists_countable_isPiSystem_generateFrom`.
- R12: `ForLMLExplore/EValues/Detection/Basic.lean` extends LMLExplore's
  `EValues/EDetector.lean` (e-detectors from bounded stopping times, the threshold rule at every
  stopping horizon, the clock and the calibrated e-detector): a port adds it there.
  `ForLMLExplore/EValues/Detection/BlockRestart.lean` builds the restarted block-bet e-detector on
  LMLExplore's `isEDetector_shiryaevRoberts` and `seqBlockProd`. The definitions of ARL validity
  and of the robust Lorden delay stay in `Ram2026/Defs.lean` until the port of S4.
- R13: [Ram26, Proposition 4.7] is proved, through
  `ForLMLExplore/EValues/InformationBound/AlarmTime.lean`: the fixed-horizon false-alarm bounds make
  `γ (1 - ρ) / ρ · ρ ^ T` an e-variable at the alarm time, and LMLExplore's Wald inequality at the
  bipolar rate (`ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate`) bounds its expected
  logarithm, instead of the paper's renewal argument. A port puts the file next to
  `EValues/BipolarRate/StoppingTime.lean` (as `EValues/BipolarRate/AlarmTime.lean`). [Ram26,
  Theorem 4.8] is proved; its converse uses
  `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`: the number of completed rounds of
  a round restarted at its end (`ProbabilityTheory.restartCount`, on top of LMLExplore's
  `ProbabilityTheory.restartTime`), the elementary renewal bound by Wald's identity, and the bet
  `(n + 1)⁻¹ c ^ N_n ρ ^ n` of a restarted alarm, an e-variable. A port puts it next to
  `Probability/ProductMeasure/Restart.lean` and `EValues/Null/PrefixBet.lean`. [Ram26, Corollary
  4.9] is proved as Theorem 4.8 for a rate profile (`exists_detector_of_le_iSup`,
  `exists_isBoundedBet_le_iSup_of_limsup_le`, `Ram2026/Theorem4_8.lean`), and [Ram26, Corollary
  4.10] from Proposition 3.25 and Theorem 4.8, with
  `ForLMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean`: the KL projection is positive
  outside a weakly compact null (`ProbabilityTheory.klInf_pos_of_isCompact`); a port adds it to
  `EValues/BipolarRate/WeakSemicontinuity.lean`.
- R15: two library-shaped helpers of these examples have no row yet:
  `ForLMLExplore/Probability/Independence/PairwiseLimit.lean` (pairwise independent events are
  asymptotically independent of every event, by Bessel's inequality; Example 4.21) and
  `ForLMLExplore/MeasureTheory/Constructions/PiUnique.lean` (product measures over a one-element
  index type; Example 4.14). The next refresh tags them.
- Items are split along the areas of the blueprint (`notes/blueprint-outline.md`), so that the
  parallel rounds of `formalize.sh` claim disjoint items.

## Proposed targets

### S1. Rate recovery beyond domination and attainable rate profiles

For i.i.d. data on any measurable space and any null, prove that countable rate recovery holds for
alternatives separable in total variation, with no condition on the null, and on a Polish space
for alternatives at which the KL projection is weakly lower semicontinuous, where `Γ = Φ`
[Ram26, Proposition 3.25]; characterize the attainable lower rate profiles of cash-hedged
e-processes by countable families of bounded block bets, their closure under countable suprema,
the uncountability of the deficits of an unattainable oracle profile and the attainment of the
best worst-case relative and additive rates [Ram26, Proposition 3.27], and their expected-sample-
size form [Ram26, Corollary 3.28].

- [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.

### S2. Fixed-block geometry of sequential testability

Define the weak-* closed convex hulls of the block laws of a null and of a set of alternatives in
the dual of the bounded measurable functions of `n` observations, prove the minimax identity
between the best uniform power-size gap of a randomized test and their total-variation distance
[Ram26, Proposition 3.8; LRR26], the geometric characterization of power-one testing by a
countable cover [Ram26, Corollary 3.9], and the equivalent forms of uniform sequential
testability [Ram26, Proposition 3.10].

- [Ram26] as above.
- [LRR26] M. Larsson, J. Ruf and A. Ramdas, the unrestricted fixed-sample closure theorem, as
  cited by [Ram26].

### S3. Countable assembly and two-observation certificates

Prove the Lindelöf assembly criterion and its consequence for bounded continuous certificates on
Polish spaces [Ram26, Propositions 3.14, 3.15], the kernel certificate of two observations for a
bounded positive definite kernel [Ram26, Lemma 3.16], the characterization on countable discrete
spaces [Ram26, Proposition 3.17] and the degree-two certificates outside a weakly compact null
[Ram26, Proposition 3.18]; and the universal sequential goodness-of-fit, two-sample and
independence certificates on countably generated spaces [Ram26, Examples 5.1–5.3].

- [Ram26] as above.

### S4. Change detectability under ARL control

On top of the e-detectors of EValues 9.3, define optional-horizon and fixed-horizon ARL validity
and the robust Lorden delay; prove that optional-horizon validity at a scale is exactly
e-detector representability [Ram26, Proposition 4.5], that i.i.d. change detectability with delay
`o(γ)` under fixed-horizon validity is characterized by finite-block certificates, with one
calibrated e-detector attaining delay `O_Q(log γ)` [Ram26, Theorem 4.6, Corollaries 4.15, 4.19],
the information lower bound for detection delays [Ram26, Proposition 4.7], and its attainment
exactly under countable rate recovery [Ram26, Theorem 4.8, Corollaries 4.9, 4.10].

- [Ram26] as above.
- [SRR24] J. Shin, A. Ramdas and A. Rinaldo, *E-detectors: a nonparametric framework for sequential
  change detection*, as cited by EValues 9.3.
