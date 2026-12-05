# Paper roadmap: A complete characterization of sequential testability and change detectability in i.i.d. models

Paper: RemyDegenne/Ramdas2026Complete · LMLExplore 7e956c406b0c · LMLRoadmaps 18ae952bf2e4 · Refreshed 2026-12-05

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Sequential tests at a level, e-processes and their threshold tests | exists | `ProbabilityTheory.IsLevelStoppingTime` | – | |
| R2 | The intrinsic growth rate, the KL projection and the upper bounds on growth | exists | `ProbabilityTheory.bipolarRate` | – | |
| R3 | One e-process attaining the rate on countable and dominated classes | exists | `ProbabilityTheory.exists_attainsBipolarRate_tfae` | – | |
| R4 | E-detectors, Shiryaev–Roberts and CUSUM | exists | `ProbabilityTheory.IsEDetector` | – | |
| R5 | Power-one testing: the finite-block characterization | target | EValues 6.2 | merged #781 | `Ram2026/Lemma2_3.lean`, `Ram2026/Theorem3_1.lean`, `ForLMLExplore/EValues/BipolarRate/FamilyBet.lean`, `ForLMLExplore/EValues/PowerOne/FiniteBlock.lean` |
| R6 | Simultaneous attainment of the intrinsic rate: the raw KL projection | target | EValues 6.1 | merged #785 | `Ram2026/Corollary3_26.lean` |
| R7 | The countable block-bet e-process with a cash reserve, everywhere finite, with its expected-sample-size bound | refactor | `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup` | merged #782 | `ForLMLExplore/EValues/BipolarRate/OffsetBlockBet.lean`, `Ram2026/Lemma3_22.lean` |
| R8 | Rate recovery for alternatives separable in total variation or with lower semicontinuous KL projection | target | EValues 6.1 | PR #795 | `Ram2026/Proposition3_25.lean`, `ForLMLExplore/EValues/BipolarRate/WeakNeighbourhood.lean` |
| R9 | Uniform sequential testability, with the block test of a given bet | target | EValues 6.2 | PR #796 | `Ram2026/Proposition3_10.lean`, `ForLMLExplore/EValues/BlockTest.lean` |
| R10 | Countable assembly criteria and the two-observation certificates of compact and countable nulls | target | EValues 6.2 | merged #787 | `Ram2026/ScoreCertificates.lean`, `Ram2026/Proposition3_14.lean`, `Ram2026/Proposition3_15.lean`, `Ram2026/Proposition3_17.lean`, `Ram2026/Proposition3_18.lean` |
| R11 | Universal sequential goodness-of-fit, two-sample and independence certificates | target | EValues 6.2 | PR #789 | `Ram2026/Example5_1.lean`, `Ram2026/Example5_2.lean`, `Ram2026/Example5_3.lean` |
| R12 | Optional-horizon and fixed-horizon ARL validity, the Lorden delay, alarms as thresholded e-detectors | target | EValues 9.3 | PR #792 | `Ram2026/Lemma4_2.lean`, `Ram2026/Proposition4_5.lean`, `ForLMLExplore/EValues/Detection/Basic.lean` |
| R13 | Sharp detection rates: the information lower bound for alarm times | target | EValues 9.3 | PR #794 | `Ram2026/Proposition4_7.lean`, `ForLMLExplore/EValues/InformationBound/AlarmTime.lean` |
| R14 | Examples of assembly: two observations, the countable–cocountable obstruction | target | EValues 6.2 | PR #790 | `Ram2026/Example3_11.lean`, `Ram2026/Example3_21.lean` |
| R15 | Detection instance: pairwise independent events, and the alternative at bipolar rate zero of Example 4.21 | target | EValues 9.3 | PR #802 | `Ram2026/Example4_21.lean`, `ForLMLExplore/Probability/Independence/PairwiseLimit.lean` |
| R16 | Power-one testing: logarithmic expected sample sizes, simple nulls | target | EValues 6.2 | PR #788 | `Ram2026/Corollary3_2.lean`, `Ram2026/Corollary3_6.lean`, `ForLMLExplore/EValues/BipolarRate/FamilyBet.lean`, `ForLMLExplore/EValues/PowerOne/FiniteBlock.lean`, `ForLMLExplore/MeasureTheory/MeasurableSpace/CountableGenerators.lean` |
| R17 | Rate recovery by events: the binary bets of an event, the event form of the classes on which one e-process attains the rate | target | EValues 6.1 | PR #793 | `Ram2026/BoundedBet.lean`, `Ram2026/Theorem3_23.lean` |
| R18 | Sharp expected stopping times: the converse of the information lower bound | target | EValues 6.3 | proved | `Ram2026/Proposition3_24.lean` |
| R19 | The two-observation kernel certificate: the centered kernel and the maximum mean discrepancy | target | EValues 6.2 | PR #791 | `Ram2026/Lemma3_16.lean` |
| R20 | The restarted block-bet e-detector and its calibration by a deterministic clock | target | EValues 9.3 | PR #803 | `ForLMLExplore/EValues/Detection/Basic.lean`, `ForLMLExplore/EValues/Detection/BlockRestart.lean` |
| R21 | Restarted stopping times: the number of completed rounds, the elementary renewal bound and the bet of a restarted round | target | EValues 9.3 | merged #797 | `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean` |
| R22 | The everywhere finite cash-hedged e-process at the rate almost surely and in expectation, and rate recovery from expected growth | target | EValues 6.1 | PR #800 | `Ram2026/BoundedBet.lean`, `Ram2026/Lemma3_22.lean`, `Ram2026/Theorem3_23.lean` |
| R23 | Attainable rate profiles: cash-hedged e-processes and their lower rates, closure under countable suprema, uncountable deficits and scalar optima | target | EValues 6.1 | PR #804 | `Ram2026/Proposition3_27.lean` |
| R24 | The fixed-block minimax identity and the geometric characterization of power-one testing | target | EValues 6.2 | PR #799 | `Ram2026/Proposition3_8.lean`, `Ram2026/Corollary3_9.lean`, `Ram2026/Proposition3_10.lean` |
| R25 | Sharp detection rates: their attainment by one e-detector, at attainable rate profiles and outside weakly compact nulls, with capped restarted alarms | target | EValues 9.3 | proved | `Ram2026/Proposition4_7.lean`, `Ram2026/Theorem4_8.lean`, `Ram2026/Corollary4_9.lean`, `Ram2026/Corollary4_10.lean`, `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`, `ForLMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean` |
| R26 | Examples of detection: mean changes, vacuous ARL comparisons, the ordinary-ARL alarms of Example 4.21 | target | EValues 9.3 | proved | `Ram2026/Example4_14.lean`, `Ram2026/Example4_18.lean`, `Ram2026/Example4_21.lean`, `ForLMLExplore/MeasureTheory/Constructions/PiUnique.lean` |
| R27 | Change detectability: the calibrated e-detector, universality of e-detectors, the characterization by finite-block certificates | target | EValues 9.3 | proved | `Ram2026/Theorem4_6.lean`, `Ram2026/Corollary4_15.lean`, `Ram2026/Corollary4_19.lean` |
| R28 | Attainable rate profiles: their bounded-bet characterization, and the expected stopping times at a profile | target | EValues 6.1 | proved | `Ram2026/Proposition3_27.lean`, `Ram2026/Corollary3_28.lean` |

## Notes

- R5: EValues 6.2 asks for [Ram26, Theorem 3.1] for i.i.d. data on any measurable space, with the
  equivalent forms listed there. PR #781, merged on 2026-12-05, ports it at the paper's generality
  (any null and any alternatives of probability measures, the filtration `Filtration.piLT`), as
  `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_tfae` in
  `LMLExplore/EValues/PowerOne/FiniteBlock.lean`, with the block-bet construction `familyBet` of
  `BipolarRate/AttainsRate.lean` made public in `LMLExplore/EValues/BipolarRate/FamilyBet.lean`.
  The reduced-clock supermartingale uses the clock `⌊√k⌋²` and blocks `[j², (j + 1)²)`, not the
  paper's interleaving. [Ram26, Lemma 2.3] is LMLExplore's
  `ProbabilityTheory.IsEProcess.isEVar_stoppedValue_liminf`: nothing to port. [Ram26, Corollaries
  3.2, 3.6], which the item first included, are R16.
- R6: [Ram26, Corollary 3.26]. PR #785, merged on 2026-12-05, ports it as
  `ProbabilityTheory.exists_isEProcess_ae_tendsto_log_div_klInf_tfae` in
  `LMLExplore/EValues/BipolarRate/AttainsRate.lean`, on LMLExplore's `AttainsBipolarRate` rather
  than on [Ram26, Theorem 3.23]. The item first included Lemma 3.22, Theorem 3.23 and Proposition
  3.24, now R17, R22 and R18.
- R7: the block-bet construction of `BipolarRate/AttainsRate.lean` (`familyBet` and its lemmas) is
  private; [Ram26, Lemma 3.22] needs it public, with `E_n ≥ 1/2`, finiteness everywhere and the
  explicit bound (3.11) on the expected sample size. It is proved with the paper's offset
  construction rather than the time mixture of `familyBet`, whose weights depend on the time:
  `ForLMLExplore/EValues/BipolarRate/OffsetBlockBet.lean` (offset block bets, lifted with
  `IsEProcess.extend`, and their cash-hedged mixture, with its growth rate almost surely and in
  expectation and the bound (3.11)). It does not change `familyBet`; a port adds the file next to
  `AttainsRate.lean`. LMLExplore PR #782, merged on 2026-12-05, adds it there, as
  `LMLExplore/EValues/BipolarRate/OffsetBlockBet.lean`, from commit `30d4d95` of this repository,
  with the weights `2^{-(j+1)} exp (-N_j B_j)`, `N_j = ⌈2^j B_j^6⌉` rather than the paper's
  (`expBlockMixture`), and the bound (3.11) as `lintegral_hittingAfter_expBlockMixture_le`. It does
  not derive [Ram26, Corollary 3.2] (R16, PR #788) nor Theorem 3.23 (iii), (iv) (R22). Nothing of
  the item is left to port.
- R8: [Ram26, Proposition 3.25]. Part (a) is proved by the Lipschitz bound of expected log payoffs
  in total variation, part (b) with LMLExplore's `bipolarRate_eq_klInf_of_lowerSemicontinuousAt`,
  the second countability of the weak topology and the Sanov-type bound
  `ofReal_exp_mul_measure_pi_le_one` on boxes of bounded continuous functions;
  `ForLMLExplore/EValues/BipolarRate/WeakNeighbourhood.lean` holds the boxes. EValues 6.1, its
  bullet "Rate recovery beyond domination", asks for it. PR #795 ports it in
  `LMLExplore/EValues/BipolarRate/RateRecovery.lean`
  (`ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_isTVSeparable`,
  `…_of_lowerSemicontinuousAt`, `…_of_isCompact`), with the boxes
  (`exists_forall_lt_klInf_of_lowerSemicontinuousAt`) in `WeakSemicontinuity.lean`, its
  conclusions stated as condition 1 of `exists_attainsBipolarRate_tfae` (one e-process attaining
  the rate) rather than as countable rate recovery, and the weak case on a separable
  pseudo-metrizable space with `OpensMeasurableSpace` rather than a Polish space. Nothing of
  Proposition 3.25 is left to port. It leaves out Proposition 3.27 and Corollary 3.28, which the
  item first included: these are R23, split off R8 on 2026-12-05, and R28, split off R23.
- R9: [Ram26, Proposition 3.10] without its condition (ii). `ForLMLExplore/EValues/BlockTest.lean`
  states the block test of LMLExplore's `EValues/BipolarRate/SequentialTest.lean` for a given bet,
  with a bound on the expected number of observations under every alternative of positive mean.
  EValues 6.2, its bullet "Fixed-block geometry", asks for Propositions 3.8, 3.10 and Corollary
  3.9. PR #796 ports conditions (i), (iii) and (iv) of Proposition 3.10 and their equivalence in
  `LMLExplore/EValues/PowerOne/Uniform.lean`
  (`ProbabilityTheory.exists_isLevelStoppingTime_lintegral_le_of_add_le_integral`,
  `exists_add_le_integral_of_tendsto_iSup_measure_lt`, `exists_add_le_integral_tfae`), with (i)
  stated with a level `q` and a margin `δ` rather than as `sup < inf`, and the block test of a given
  bet as `exists_isLevelStoppingTime_forall_lintegral_le` in `SequentialTest.lean`. It leaves out
  Proposition 3.8, Corollary 3.9 and condition (ii) of Proposition 3.10: these are R24, split off
  R9 on 2026-12-05.
- R10: EValues 6.2, its bullet "Assembly of certificates", asks for [Ram26, Propositions 3.14, 3.15,
  3.17, 3.18]. PR #787, merged on 2026-12-05, ports them in
  `LMLExplore/EValues/PowerOne/Assembly.lean`
  (`ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_of_isLindelof`, `…_of_continuous`,
  `…_of_isCompact`, `…_iff_of_countable`), with their conclusions stated as condition 2 of
  `exists_isLevelStoppingTime_ae_lt_top_tfae`, and adds the score condition (vi) ⇒ (ii) of [Ram26,
  Theorem 3.1] as `exists_isLevelStoppingTime_ae_lt_top_of_scores` in `FiniteBlock.lean`. It defines
  neither `HasFiniteBlockCertificates` nor `nullSize`, and leaves out
  `Ram2026/ScoreCertificates.lean` by design: its Hoeffding amplification ([Ram26, Remark 3.13]) was
  only needed while Theorem 3.1 was not on LMLExplore. Ports of Examples 5.1–5.3 (R11) and 3.11,
  3.21 (R14) state their conclusions the same way. [Ram26, Lemma 3.16], which the item first
  included and #787 leaves out, is R19.
- R11: the three examples are proved in their files. Examples 5.2 and 5.3 reach the certificates
  through `hasFiniteBlockCertificates_of_integral_ne_zero` (`Ram2026/Example5_2.lean`), which
  applies [Ram26, Theorem 3.1] (vi) ⇒ (iv), proved since `theorem_3_1` is. Example 5.1 uses Tau
  Ceti's `MeasurableSpace.exists_countable_isPiSystem_generateFrom`. EValues 6.2, its bullet
  "Universal certificates", asks for the three examples. PR #789 ports them in
  `LMLExplore/EValues/Examples/PowerOne/Universal.lean`
  (`ProbabilityTheory.exists_isLevelStoppingTime_singleton_ae_lt_top_of_ne`,
  `…_prod_self_ae_lt_top_of_ne`, `…_ae_lt_top_of_ne_map_fst_prod_map_snd`), with their conclusions
  stated as condition 2 of `exists_isLevelStoppingTime_ae_lt_top_tfae`, as in #787, and the entry
  point `exists_isLevelStoppingTime_ae_lt_top_of_integral_eq_zero` in `FiniteBlock.lean` in place of
  `hasFiniteBlockCertificates_of_integral_ne_zero`. Example 5.2 is proved on a countably generated
  space for the larger null of equal marginals, and Example 5.1 with signed one-observation scores
  rather than through Corollary 3.6, so it does not wait on #788. Nothing of the item is left to
  port.
- R12: EValues 9.3, its bullet "ARL validity and the Lorden delay", asks for the definitions of
  `Ram2026/Defs.lean` (alarms, the robust average run length, optional-horizon and fixed-horizon
  validity, the robust Lorden delay), [Ram26, Lemma 4.2] and [Ram26, Proposition 4.5]. PR #792
  ports them in `LMLExplore/EValues/EDetector/AverageRunLength.lean`, with the e-detectors from
  bounded stopping times and the threshold rule of `ForLMLExplore/EValues/Detection/Basic.lean` in
  `LMLExplore/EValues/EDetector/Basic.lean` (moved from `EValues/EDetector.lean`), and `appendSeq`
  next to `padSeq`. It states validity for any filtration and null, and its bounds as
  `γ * P (·) ≤ 𝔼 σ`, so that Proposition 4.5 needs only `γ ≠ 0`. It leaves out Theorem 4.6,
  Corollaries 4.15 and 4.19, `Detection/BlockRestart.lean` and the clock and calibration of
  `Detection/Basic.lean`: these are R20, split off R12 on 2026-12-05, and R27, split off R20.
- R13: [Ram26, Proposition 4.7] is proved, through
  `ForLMLExplore/EValues/InformationBound/AlarmTime.lean`: the fixed-horizon false-alarm bounds make
  `γ (1 - ρ) / ρ · ρ ^ T` an e-variable at the alarm time, and LMLExplore's Wald inequality at the
  bipolar rate (`ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate`) bounds its expected
  logarithm, instead of the paper's renewal argument. EValues 9.3, its bullet "Sharp detection
  rates", states it first. PR #794 ports it in `LMLExplore/EValues/BipolarRate/AlarmTime.lean`
  (`ProbabilityTheory.log_le_mul_add_mul_log_sub_of_measure_le_div`, (4.23),
  `…_log_add_one_of_measure_le_div`, (4.24), and
  `inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div`, (4.25) for the
  expected alarm time), for stopping times of `Filtration.piLT` with the false-alarm bound at every
  `n`, `n = 0` included, which forces `T ≥ 1`. It leaves out the robust Lorden delay form of (4.25)
  and Theorem 4.8 and Corollaries 4.9, 4.10: these are R21, split off R13 on 2026-12-05, and R25,
  split off R21.
- R14: EValues 6.2 lists Examples 3.11 and 3.21 as instances of its bullet "Assembly of
  certificates". PR #790 ports them in `LMLExplore/EValues/Examples/PowerOne/PointMass.lean` and
  `CountableCocountable.lean`, with their conclusions stated as condition 2 of
  `exists_isLevelStoppingTime_ae_lt_top_tfae`, Example 3.11 on any space with measurable diagonal
  and Example 3.21 for every null containing a law with null singletons. It leaves out only the
  remark of Example 3.11 that the separation is not uniform, which is not formalized here either.
  Nothing of the item is left to port.
- R15: the first claim of [Ram26, Example 4.21] (`bipolarRate_lawQ_eq_zero`): the alternative has
  bipolar rate zero against the null of the laws that force one bit to `1`, through
  `ForLMLExplore/Probability/Independence/PairwiseLimit.lean` (pairwise independent events are
  asymptotically independent of every event, by Bessel's inequality). EValues 9.3 lists Examples
  4.14, 4.18 and 4.21 as its instances. PR #802 ports the claim, from commit `9770e47`, as
  `ProbabilityTheory.bipolarRate_prod_infinitePi_uniformOn_cond_eq_zero` in
  `LMLExplore/EValues/Examples/BipolarRate/PairwiseIndependent.lean`, for any law of the first
  coordinate and with the null laws written as the conditional laws `Q[|B k = 1]`, through the
  saturation (`ProbabilityTheory.mem_iidSaturation_range_cond`, `Saturation.lean`), Bessel's
  inequality for pairwise orthogonal vectors
  (`LMLExplore.summable_norm_inner_sq_of_pairwise_inner_eq_zero`), the asymptotic independence
  (`ProbabilityTheory.tendsto_measureReal_inter_sub_mul_of_pairwise`, in
  `LMLExplore/Probability/Independence/Pairwise.lean`) and `MeasureTheory.Measure.pi_cond`. It
  leaves out Examples 4.14 and 4.18 and the alarm family of Example 4.21: these are R26, split off
  R15 on 2026-12-05.
- R16: EValues 6.2, its bullet on power one, asks for [Ram26, Corollary 3.2] (tests with
  `E_Q[τ_α] ≤ A_Q + B_Q log(1/α)`) and [Ram26, Corollary 3.6] (one-observation events for a simple
  null), on top of LMLExplore's `exists_isLevelStoppingTime_ae_lt_top_tfae` (R5). From
  `ForLMLExplore/EValues/BipolarRate/FamilyBet.lean` and
  `ForLMLExplore/EValues/PowerOne/FiniteBlock.lean`, the item takes only what PR #781 did not
  port: the expected hitting times of the time mixture of the family bets
  (`toENNReal_hittingAfter_timeMixture_familyBet_le`,
  `exists_lintegral_hittingAfter_timeMixture_familyBet_le`, `log_natCast_mul_add_one_le`), the
  expected-sample-size half of `exists_isEProcess_of_scores`, and
  `IsLevelStoppingTime.max_natCast`; a port adds them to LMLExplore's `FamilyBet.lean`,
  `FiniteBlock.lean` and `EProcess/LevelStoppingTime.lean`.
  `ForLMLExplore/MeasureTheory/MeasurableSpace/CountableGenerators.lean` (countably many
  generators suffice for one measurable set) goes to LMLExplore's
  `MeasureTheory/MeasurableSpace/` at the same path. PR #788 ports Corollaries 3.2 and 3.6
  (`ProbabilityTheory.exists_isLevelStoppingTime_lintegral_le_of_ae_lt_top`,
  `ProbabilityTheory.exists_isLevelStoppingTime_ae_lt_top_singleton_tfae`) and the expected hitting
  times of the time mixture. It leaves out two parts by design: `IsLevelStoppingTime.max_natCast`,
  since LMLExplore's tests need not satisfy `τ ≥ 1` (the convention of #781), and
  `CountableGenerators.lean`, replaced by Tau Ceti's
  `MeasurableSet.exists_countable_subset_generateFrom` and the new
  `MeasureTheory.Measure.exists_seq_measurableSet_pi_apply_eq` in
  `LMLExplore/MeasureTheory/Constructions/Pi.lean`. Nothing of the item is left to port.
- R17: EValues 6.1, its bullet "Events, a cash reserve and the raw projection", asks for [Ram26,
  Lemma 3.22, Theorem 3.23], first the event form, through the one-sided binary divergence `kl₊`,
  added to the equivalent conditions of `exists_attainsBipolarRate_tfae`. `Ram2026/BoundedBet.lean`
  holds the bounded block bets and the binary bets of an event [Ram26, (3.6), (3.8), (3.9)]. PR
  #783, the event form, was closed on 2026-12-05 as off the roadmap at LMLRoadmaps `942eb2f`;
  EValues 6.1 asks for it since `b204221`. PR #793 revives it: the binary bets of an event
  (`ProbabilityTheory.exists_isEVar_klBer_max_le_iSup_integral`, `klBer_max_le_maxEPower`, in
  `LMLExplore/EValues/TestBet.lean`), the rate of an event (`klBer_max_div_le_bipolarRate`) and the
  event form [Ram26, Theorem 3.23 (i)] as a fourth condition of `exists_attainsBipolarRate_tfae`,
  with `kl₊ (q, a)` written `klBer (max q a) a` and any bounds `a i` of the null probabilities as
  levels. It leaves out Lemma 3.22 and Theorem 3.23 (iii), (iv): these are R22, split off R17 on
  2026-12-05. PR #784 first added the expectation forms of Theorem 3.23; it now only refactors
  LMLExplore's truncation-level lemmas, and names no item.
- R18: the converse of [Ram26, Proposition 3.24] (`proposition_3_24_converse`): tests with
  `limsup E_Q[τ_α] / log(1/α) ≤ 1 / Γ(Q)` at every alternative give countable rate recovery. Its
  lower bound (3.17) and its sharp upper bound (3.18) are on LMLExplore at the pin
  (`toENNReal_log_inv_div_bipolarRate_le_lintegral`,
  `exists_isEProcess_tendsto_hittingAfter_div_log_of_le_iSup`). EValues 6.3, its bullet "Expected
  stopping times at a rate profile", asks for the converse for a profile `r`, of which this is the
  case `r = Γ`; `Ram2026/Corollary3_28.lean` (R28) uses the lemmas of the file. The proof uses the
  restarted alarm bets of `Ram2026/Theorem4_8.lean` and
  `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`, which a port needs first: the
  tests at the levels `1/k` are alarm times with `P^∞(τ ≤ t) ≤ t / k`. The completed rounds and
  the renewal bound are R21 (merged #797); the capped alarm as a round and the restarted alarm bets
  are R25.
- R19: [Ram26, Lemma 3.16], split off R10 on 2026-12-05, since PR #787 ports the rest of R10.
  EValues 6.2, its bullet "Assembly of certificates", asks for the centered kernel `k_Q`, the
  squared maximum mean discrepancy `MMD²(P, Q) = ∫ k_Q dP^{⊗2}`, and the certificate `r ^ 2 - k_Q`
  of two observations, continuous for a continuous kernel on a metrizable space. The definitions
  `centeredKernel` and `mmdSq` are in `Ram2026/Defs.lean`; a port moves them, with their API
  (`measurable_centeredKernel`, `abs_centeredKernel_le`, `integral_centeredKernel_prod_self`), next
  to `EValues/PowerOne/Assembly.lean`, and states the certificate with the conditions of #787. The
  proof uses neither the symmetry nor the positive definiteness of `k`. PR #791 ports the item in
  `LMLExplore/MeasureTheory/Measure/MaximumMeanDiscrepancy.lean`, under `MeasureTheory/Measure/`
  since nothing of it depends on the EValues area, with continuity on a first-countable space and
  the certificate inequalities as `integral_sq_iInf_sub_centeredKernel_nonpos_and_pos`. Nothing of
  the item is left to port.
- R20: the e-detector of the proof of [Ram26, Theorem 4.6], the restarted block-bet e-detector
  [Ram26, (4.14)] and its calibration by the deterministic clock of [Ram26, Remark 4.13]. The item
  was split off R12 on 2026-12-05, with Theorem 4.6 and Corollaries 4.15 and 4.19, since PR #792
  ports the rest of R12. EValues 9.3, its bullet "Change detectability", asks for the threshold
  family of one e-detector built by restarting on the certificates of Layer 6.2 and calibrated by a
  deterministic clock. PR #803 ports it, from commit `9770e47`:
  `ForLMLExplore/EValues/Detection/BlockRestart.lean` in `LMLExplore/EValues/EDetector/BlockRestart.lean`
  (`ProbabilityTheory.blockRestartDetector`, `isEDetector_blockRestartDetector`, and the delay bound
  [Ram26, (4.17)] as `le_blockRestartDetector`), and `ForLMLExplore/EValues/Detection/Basic.lean`
  from `isEDetector_natCast` on (the clock, `calibrateDetector`, `IsEDetector.calibrateDetector`,
  `hittingAfter_calibrateDetector_le_of_le_mul`) in `LMLExplore/EValues/EDetector/Basic.lean`, which
  it moves from `EValues/EDetector.lean`. The restarted product is the lift by `Function.extend` of
  `seqBlockProd`, rather than `restartBlockProd`, an e-process from its change time by optional
  stopping for the filtration sampled at the block ends rather than by the source's telescoping
  proof, with the value `1` rather than `0` at the change time; the detector is the mixture over
  the bets of their Shiryaev–Roberts processes (`isEDetector_tsum_mul`), and block lengths are
  nonzero. It leaves out `calibrateDetector_zero` and `hittingAfter_calibrateDetector_le_of_le`,
  each one step from what it ports, and Theorem 4.6 and Corollaries 4.15 and 4.19: these are R27,
  split off R20 on 2026-12-05.
- R21: the restarted rounds that the converse of [Ram26, Theorem 4.8] bets on. The item was split
  off R13 on 2026-12-05, with Theorem 4.8, since PR #794 ports the rest of R13. EValues 9.3, its
  bullet "Sharp detection rates", asks for them. PR #797, merged on 2026-12-05, ports the first
  half of `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`, from commit `625030a`, in
  `LMLExplore/Probability/ProductMeasure/Restart.lean` and `LMLExplore/EValues/Null/PrefixBet.lean`:
  the number of completed rounds of a round restarted at its end (`ProbabilityTheory.restartCount`,
  on top of LMLExplore's `ProbabilityTheory.restartTime`, a `Nat.count` rather than a sum of
  indicators, characterized by `restartTime_le_iff_le_restartCount` in place of
  `exists_restartTime_le_iff` and `restartCount_eq_sub_one`), the elementary renewal bound by Wald's
  identity (`natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount`), and the bet
  `(n + 1)⁻¹ c ^ N_n ρ ^ n` (`isEVar_restartCount`, its rounds' payoff an `IsEVar` hypothesis). It
  leaves out the capped alarm as a round (`lintegral_pow_toNat_min_le`, `dependsOnBefore_toNat_min`,
  `isEVar_restartCount_min`), which needs `setLIntegral_pow_toNat_le_div` of PR #794 (R13), and
  Theorem 4.8, Corollaries 4.9 and 4.10: these are R25, split off R21 on 2026-12-05.
- R22: [Ram26, Lemma 3.22, Theorem 3.23 (iii), (iv)], split off R17 on 2026-12-05, since PR #793
  ports the event form. EValues 6.1, its bullet "Events, a cash reserve and the raw projection",
  asks for an e-process built from a family of bounded block bets that is at least `1/2` and finite
  everywhere, with an explicit bound on the expected number of observations of its threshold tests.
  The offset block bets and their cash-hedged mixture of R7, on LMLExplore's `main` since PR #782,
  give it, with its growth rate almost surely and in expectation and the bound (3.11); `lemma_3_22`
  (`Ram2026/Lemma3_22.lean`) collects them for the bounded block bets of `Ram2026/BoundedBet.lean`.
  What #782 leaves to this item is their place among the equivalent conditions of
  `exists_attainsBipolarRate_tfae` [Ram26, Theorem 3.23]: (iii) such an e-process, finite
  everywhere and at least `1/2`, with `(1/n) log E_n` and `(1/n) E_Q[log E_n]` tending to the
  bipolar rate at every alternative; and (iv) one e-process with `liminf (1/n) E_Q[log E_n]` at
  least the rate, which gives rate recovery through the truncated logarithms of `(1 + E_n) / 2`
  (`hasRateRecovery_of_le_growthRate`, `exists_isBoundedBet_growthRate_le_iSup`,
  `Ram2026/Theorem3_23.lean`; the latter also proves [Ram26, Proposition 3.27 (i)], R28). PR #800
  ports (iii) and (iv), from commit `9770e47`, as conditions 4 and 5 of
  `exists_attainsBipolarRate_tfae`, with the bounded block bets in the logarithmic form of its
  condition 3, the cash reserve stated inline (`∀ n ω, 2⁻¹ ≤ E n ω`), and
  `exists_isBoundedBet_growthRate_le_iSup` as
  `ProbabilityTheory.IsEProcess.exists_liminf_eintegral_log_div_le_iSup_integral_div` in
  `LMLExplore/EValues/BipolarRate/EProcess.lean`; #793 or #800, whichever merges second, renumbers
  its conditions. It defines neither `growthRate` nor `IsCashHedged` (`Ram2026/Defs.lean`), which no
  statement of the item needs: they go with R23. Nothing of the item is left to port.
- R23: the attainable rate profiles of [Ram26, Proposition 3.27], with the parts of it that rest on
  countable mixtures. The item was split off R8 on 2026-12-05, with Proposition 3.27 (i) and
  Corollary 3.28, since PR #795 ports Proposition 3.25. EValues 6.1, its bullet "Attainable rate
  profiles", asks for Proposition 3.27. PR #804 ports it, from commit `de071d9`, in
  `LMLExplore/EValues/BipolarRate/RateProfile.lean`, with the roadmap's names: the definitions
  `growthRate`, `IsCashHedged` and `IsAttainableProfile` of `Ram2026/Defs.lean` as
  `ProbabilityTheory.lowerRate`, `ProbabilityTheory.IsCashHedged` and
  `ProbabilityTheory.IsAttainableProfile`; the closure under countable mixtures [Ram26, (3.22)]
  (`exists_isCashHedged_forall_lowerRate_le`) and under countable suprema
  (`IsAttainableProfile.iSup`, the last claim of (i), by the mixture `1/2 + (1/2) ∑ w i E i`
  rather than through the bounded bets); the oracle processes of countable classes
  (`AttainsBipolarRate.isAttainableProfile`); and (ii) and (iii) in full, for every e-process
  rather than the cash-hedged ones where the proof allows it, and the scalar optima for any
  nonnegative profile. The uncountability statements of (iii) at the levels `ρ ∈ (ρ*, 1]` and
  `d ∈ [0, Δ*)` are not formalized, here or in the port. It leaves out the characterization of the
  attainable profiles by countably many bounded block bets, the first claim of (i), which needs
  the bounded bets of PR #800 (R22), and Corollary 3.28: these are R28, split off R23 on
  2026-12-05.
- R24: [Ram26, Proposition 3.8, Corollary 3.9] and condition (ii) of [Ram26, Proposition 3.10]
  (`exists_testSize_lt_iff_hullTVDist_pos`), split off R9 on 2026-12-05, since PR #796 ports the
  rest of R9. EValues 6.2, its bullet "Fixed-block geometry", asks for them, with the hulls taken
  among the set functions of the blocks for the convergence on every set (its `blockHull` and
  `tvDistSets`), where `Ram2026/Proposition3_8.lean` takes them among the functionals on the
  bounded measurable functions: the port restates them on set functions. Corollary 3.9 is proved
  through condition (vi) of [Ram26, Theorem 3.1], on LMLExplore since PR #781 (R5), and condition
  (ii) of Proposition 3.10; a port states condition (ii) with the level and margin form of
  condition (i) in #796. PR #799 ports the item, from commit `b6ae991`, in
  `LMLExplore/EValues/PowerOne/BlockHull.lean` (`ProbabilityTheory.blockHull`, closed in the
  product topology of set functions, compact by Tychonoff),
  `LMLExplore/EValues/PowerOne/FixedBlock.lean` (`iSup_testGap_eq_tvDistSets_blockHull`,
  Proposition 3.8, with the distance attained;
  `exists_add_le_integral_iff_tvDistSets_blockHull_pos`, (i) ⇔ (ii) of Proposition 3.10;
  `exists_isLevelStoppingTime_ae_lt_top_iff_exists_tvDistSets_blockHull_pos`, Corollary 3.9) and
  `LMLExplore/MeasureTheory/Measure/TotalVariation/SetFunction.lean` (`MeasureTheory.tvDistSets`),
  with a discrete layer cake bound in `Layercake.lean` for weak duality. Corollary 3.9 and (i) ⇔
  (ii) need no nonempty classes. Nothing of the item is left to port: adding (ii) to #796's
  `exists_add_le_integral_tfae` once both merge is LMLExplore's, and the closing remark of
  Proposition 3.10 on exponential tails is not formalized here either.
- R25: [Ram26, Theorem 4.8, Corollaries 4.9 and 4.10], split off R21 on 2026-12-05, since PR #797
  ports the completed rounds of a restarted round and the renewal bound, and the robust Lorden
  delay form of [Ram26, Proposition 4.7, (4.25)] (`proposition_4_7_asymptotic` of
  `Ram2026/Proposition4_7.lean`), two lines from the expected alarm time of #794 and
  `lintegral_le_lordenDelay` of PR #792 (R12). EValues 9.3, its bullet "Sharp detection rates",
  asks for them. From `ForLMLExplore/EValues/InformationBound/RestartedAlarm.lean`, the item takes
  only what #797 does not port: the capped alarm as a round (`lintegral_pow_toNat_min_le`,
  `dependsOnBefore_toNat_min`, `isEVar_restartCount_min`), on top of `isEVar_restartCount` of #797
  and `setLIntegral_pow_toNat_le_div` of #794; a port puts it next to `isEVar_restartCount` in
  `EValues/Null/PrefixBet.lean`. The converse of Theorem 4.8 bets on the restarted alarms
  (`restartedAlarmWealth`, `Ram2026/Theorem4_8.lean`). Corollary 4.9 is Theorem 4.8 for a rate
  profile (`exists_detector_of_le_iSup`, `exists_isBoundedBet_le_iSup_of_limsup_le`,
  `Ram2026/Theorem4_8.lean`), and Corollary 4.10 follows from Proposition 3.25 (R8) and Theorem
  4.8, with `ForLMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean`: the KL projection is
  positive outside a weakly compact null (`ProbabilityTheory.klInf_pos_of_isCompact`); a port adds
  it to `EValues/BipolarRate/WeakSemicontinuity.lean`. Theorem 4.8 builds its e-detector with the
  calibrated e-detector of `Ram2026/Theorem4_6.lean` (`calibratedDetector`,
  `lordenDelay_calibratedDetector_le`, R27), which a port needs first, on the validity bounds and
  the Lorden delay of #792.
- R26: [Ram26, Examples 4.14 and 4.18] and the second claim of [Ram26, Example 4.21], split off R15
  on 2026-12-05, since PR #802 ports the bipolar rate of Example 4.21. EValues 9.3 lists them as its
  instances. Example 4.14 (one-sided mean changes on `[0, 1]`) uses the calibrated e-detector of
  `Ram2026/Theorem4_6.lean` (R27), which a port needs first, and
  `ForLMLExplore/MeasureTheory/Constructions/PiUnique.lean` (product measures over a one-element
  index type, from Mathlib's `measurePreserving_funUnique`). Example 4.18 (an alarm with infinite
  robust average run length) and the alarm family of Example 4.21 (every null average run length in
  `[γ, γ + 2)`, robust Lorden delay at most `2`) need `IsAlarmTime`, `lordenDelay` and `appendSeq`
  of PR #792 (R12).
- R27: [Ram26, Theorem 4.6, Corollaries 4.15 and 4.19], split off R20 on 2026-12-05, since PR #803
  ports the restarted block-bet e-detector and its calibration. EValues 9.3, its bullet "Change
  detectability", asks for them; #803 names them as what remains of the bullet. The calibrated
  e-detector of `Ram2026/Theorem4_6.lean` (`calibratedDetector`, `isEDetector_calibratedDetector`,
  `isCalibratedARL_calibratedDetector`, `lordenDelay_calibratedDetector_le`) is library-shaped:
  Theorem 4.8 (R25) and Example 4.14 (R26) use it too. A port builds it on
  `isEDetector_blockRestartDetector`, `le_blockRestartDetector`, `IsEDetector.calibrateDetector`
  and `hittingAfter_calibrateDetector_le_of_le_mul` of #803, with nonzero block lengths as #803
  assumes them, and on the ARL validity and the Lorden delay of PR #792 (R12)
  (`IsOptionallyARLValid`, `IsFixedHorizonARLValid`, `lordenDelay`), stating the validity bounds
  in the multiplicative form of #792. Corollary 4.15 also uses the bet of a uniformly separating
  test, `exists_bet_of_testSize_lt` of `Ram2026/Proposition3_10.lean` (R9), which PR #796 builds
  inside `exists_isLevelStoppingTime_lintegral_le_of_add_le_integral` from the public
  `isEVar_exp_log_one_add_div` and `integral_div_sub_sq_le_integral_log_one_add_div`.
- R28: the first claim of [Ram26, Proposition 3.27 (i)] and [Ram26, Corollary 3.28], split off R23
  on 2026-12-05, since PR #804 ports the rest of Proposition 3.27. EValues 6.1, its bullet
  "Attainable rate profiles", asks for the characterization of the attainable profiles by countably
  many bounded block bets [Ram26, (3.20)], with the almost sure `liminf`; EValues 6.3, its bullet
  "Expected stopping times at a rate profile", asks for Corollary 3.28. The characterization comes
  from Lemma 3.22 and the bounded bets that dominate the expected growth of an e-process
  (`exists_isBoundedBet_growthRate_le_iSup`, `Ram2026/Theorem3_23.lean`), so a port needs the
  cash-hedged offset block bets of R7 (merged #782) and the bounded bets of R22 (PR #800,
  `IsEProcess.exists_liminf_eintegral_log_div_le_iSup_integral_div`) first, and states it with
  `lowerRate` and `IsAttainableProfile` of #804. Corollary 3.28 is the converse of Proposition 3.24
  (R18) for a profile `r`, through the lemmas of `Ram2026/Proposition3_24.lean`, so a port needs
  R18 first, or ports the two together as the 6.3 bullet.
- R16, R17 and R18 were split off R5 and R6 on 2026-12-05, R19 off R10, R20 off R12, R21 off R13,
  R22 off R17, R23 off R8, R24 off R9, R25 off R21, R26 off R15, R27 off R20 and R28 off R23:
  `formalize.sh` and the workers take an item named by an open or merged pull request as ported, so
  the parts of an item that its pull requests leave out need items of their own.
- Items are split along the areas of the blueprint (`notes/blueprint-outline.md`), so that the
  parallel rounds of `formalize.sh` claim disjoint items.

## Proposed targets

None: every library-shaped item is tagged `exists`, `target` or `refactor`.
