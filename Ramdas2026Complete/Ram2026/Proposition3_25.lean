/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem3_23
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.EValues.BipolarRate.WeakSemicontinuity
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi
import LMLExplore.Probability.LargeDeviations.EmpiricalAverage
import Ramdas2026Complete.ForLMLExplore.EValues.BipolarRate.WeakNeighbourhood

/-!
# Sufficient conditions for countable rate recovery

[Ram26, Proposition 3.25]: countable rate recovery holds when the alternatives are separable for
the total variation distance, with no condition on the null; or, on a Polish space, when the KL
projection `Φ` is weakly lower semicontinuous at every alternative, in which case `Γ = Φ` on the
alternatives, in particular for every weakly compact null. The domination example of (a) is not
formalized.

For (a), the normalized expected log payoff of a bounded block bet is Lipschitz in the total
variation distance (`Ramdas2026Complete.IsBoundedBet.exists_abs_integral_log_sub_le`), and the
countable family is indexed by the centers of a countable dense set, the radii `1 / (k + 1)` and the
rational levels: for each, a bet whose payoff exceeds the level on the ball, if there is one. The
near-optimal bets at an alternative come from countable rate recovery on its singleton
(`Ramdas2026Complete.hasRateRecovery_of_countable`).

For (b), `Γ = Φ` is LMLExplore's `ProbabilityTheory.bipolarRate_eq_klInf_of_lowerSemicontinuousAt`.
Lower semicontinuity gives, around each alternative and below each rational level `c < Φ`, a box of
finitely many bounded continuous functions on which `Φ > c`
(`ProbabilityTheory.exists_forall_lt_klInf_of_lowerSemicontinuousAt`); the weak topology is second
countable (LMLExplore's `MeasureTheory.instSecondCountableTopologyProbabilityMeasure`), so
countably many boxes of half width cover the alternatives above `c`. The events that the empirical
averages lie in a box have null probability at most `e^{-n c}` by LMLExplore's Sanov-type bound
`ProbabilityTheory.ofReal_exp_mul_measure_pi_le_one`, in place of Csiszár's bound for convex sets,
and probability tending to `1` under the alternatives of the half box by the weak law of large
numbers; their bets `1/2 + (1/2) e^{n c} 1_A` recover `Φ`. The compact case is LMLExplore's
`ProbabilityTheory.lowerSemicontinuous_klInf_of_isCompact`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped ENNReal Topology BoundedContinuousFunction

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Expected log payoffs are Lipschitz in total variation** [Ram26, proof of Proposition 3.25
(a)]: for a bounded block bet `g` of `m` observations, `Q ↦ 𝔼_{Q^m} log g` moves by at most
`B m d_TV(Q, R)`, by `d_TV(Q^m, R^m) ≤ m d_TV(Q, R)`. -/
lemma IsBoundedBet.exists_abs_integral_log_sub_le {Pcal : Set (Measure 𝓧)} {m : ℕ}
    {g : (Fin m → 𝓧) → ℝ} (hg : IsBoundedBet Pcal m g) :
    ∃ B, 0 ≤ B ∧ ∀ (Q R : Measure 𝓧) [IsProbabilityMeasure Q] [IsProbabilityMeasure R],
      |∫ x, Real.log (g x) ∂Measure.pi (fun _ : Fin m ↦ Q) -
        ∫ x, Real.log (g x) ∂Measure.pi (fun _ : Fin m ↦ R)| ≤ B * m * tvDist Q R := by
  obtain ⟨B, hB1, hB⟩ := hg.exists_abs_log_le
  refine ⟨B, zero_le_one.trans hB1, fun Q R _ _ ↦ ?_⟩
  have hmem (x : Fin m → 𝓧) : Real.log (g x) ∈ Icc (-B) B := abs_le.1 (hB x)
  have h := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc (μ := Measure.pi fun _ : Fin m ↦ Q)
    (ν := Measure.pi fun _ : Fin m ↦ R) (by simp [measure_univ])
    hg.measurable_log.aestronglyMeasurable hg.measurable_log.aestronglyMeasurable
    (ae_of_all _ hmem) (ae_of_all _ hmem)
  have hpi : tvDist (Measure.pi fun _ : Fin m ↦ Q) (Measure.pi fun _ : Fin m ↦ R) ≤
      m * tvDist Q R := by
    have := tvDist_pi_le_sum (fun _ : Fin m ↦ Q) (fun _ : Fin m ↦ R)
    simpa using this
  calc _ ≤ (B - -B) / 2 * tvDist (Measure.pi fun _ : Fin m ↦ Q) (Measure.pi fun _ : Fin m ↦ R) := h
  _ = B * tvDist (Measure.pi fun _ : Fin m ↦ Q) (Measure.pi fun _ : Fin m ↦ R) := by ring
  _ ≤ B * (m * tvDist Q R) := by gcongr
  _ = B * m * tvDist Q R := by ring

/-- **Separable alternatives** [Ram26, Proposition 3.25 (a)]: if `𝒬` is separable for the total
variation distance, countable rate recovery holds. -/
theorem proposition_3_25_a {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hsep : IsTVSeparable Qcal) :
    HasRateRecovery Pcal Qcal := by
  obtain ⟨D, hDQ, hDc, hdense⟩ := isTVSeparable_iff.1 hsep
  rcases Qcal.eq_empty_or_nonempty with rfl | ⟨Q₀, hQ₀⟩
  · exact hasRateRecovery_of_countable hP (fun _ h ↦ h.elim) countable_empty
  have : Nonempty D := by
    obtain ⟨R, hR, -⟩ := hdense Q₀ hQ₀ 1 one_pos
    exact ⟨⟨R, hR⟩⟩
  have : Countable D := hDc.to_subtype
  -- the bet of the center `R ∈ D`, the radius `1 / (k + 1)` and the level `r`: one whose
  -- normalized expected log payoff exceeds `r` on the ball, if there is one
  set good : (p : D × ℕ × ℚ) → (m : ℕ) → ((Fin m → 𝓧) → ℝ) → Prop := fun p m g ↦
    ∀ Q ∈ Qcal, etvDist Q p.1 < ENNReal.ofReal (1 / (p.2.1 + 1)) →
      (p.2.2 : ℝ) < (∫ x, Real.log (g x) ∂Measure.pi (fun _ : Fin m ↦ Q)) / m
  have hex (p : D × ℕ × ℚ) : ∃ (m : ℕ) (g : (Fin m → 𝓧) → ℝ), 1 ≤ m ∧ IsBoundedBet Pcal m g ∧
      ((∃ (m' : ℕ) (g' : (Fin m' → 𝓧) → ℝ), 1 ≤ m' ∧ IsBoundedBet Pcal m' g' ∧ good p m' g') →
        good p m g) := by
    by_cases h : ∃ (m' : ℕ) (g' : (Fin m' → 𝓧) → ℝ), 1 ≤ m' ∧ IsBoundedBet Pcal m' g' ∧
      good p m' g'
    · obtain ⟨m', g', h1, h2, h3⟩ := h
      exact ⟨m', g', h1, h2, fun _ ↦ h3⟩
    · exact ⟨1, fun _ ↦ 1, le_rfl, isBoundedBet_one hP 1, fun h' ↦ (h h').elim⟩
  choose m g hm hg hgood using hex
  refine hasRateRecovery_of_le_iSup hP hQ hm hg fun Q hQm ↦ ?_
  have := hQ Q hQm
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  -- a rational level `r` above `x`, and a bet of the class `{Q}` above a level `r' > r`
  obtain ⟨r, hxr, hrΓ⟩ := EReal.exists_rat_btwn_of_lt hx
  obtain ⟨r', hrr', hr'Γ⟩ := EReal.exists_rat_btwn_of_lt hrΓ
  obtain ⟨m₁, g₁, hm₁, hg₁, hrec⟩ := hasRateRecovery_of_countable hP
    (Qcal := {Q}) (fun _ h ↦ h ▸ ‹_›) (countable_singleton Q)
  rw [hrec Q rfl, lt_iSup_iff] at hr'Γ
  obtain ⟨j, hj⟩ := hr'Γ
  rw [EReal.coe_lt_coe_iff] at hj
  have hrr'' : (r : ℝ) < r' := by exact_mod_cast hrr'
  -- its payoff moves by at most `B · d_TV` per observation
  obtain ⟨B, hB0, hB⟩ := (hg₁ j).exists_abs_integral_log_sub_le
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / (r' - r))
  have hk' : B * (2 * (1 / (k + 1))) < r' - r := by
    rw [div_lt_iff₀ (sub_pos.2 hrr'')] at hk
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    calc B * (2 * (1 / (k + 1))) = 2 * B / (k + 1) := by ring
    _ < r' - r := by
      rw [div_lt_iff₀ hk1]
      nlinarith
  obtain ⟨R, hRD, hQR⟩ := hdense Q hQm (ENNReal.ofReal (1 / (k + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  -- the bet `j` is good for the center `R`, the radius `1 / (k + 1)` and the level `r`
  have hgood_j : good (⟨R, hRD⟩, k, r) (m₁ j) (g₁ j) := by
    intro Q' hQ'm hQ'R
    have := hQ Q' hQ'm
    have hd : etvDist Q Q' < ENNReal.ofReal (2 * (1 / (k + 1))) := by
      calc etvDist Q Q' ≤ etvDist Q R + etvDist R Q' := etvDist_triangle _ _ _
      _ < ENNReal.ofReal (1 / (k + 1)) + ENNReal.ofReal (1 / (k + 1)) := by
        rw [etvDist_comm R]
        exact ENNReal.add_lt_add hQR hQ'R
      _ = ENNReal.ofReal (2 * (1 / (k + 1))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    have htv := ENNReal.toReal_lt_of_lt_ofReal hd
    have hmpos : (0 : ℝ) < m₁ j := by exact_mod_cast hm₁ j
    have h1 := hB Q Q'
    have h2 : |(∫ x, Real.log (g₁ j x) ∂Measure.pi (fun _ : Fin (m₁ j) ↦ Q)) / m₁ j -
        (∫ x, Real.log (g₁ j x) ∂Measure.pi (fun _ : Fin (m₁ j) ↦ Q')) / m₁ j| ≤
        B * tvDist Q Q' := by
      rw [← sub_div, abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
      linarith
    have h3 : B * tvDist Q Q' ≤ B * (2 * (1 / (k + 1))) :=
      mul_le_mul_of_nonneg_left htv.le hB0
    have := (abs_le.1 h2).2
    change (r : ℝ) < _
    linarith
  have hr := hgood (⟨R, hRD⟩, k, r) ⟨m₁ j, g₁ j, hm₁ j, hg₁ j, hgood_j⟩ Q hQm hQR
  exact hxr.le.trans ((EReal.coe_lt_coe_iff.2 hr).le.trans (le_iSup_of_le (⟨R, hRD⟩, k, r) le_rfl))

/-- **The bet of an event of small null probability** [Ram26, proof of Proposition 3.25 (b)]: if
`e^t P^m(A) ≤ 1` for every `P ∈ 𝒫`, the bet `1/2 + (1/2) e^t 1_A` of `m` observations is a bounded
block bet, with `𝔼_{Q^m} log g ≥ t Q^m(A) - log 2` under every probability measure `Q`. -/
lemma exists_isBoundedBet_sub_log_two_le {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {m : ℕ}
    {A : Set (Fin m → 𝓧)} (hA : MeasurableSet A) {t : ℝ}
    (hnull : ∀ P ∈ Pcal, ENNReal.ofReal (Real.exp t) * Measure.pi (fun _ : Fin m ↦ P) A ≤ 1) :
    ∃ g : (Fin m → 𝓧) → ℝ, IsBoundedBet Pcal m g ∧ ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
      t * (Measure.pi fun _ : Fin m ↦ Q).real A - Real.log 2 ≤
        ∫ x, Real.log (g x) ∂Measure.pi (fun _ : Fin m ↦ Q) := by
  set g : (Fin m → 𝓧) → ℝ := fun x ↦ 2⁻¹ + 2⁻¹ * A.indicator (fun _ ↦ Real.exp t) x
  have hgm : Measurable g :=
    measurable_const.add (measurable_const.mul (measurable_const.indicator hA))
  have hind (x : Fin m → 𝓧) : 0 ≤ A.indicator (fun _ ↦ Real.exp t) x ∧
      A.indicator (fun _ ↦ Real.exp t) x ≤ Real.exp t := by
    by_cases hx : x ∈ A <;> simp [hx, (Real.exp_pos t).le]
  have hgb (x : Fin m → 𝓧) : 2⁻¹ ≤ g x ∧ g x ≤ 2⁻¹ + 2⁻¹ * Real.exp t := by
    have := hind x
    constructor <;> simp only [g] <;> nlinarith
  have hint (μ : Measure (Fin m → 𝓧)) [IsFiniteMeasure μ] : Integrable g μ :=
    .of_bound hgm.aestronglyMeasurable (2⁻¹ + 2⁻¹ * Real.exp t) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos ((by norm_num : (0 : ℝ) < 2⁻¹).trans_le (hgb x).1)]
      exact (hgb x).2)
  have hintg (μ : Measure (Fin m → 𝓧)) [IsProbabilityMeasure μ] :
      ∫ x, g x ∂μ = 2⁻¹ + 2⁻¹ * (Real.exp t * μ.real A) := by
    simp only [g]
    rw [integral_add (integrable_const (2⁻¹ : ℝ))
      (((integrable_const (Real.exp t)).indicator hA).const_mul 2⁻¹),
      integral_const, integral_const_mul, integral_indicator_const _ hA]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    ring
  refine ⟨g, ⟨hgm, ⟨2⁻¹, 2⁻¹ + 2⁻¹ * Real.exp t, by norm_num, hgb⟩, fun P hPm ↦ ?_⟩,
    fun Q _ ↦ ?_⟩
  · have := hP P hPm
    rw [hintg]
    have h := hnull P hPm
    have h' : Real.exp t * (Measure.pi fun _ : Fin m ↦ P).real A ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le, ENNReal.toReal_one]
        at this
    linarith
  · -- `log g ≥ t 1_A - log 2`
    have hpt (x : Fin m → 𝓧) : A.indicator (fun _ ↦ t) x - Real.log 2 ≤ Real.log (g x) := by
      by_cases hx : x ∈ A
      · simp only [g, Set.indicator_of_mem hx]
        calc t - Real.log 2 = Real.log (Real.exp t / 2) := by
              rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log (2⁻¹ + 2⁻¹ * Real.exp t) :=
              Real.log_le_log (by positivity) (by linarith [Real.exp_pos t])
      · simp only [g, Set.indicator_of_notMem hx, mul_zero, add_zero, zero_sub, Real.log_inv,
          le_refl]
    have hlogm : Measurable fun x ↦ Real.log (g x) := Real.measurable_log.comp hgm
    have hlogb (x : Fin m → 𝓧) :
        |Real.log (g x)| ≤ |Real.log 2⁻¹| + |Real.log (2⁻¹ + 2⁻¹ * Real.exp t)| := by
      have h1 := Real.log_le_log (by norm_num) (hgb x).1
      have h2 := Real.log_le_log ((by norm_num : (0 : ℝ) < 2⁻¹).trans_le (hgb x).1) (hgb x).2
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (Real.log 2⁻¹),
        le_abs_self (Real.log (2⁻¹ + 2⁻¹ * Real.exp t)), abs_nonneg (Real.log 2⁻¹),
        abs_nonneg (Real.log (2⁻¹ + 2⁻¹ * Real.exp t))]
    calc t * (Measure.pi fun _ : Fin m ↦ Q).real A - Real.log 2
        = ∫ x, (A.indicator (fun _ ↦ t) x - Real.log 2) ∂Measure.pi (fun _ : Fin m ↦ Q) := by
          rw [integral_sub ((integrable_const t).indicator hA) (integrable_const (Real.log 2)),
            integral_indicator_const _ hA, integral_const]
          simp only [smul_eq_mul, probReal_univ, one_mul]
          ring
    _ ≤ ∫ x, Real.log (g x) ∂Measure.pi (fun _ : Fin m ↦ Q) :=
          integral_mono (((integrable_const t).indicator hA).sub (integrable_const (Real.log 2)))
            (.of_bound hlogm.aestronglyMeasurable _ (ae_of_all _ fun x ↦ by
              simpa [Real.norm_eq_abs] using hlogb x)) hpt

/-- **Lower semicontinuous KL projections** [Ram26, Proposition 3.25 (b)]: on a Polish space with
its Borel σ-algebra, if `Φ = klInf · 𝒫` is weakly lower semicontinuous at every `Q ∈ 𝒬`, then
`Γ(Q) = Φ(Q)` on `𝒬` and countable rate recovery holds. -/
theorem proposition_3_25_b [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]
    {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal,
        IsProbabilityMeasure Q)
    (hlsc : ∀ Q : ProbabilityMeasure 𝓧, (Q : Measure 𝓧) ∈ Qcal →
      LowerSemicontinuousAt (fun μ : ProbabilityMeasure 𝓧 ↦ klInf (μ : Measure 𝓧) Pcal) Q) :
    (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal := by
  classical
  have hΓ : ∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal := fun Q hQm ↦
    have := hQ Q hQm
    bipolarRate_eq_klInf_of_lowerSemicontinuousAt ⟨Q, this⟩ Pcal hP (hlsc ⟨Q, this⟩ hQm)
  refine ⟨hΓ, ?_⟩
  rcases Qcal.eq_empty_or_nonempty with rfl | ⟨Q₀, hQ₀⟩
  · exact hasRateRecovery_of_countable hP (fun _ h ↦ h.elim) countable_empty
  -- the alternatives whose KL projection exceeds a rational level `c`
  set I : ℚ → Set (ProbabilityMeasure 𝓧) := fun c ↦
    {Q | (Q : Measure 𝓧) ∈ Qcal ∧ ((c : ℝ) : EReal) < klInf (Q : Measure 𝓧) Pcal} with hI
  -- around each of them, a box of finitely many bounded continuous functions on which the KL
  -- projection exceeds `c`
  have hbox (c : ℚ) (Q : ProbabilityMeasure 𝓧) : ∃ (k : ℕ) (f : Fin k → 𝓧 →ᵇ ℝ) (ε : ℝ), 0 < ε ∧
      (Q ∈ I c → ∀ R : ProbabilityMeasure 𝓧,
        (∀ i, |∫ x, f i x ∂(R : Measure 𝓧) - ∫ x, f i x ∂(Q : Measure 𝓧)| ≤ ε) →
          ((c : ℝ) : EReal) < klInf (R : Measure 𝓧) Pcal) := by
    by_cases hQI : Q ∈ I c
    · obtain ⟨k, f, ε, hε, h⟩ :=
        exists_forall_lt_klInf_of_lowerSemicontinuousAt (hlsc Q hQI.1) hQI.2
      exact ⟨k, f, ε, hε, fun _ ↦ h⟩
    · exact ⟨0, Fin.elim0, 1, one_pos, fun h ↦ (hQI h).elim⟩
  choose k f ε hε hbox using hbox
  -- the open boxes of half width, and countably many of them covering `I c`
  set U : ℚ → ProbabilityMeasure 𝓧 → Set (ProbabilityMeasure 𝓧) := fun c Q ↦
    if Q ∈ I c then {R | ∀ i, |∫ x, f c Q i x ∂(R : Measure 𝓧) -
      ∫ x, f c Q i x ∂(Q : Measure 𝓧)| < ε c Q / 2} else ∅ with hU_def
  have hU (c : ℚ) (Q : ProbabilityMeasure 𝓧) : IsOpen (U c Q) := by
    simp only [hU_def]
    split_ifs
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction _).sub
          continuous_const).abs continuous_const
    · exact isOpen_empty
  choose T hTc hTU using fun c ↦ TopologicalSpace.isOpen_iUnion_countable (U c) (hU c)
  have hcover (c : ℚ) (Q' : ProbabilityMeasure 𝓧) (hQ'I : Q' ∈ I c) : ∃ Q ∈ T c, Q ∈ I c ∧
      ∀ i, |∫ x, f c Q i x ∂(Q' : Measure 𝓧) - ∫ x, f c Q i x ∂(Q : Measure 𝓧)| < ε c Q / 2 := by
    have h1 : Q' ∈ U c Q' := by
      simp only [hU_def, hQ'I, ↓reduceIte, mem_ofPred_eq, sub_self, abs_zero]
      exact fun _ ↦ half_pos (hε c Q')
    have h2 : Q' ∈ ⋃ Q ∈ T c, U c Q := (hTU c).symm ▸ mem_iUnion.2 ⟨Q', h1⟩
    obtain ⟨Q, hQT, hQ'U⟩ := mem_iUnion₂.1 h2
    have hQI : Q ∈ I c := by
      by_contra h
      simp [hU_def, h] at hQ'U
    refine ⟨Q, hQT, hQI, ?_⟩
    simpa [hU_def, hQI] using hQ'U
  -- the events of `n + 1` observations whose empirical averages are in a box
  set A : (c : ℚ) → ProbabilityMeasure 𝓧 → (n : ℕ) → Set (Fin (n + 1) → 𝓧) := fun c Q n ↦
    {x | ∀ i, |(∑ j, f c Q i (x j)) / ((n + 1 : ℕ) : ℝ) - ∫ y, f c Q i y ∂(Q : Measure 𝓧)| ≤
      ε c Q} with hA_def
  have hA (c : ℚ) (Q : ProbabilityMeasure 𝓧) (n : ℕ) : MeasurableSet (A c Q n) :=
    measurableSet_setOf_forall_abs_sum_div_sub_le (fun i ↦ (f c Q i).continuous.measurable) _ _ _
  -- when `Q ∈ I c`, the null probability of the event is at most `e ^ {-(n + 1) c}` (Sanov)
  set t : ℚ → ProbabilityMeasure 𝓧 → ℕ → ℝ := fun c Q n ↦
    if Q ∈ I c then ((n + 1 : ℕ) : ℝ) * (c : ℝ) else 0 with ht_def
  have hnull (c : ℚ) (Q : ProbabilityMeasure 𝓧) (n : ℕ) : ∀ P ∈ Pcal,
      ENNReal.ofReal (Real.exp (t c Q n)) * Measure.pi (fun _ : Fin (n + 1) ↦ P) (A c Q n) ≤ 1 := by
    intro P hPm
    have := hP P hPm
    simp only [ht_def]
    split_ifs with hQI
    · refine ofReal_exp_mul_measure_pi_le_one (fun i ↦ (f c Q i).continuous.measurable)
        (C := fun i ↦ ‖f c Q i‖) (fun i x ↦ by
          simpa [Real.norm_eq_abs] using (f c Q i).norm_coe_le_norm x) (fun R hR hRf ↦ ?_) (n + 1)
      have h := hbox c Q hQI ⟨R, hR⟩ hRf
      have h2 : klInf R Pcal ≤ (klDiv R P : EReal) := by
        rw [← klIntegral_eq_klDiv (by simp)]
        exact klInf_le_klIntegral hPm
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
      exact max_le (h.le.trans h2) (EReal.coe_ennreal_nonneg _)
    · simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul]
      exact prob_le_one
  -- the bets, indexed by a level `c`, a center `Q ∈ T c` and a number `n + 1` of observations
  have : ∀ c, Countable (T c) := fun c ↦ (hTc c).to_subtype
  have : Nonempty ((c : ℚ) × T c × ℕ) := by
    have := hQ Q₀ hQ₀
    have hI₀ : (⟨Q₀, this⟩ : ProbabilityMeasure 𝓧) ∈ I (-1) := by
      refine ⟨hQ₀, ?_⟩
      change (((-1 : ℚ) : ℝ) : EReal) < klInf Q₀ Pcal
      rw [← hΓ Q₀ hQ₀]
      refine lt_of_lt_of_le ?_ (bipolarRate_nonneg Q₀ fun P hPm ↦ (hP P hPm).measure_univ.le)
      exact_mod_cast (by norm_num : ((-1 : ℚ) : ℝ) < 0)
    obtain ⟨Q, hQT, -⟩ := hcover (-1) _ hI₀
    exact ⟨⟨-1, ⟨Q, hQT⟩, 0⟩⟩
  have hex (p : (c : ℚ) × T c × ℕ) :=
    exists_isBoundedBet_sub_log_two_le hP (hA p.1 p.2.1.val p.2.2) (hnull p.1 p.2.1.val p.2.2)
  choose g hg hgQ using hex
  refine hasRateRecovery_of_le_iSup hP hQ (m := fun p : (c : ℚ) × T c × ℕ ↦ p.2.2 + 1) (g := g)
    (fun p ↦ Nat.le_add_left 1 _) hg fun Q' hQ'm ↦ ?_
  have := hQ Q' hQ'm
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  obtain ⟨c, hxc, hcΓ⟩ := EReal.exists_rat_btwn_of_lt hx
  have hQ''I : (⟨Q', this⟩ : ProbabilityMeasure 𝓧) ∈ I c := ⟨hQ'm, (hΓ Q' hQ'm) ▸ hcΓ⟩
  obtain ⟨Q, hQT, hQI, hQ'U⟩ := hcover c _ hQ''I
  refine hxc.le.trans ?_
  -- by the weak law of large numbers, `Q'` charges the events `A c Q n` with probability → 1
  set q : ℕ → ℝ := fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ Q').real (A c Q n) with hq_def
  set D := ∑ i, Var[f c Q i; Q'] / (ε c Q / 2) ^ 2
  have hq (n : ℕ) : 1 - D / ((n + 1 : ℕ) : ℝ) ≤ q n := by
    refine (one_sub_div_le_measureReal_pi_forall_abs_sum_div_sub_le (f := fun i ↦ f c Q i)
      (Q := Q') (fun i ↦ ?_) (half_pos (hε c Q)) (Nat.succ_ne_zero n)).trans
      (measureReal_mono (fun x hx i ↦ ?_))
    · exact MemLp.of_bound (f c Q i).continuous.measurable.aestronglyMeasurable ‖f c Q i‖
        (ae_of_all _ fun x ↦ (f c Q i).norm_coe_le_norm x)
    · have h1 : |(∑ j, f c Q i (x j)) / ((n + 1 : ℕ) : ℝ) - ∫ y, f c Q i y ∂Q'| ≤ ε c Q / 2 :=
        hx i
      have h2 : |∫ y, f c Q i y ∂Q' - ∫ y, f c Q i y ∂(Q : Measure 𝓧)| < ε c Q / 2 := hQ'U i
      calc |(∑ j, f c Q i (x j)) / ((n + 1 : ℕ) : ℝ) - ∫ y, f c Q i y ∂(Q : Measure 𝓧)|
          ≤ |(∑ j, f c Q i (x j)) / ((n + 1 : ℕ) : ℝ) - ∫ y, f c Q i y ∂Q'| +
            |∫ y, f c Q i y ∂Q' - ∫ y, f c Q i y ∂(Q : Measure 𝓧)| := abs_sub_le _ _ _
      _ ≤ ε c Q := by linarith
  have hq1 (n : ℕ) : q n ≤ 1 := measureReal_le_one
  have hD : Tendsto (fun n : ℕ ↦ D / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat D).comp (tendsto_add_atTop_nat 1)
  have hqt : Tendsto q atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hq hq1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hD
  have hL : Tendsto (fun n : ℕ ↦ (c : ℝ) * q n - Real.log 2 / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (c : ℝ)) := by
    have h := (hqt.const_mul (c : ℝ)).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp (tendsto_add_atTop_nat 1))
    simpa using h
  -- the bets `(c, Q, n)` grow at rate at least `c q n - log 2 / (n + 1)` under `Q'`
  have hle (n : ℕ) : ((((c : ℝ) * q n - Real.log 2 / ((n + 1 : ℕ) : ℝ)) : ℝ) : EReal) ≤
      ⨆ p : (c : ℚ) × T c × ℕ, (((∫ x, Real.log (g p x) ∂Measure.pi
        (fun _ : Fin (p.2.2 + 1) ↦ Q')) / ((p.2.2 + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
    refine le_iSup_of_le ⟨c, ⟨Q, hQT⟩, n⟩ (EReal.coe_le_coe_iff.2 ?_)
    have h := hgQ ⟨c, ⟨Q, hQT⟩, n⟩ Q'
    simp only [ht_def, hQI, ↓reduceIte] at h
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hN]
    have : ((c : ℝ) * q n - Real.log 2 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (c : ℝ) * q n - Real.log 2 := by
      field_simp
    rw [this]
    exact h
  exact le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp hL) hle

/-- **Weakly compact nulls** [Ram26, Proposition 3.25 (b)]: on a Polish space with its Borel
σ-algebra, for a weakly compact null, `Γ(Q) = Φ(Q)` on `𝒬` and countable rate recovery holds. -/
theorem proposition_3_25_compact [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]
    {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hcpt : IsCompact {μ : ProbabilityMeasure 𝓧 |
        (μ : Measure 𝓧) ∈ Pcal}) :
    (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal :=
  proposition_3_25_b hP hQ fun Q _ ↦ lowerSemicontinuous_klInf_of_isCompact Pcal hP hcpt Q

end Ramdas2026Complete
