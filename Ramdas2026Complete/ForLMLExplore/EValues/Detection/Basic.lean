/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.EDetector

/-!
# E-detectors: bounded stopping times, threshold rules and calibration

An e-detector `M` for a null `S` [SRR24, Definition 2.2] is an adapted process with
`𝔼 M_τ ≤ 𝔼 τ` at every stopping time `τ` that is finite everywhere, under every member of `S`.
This file proves:

* the inequality at the bounded stopping times suffices, and gives it at every stopping time,
  with the value `liminf_t M_t` at `∞`, by Fatou's lemma [Ram26, Lemma 4.2];
* the first time `T` after `n` at which an e-detector reaches a level `c` satisfies
  `c P(T ≤ σ, T < ∞) ≤ 𝔼 σ` at every stopping time `σ`: the threshold rule of an e-detector is
  valid at every stopping horizon [Ram26, proof of Proposition 4.5], and, with `σ = T`, its
  expected value is at least `c` under every probability measure of the null;
* the clock `t ↦ t` is an e-detector, and so is the calibrated process `(1 - ρ) M_t + ρ t`,
  `ρ ≤ 1`, whose first time at a level `c` is at most the first time `t` with `c ≤ ρ t`: a
  deterministic clock bounds the alarm time [Ram26, proof of Theorem 4.6, Remark 4.13].

## Main definitions

* `ProbabilityTheory.calibrateDetector ρ M`: the process `(1 - ρ) M_t + ρ t`.

## Main statements

* `ProbabilityTheory.lintegral_liminf_stoppedValue_le_of_bounded`,
  `ProbabilityTheory.IsEDetector.of_lintegral_le`: bounded stopping times suffice
  [Ram26, Lemma 4.2].
* `ProbabilityTheory.IsEDetector.mul_measure_hittingAfter_le_lintegral`: the threshold rule of an
  e-detector is valid at every stopping horizon [Ram26, proof of Proposition 4.5].
* `ProbabilityTheory.IsEDetector.le_lintegral_hittingAfter`: its expected value is at least the
  threshold.
* `ProbabilityTheory.isEDetector_natCast`, `ProbabilityTheory.IsEDetector.calibrateDetector`: the
  clock and the calibrated e-detectors.

## References

* [SRR24] J. Shin, A. Ramdas and A. Rinaldo, *E-detectors: a nonparametric framework for
  sequential change detection*, New England J. Statist. Data Sci. 2 (2024), arXiv:2203.03532v4.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {P : Measure Ω} {M : ℕ → Ω → ℝ≥0∞}

/-! ### Bounded stopping times suffice -/

/-- **Bounded stopping times suffice for e-detectors** [Ram26, Lemma 4.2]. If an adapted process
`M` satisfies `𝔼 M_σ ≤ 𝔼 σ` at every bounded stopping time `σ`, then `𝔼 M_τ ≤ 𝔼 τ` at every
stopping time `τ`, with the value `liminf_t M_t` where `τ` is infinite. -/
lemma lintegral_liminf_stoppedValue_le_of_bounded (hM : Adapted ℱ M)
    (h : ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ → (∃ N : ℕ, ∀ ω, σ ω ≤ N) →
      ∫⁻ ω, stoppedValue M σ ω ∂P ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, (if τ ω = ⊤ then liminf (fun n ↦ M n ω) atTop else stoppedValue M τ ω) ∂P ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
  -- the bound at the bounded stopping times `τ ∧ n`
  have hbound (n : ℕ) : ∫⁻ ω, stoppedValue M (fun ω ↦ min (τ ω) n) ω ∂P ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
    (h _ (hτ.min_natCast n) ⟨n, fun _ ↦ min_le_right _ _⟩).trans
      (lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (min_le_left _ _))
  -- the value at `τ` is the limit inferior of the values at `τ ∧ n`
  have hlim (ω : Ω) : (if τ ω = ⊤ then liminf (fun n ↦ M n ω) atTop
      else stoppedValue M τ ω) = liminf (fun n : ℕ ↦ stoppedValue M (fun ω ↦ min (τ ω) n) ω)
        atTop := by
    split_ifs with hω
    · simp [stoppedValue, hω]
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hω
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [eventually_ge_atTop k] with n hn
      have hkn : min (k : WithTop ℕ) n = k := min_eq_left (WithTop.coe_le_coe.2 hn)
      simp [stoppedValue, ← hk, hkn]
  simp_rw [hlim]
  -- Fatou's lemma
  refine (lintegral_liminf_le fun n ↦ ?_).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hbound))
  exact measurable_stoppedValue_of_countable (fun n ↦ (hM n).mono (ℱ.le n) le_rfl)
    (hτ.min_natCast n).measurable'

/-- **E-detectors from bounded stopping times** [Ram26, Lemma 4.2]. An adapted process `M` with
`𝔼_P M_σ ≤ 𝔼_P σ` at every bounded stopping time `σ`, for every `P ∈ S`, is an e-detector for
`S`. -/
lemma IsEDetector.of_lintegral_le (hM : Adapted ℱ M)
    (h : ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ → (∃ N : ℕ, ∀ ω, σ ω ≤ N) →
      ∀ P ∈ S, ∫⁻ ω, stoppedValue M σ ω ∂P ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P) :
    IsEDetector M ℱ S := by
  refine ⟨hM, fun τ hτ hτ_top P hP ↦ le_of_eq_of_le (lintegral_congr fun ω ↦ ?_)
    (lintegral_liminf_stoppedValue_le_of_bounded hM (fun σ hσ hσN ↦ h σ hσ hσN P hP) hτ)⟩
  simp [hτ_top ω]

/-! ### Threshold rules -/

/-- **Threshold rules are valid at every stopping horizon** [Ram26, proof of Proposition 4.5]. Let
`T` be the first time after `n` at which an e-detector `M` reaches the level `c`. At every
stopping time `σ`, `c P(T ≤ σ, T < ∞) ≤ 𝔼_P σ` for every `P` of the null: at the stopping time
`T ∧ σ`, the e-detector is at least `c` on the event `{T ≤ σ, T < ∞}`. -/
lemma IsEDetector.mul_measure_hittingAfter_le_lintegral (hM : IsEDetector M ℱ S) (hP : P ∈ S)
    (c : ℝ≥0∞) (n : ℕ) {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) :
    c * P {ω | hittingAfter M (Ici c) n ω ≤ σ ω ∧ hittingAfter M (Ici c) n ω < ⊤} ≤
      ∫⁻ ω, ENat.toENNReal (σ ω) ∂P := by
  set T := hittingAfter M (Ici c) n
  have hT : IsStoppingTime ℱ T := hM.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  have hTσ : IsStoppingTime ℱ fun ω ↦ min (T ω) (σ ω) := hT.min hσ
  set A := {ω | T ω ≤ σ ω ∧ T ω < ⊤}
  -- `A` is the preimage of a set of pairs of times, all of which are measurable
  have hA : MeasurableSet A :=
    (hT.measurable_enat.prodMk hσ.measurable_enat) (Set.to_countable
      {p : ℕ∞ × ℕ∞ | p.1 ≤ p.2 ∧ p.1 < ⊤}).measurableSet
  calc c * P A = ∫⁻ ω, A.indicator (fun _ ↦ c) ω ∂P := (lintegral_indicator_const hA c).symm
    _ ≤ ∫⁻ ω, stoppedValueLimsup M (fun ω ↦ min (T ω) (σ ω)) ω ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · -- on `A`, `T ∧ σ = T` is finite and `M_T ≥ c`
        have hmin : min (T ω) (σ ω) = T ω := min_eq_left hω.1
        rw [indicator_of_mem hω, stoppedValueLimsup_eq_stoppedValue (by rw [hmin]; exact hω.2.ne)]
        have h := hittingAfter_mem_set_of_ne_top (u := M) (s := Ici c) (n := n) hω.2.ne
        simpa [stoppedValue, hmin] using h
      · simp [indicator_of_notMem hω]
    _ ≤ ∫⁻ ω, ENat.toENNReal (min (T ω) (σ ω)) ∂P := hM.lintegral_stoppedValueLimsup_le hTσ hP
    _ ≤ ∫⁻ ω, ENat.toENNReal (σ ω) ∂P :=
      lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (min_le_right _ _)

/-- **The threshold rule of an e-detector has expectation at least the threshold**
[Ram26, (4.5)]. Under every probability measure of the null, the first time after `n` at which an
e-detector reaches `c` has expectation at least `c`. -/
lemma IsEDetector.le_lintegral_hittingAfter (hM : IsEDetector M ℱ S) (hP : P ∈ S)
    [IsProbabilityMeasure P] (c : ℝ≥0∞) (n : ℕ) :
    c ≤ ∫⁻ ω, ENat.toENNReal (hittingAfter M (Ici c) n ω) ∂P := by
  set T := hittingAfter M (Ici c) n
  have hT : IsStoppingTime ℱ T := hM.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  by_cases htop : P {ω | T ω = ⊤} = 0
  · -- `T` is almost surely finite: take `σ = T`
    have h := hM.mul_measure_hittingAfter_le_lintegral hP c n hT
    change c * P {ω | T ω ≤ T ω ∧ T ω < ⊤} ≤ _ at h
    have hset : {ω | T ω ≤ T ω ∧ T ω < ⊤} = {ω | T ω = ⊤}ᶜ := by
      ext ω
      simp [lt_top_iff_ne_top]
    have hone : P {ω | T ω ≤ T ω ∧ T ω < ⊤} = 1 := by
      rw [hset, prob_compl_eq_one_iff (show MeasurableSet {ω | T ω = ⊤} from
        hT.measurable_enat (measurableSet_singleton ⊤))]
      exact htop
    rwa [hone, mul_one] at h
  · rw [lintegral_toENNReal_eq_top_of_measure_ne_zero hT.measurable_enat.aemeasurable htop]
    exact le_top

/-! ### The clock and calibration -/

/-- **The clock is an e-detector**: the process `t ↦ t` has expectation `𝔼 τ` at every stopping
time `τ`. -/
lemma isEDetector_natCast : IsEDetector (fun t _ ↦ (t : ℝ≥0∞)) ℱ S := by
  refine ⟨fun _ ↦ measurable_const, fun τ _ hτ_top P _ ↦ le_of_eq (lintegral_congr fun ω ↦ ?_)⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hτ_top ω)
  simp only [stoppedValue, ← hk, ENat.some_eq_natCast, WithTop.untopA_natCast]
  exact (ENat.toENNReal_coe k).symm

/-- **The calibrated process** `(1 - ρ) M_t + ρ t` of a process `M` [Ram26, proof of
Theorem 4.6, Remark 4.13]: mixing an e-detector with the clock keeps an e-detector and bounds its
first time at a level `c` by `c / ρ`. -/
noncomputable def calibrateDetector (ρ : ℝ≥0∞) (M : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (1 - ρ) * M t ω + ρ * t

/-- The value of the calibrated process. -/
lemma calibrateDetector_apply (ρ : ℝ≥0∞) (M : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) :
    calibrateDetector ρ M t ω = (1 - ρ) * M t ω + ρ * t :=
  rfl

/-- The calibrated process of a process that vanishes at time `0` vanishes at time `0`. -/
lemma calibrateDetector_zero (ρ : ℝ≥0∞) {ω : Ω} (hM : M 0 ω = 0) :
    calibrateDetector ρ M 0 ω = 0 := by
  simp [calibrateDetector, hM]

/-- **The calibrated e-detector** [Ram26, proof of Theorem 4.6]: for `ρ ≤ 1`, the calibrated
process `(1 - ρ) M_t + ρ t` of an e-detector is an e-detector, a convex combination of `M` and the
clock. -/
lemma IsEDetector.calibrateDetector (hM : IsEDetector M ℱ S) {ρ : ℝ≥0∞} (hρ : ρ ≤ 1) :
    IsEDetector (calibrateDetector ρ M) ℱ S :=
  convex_isEDetector ℱ S hM (isEDetector_natCast (ℱ := ℱ) (S := S)) zero_le zero_le
    (tsub_add_cancel_of_le hρ)

/-- **The clock bounds the alarm time** [Ram26, Remark 4.13]: the first time after `n` at which
the calibrated process reaches `c` is at most every time `t ≥ n` with `c ≤ ρ t`. -/
lemma hittingAfter_calibrateDetector_le_of_le_mul {ρ c : ℝ≥0∞} {n t : ℕ} (hnt : n ≤ t)
    (hct : c ≤ ρ * t) (ω : Ω) :
    hittingAfter (calibrateDetector ρ M) (Ici c) n ω ≤ t :=
  hittingAfter_le_of_mem hnt (hct.trans le_add_self)

/-- The first time after `n` at which the calibrated process reaches `c` is at most every time
`t ≥ n` with `c ≤ (1 - ρ) M_t`. -/
lemma hittingAfter_calibrateDetector_le_of_le {ρ c : ℝ≥0∞} {n t : ℕ} (hnt : n ≤ t) {ω : Ω}
    (hct : c ≤ (1 - ρ) * M t ω) :
    hittingAfter (calibrateDetector ρ M) (Ici c) n ω ≤ t :=
  hittingAfter_le_of_mem hnt (hct.trans le_self_add)

end ProbabilityTheory
