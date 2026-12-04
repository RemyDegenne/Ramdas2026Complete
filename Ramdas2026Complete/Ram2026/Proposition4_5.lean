/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Ramdas2026Complete.ForLMLExplore.EValues.Detection.Basic

/-!
# Fixed-scale universality of e-detectors

[Ram26, Proposition 4.5]: an alarm time is optionally ARL-valid at scale `γ` exactly when it is the
threshold rule at `γ` of an e-detector, and `γ 𝟙{T ≤ t}` is then such an e-detector. E-detectors
are LMLExplore's `ProbabilityTheory.IsEDetector`, whose inequality is asked at everywhere finite
stopping times, with `D_0 = 0`; by [Ram26, Lemma 4.2] this is the paper's notion.

## Main statements

* `Ramdas2026Complete.isOptionallyARLValid_hittingAfter`: the threshold rule of an e-detector is
  optionally ARL-valid [Ram26, proof of Proposition 4.5].
* `Ramdas2026Complete.isEDetector_ite_le`: the canonical witness `γ 𝟙{T ≤ t}` of an optionally
  ARL-valid alarm time is an e-detector, whose threshold rule at `γ` is `T`.
* `Ramdas2026Complete.proposition_4_5`: [Ram26, Proposition 4.5].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The first time at or after `1` at which an adapted process enters a measurable set is an
alarm time. -/
lemma isAlarmTime_hittingAfter {D : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hD : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) D) {s : Set ℝ≥0∞}
    (hs : MeasurableSet s) : IsAlarmTime (hittingAfter D s 1) :=
  ⟨hD.isStoppingTime_hittingAfter hs, fun _ ↦ le_hittingAfter _⟩

/-- **The threshold rule of an e-detector is optionally ARL-valid** [Ram26, proof of
Proposition 4.5]: for an e-detector `D` and a scale `γ ∉ {0, ∞}`, the alarm
`T = inf {t ≥ 1 | D_t ≥ γ}` has `P^∞(T ≤ σ, T < ∞) ≤ 𝔼_{P^∞} σ / γ` at every stopping time `σ`,
by the e-detector inequality at `T ∧ σ`. -/
lemma isOptionallyARLValid_hittingAfter {Pcal : Set (Measure 𝓧)} {D : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hD : IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)) {γ : ℝ≥0∞}
    (hγ0 : γ ≠ 0) (hγtop : γ ≠ ⊤) :
    IsOptionallyARLValid Pcal γ (hittingAfter D (Ici γ) 1) := by
  refine ⟨isAlarmTime_hittingAfter hD.adapted measurableSet_Ici, fun P hP σ hσ ↦ ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl hγ0) (Or.inl hγtop), mul_comm]
  exact hD.mul_measure_hittingAfter_le_lintegral (infinitePi_mem_iidNull hP) γ 1 hσ

/-- **The canonical witness** [Ram26, Proposition 4.5]: for an alarm time `T` that is optionally
ARL-valid at a scale `γ ∉ {0, ∞}`, the process `D_t = γ 𝟙{T ≤ t}` is an e-detector: at a stopping
time `τ`, its expectation is `γ P^∞(T ≤ τ) ≤ 𝔼 τ`. -/
lemma isEDetector_ite_le {Pcal : Set (Measure 𝓧)} {γ : ℝ≥0∞} (hγ0 : γ ≠ 0) (hγtop : γ ≠ ⊤)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsOptionallyARLValid Pcal γ T) :
    IsEDetector (fun (t : ℕ) ω ↦ if T ω ≤ (t : WithTop ℕ) then γ else 0)
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) := by
  refine ⟨fun t ↦ Measurable.ite (hT.1.1.measurableSet_le t) measurable_const measurable_const,
    fun τ hτ hτ_top ↦ forall_mem_iidNull.2 fun P hP ↦ ?_⟩
  set A := {ω | T ω ≤ τ ω ∧ T ω < ⊤}
  have hA : MeasurableSet A :=
    (hT.1.1.measurable_enat.prodMk hτ.measurable_enat) (Set.to_countable
      {p : ℕ∞ × ℕ∞ | p.1 ≤ p.2 ∧ p.1 < ⊤}).measurableSet
  -- at a finite time `τ`, the process is `γ` exactly on `A`
  have hval (ω : ℕ → 𝓧) : stoppedValue (fun (t : ℕ) ω ↦ if T ω ≤ (t : WithTop ℕ) then γ else 0)
      τ ω = A.indicator (fun _ ↦ γ) ω := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, τ ω = k := ⟨_, (WithTop.natCast_untopA (hτ_top ω)).symm⟩
    simp only [stoppedValue, hk, WithTop.untopA_natCast]
    by_cases hTk : T ω ≤ k
    · rw [ite_eq_left hTk, indicator_of_mem (show ω ∈ A from
        ⟨by rw [hk]; exact hTk, lt_of_le_of_lt hTk (WithTop.natCast_lt_top k)⟩)]
    · rw [ite_eq_right hTk, indicator_of_notMem (show ω ∉ A from fun h ↦ hTk (hk ▸ h.1))]
  simp_rw [hval]
  rw [lintegral_indicator_const hA, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hγ0)
    (Or.inl hγtop)]
  exact hT.2 P hP τ hτ

/-- The threshold rule at `γ ≠ 0` of the canonical witness `γ 𝟙{T ≤ t}` of an alarm time `T` is
`T`. -/
lemma hittingAfter_ite_le {γ : ℝ≥0∞} (hγ0 : γ ≠ 0) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsAlarmTime T) :
    T = hittingAfter (fun (t : ℕ) ω ↦ if T ω ≤ (t : WithTop ℕ) then γ else 0) (Ici γ) 1 := by
  funext ω
  refine (hittingAfter_apply_eq_of_forall_mem_iff (hT.2 ω) fun i _ ↦ ?_).symm
  by_cases hi : T ω ≤ i
  · simp [hi]
  · simp [hi, hγ0]

/-- **Fixed-scale universality of e-detectors** [Ram26, Proposition 4.5]: for a scale `1 ≤ γ < ∞`
and an alarm time `T`, `T` is optionally ARL-valid at scale `γ` exactly when
`T = inf {t ≥ 1 | D_t ≥ γ}` for some e-detector `D` for `𝒫` with `D_0 = 0`; and then
`D_t = γ 𝟙{T ≤ t}` is one.

The proof does not use that the members of `𝒫` are probability measures; the statement keeps the
hypothesis, as the paper does. -/
@[nolint unusedArguments]
theorem proposition_4_5 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {γ : ℝ} (hγ : 1 ≤ γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsAlarmTime T) :
    (IsOptionallyARLValid Pcal (ENNReal.ofReal γ) T ↔
      ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
          (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧ T = hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
    (IsOptionallyARLValid Pcal (ENNReal.ofReal γ) T →
      IsEDetector (fun (t : ℕ) ω ↦ if T ω ≤ (t : WithTop ℕ) then ENNReal.ofReal γ else 0)
          (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
      T = hittingAfter (fun (t : ℕ) ω ↦ if T ω ≤ (t : WithTop ℕ) then ENNReal.ofReal γ else 0)
        (Ici (ENNReal.ofReal γ)) 1) := by
  -- the members of `𝒫` need not be probability measures
  have _ := hP
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hγtop : ENNReal.ofReal γ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcanon (hT' : IsOptionallyARLValid Pcal (ENNReal.ofReal γ) T) :=
    And.intro (isEDetector_ite_le hγ0 hγtop hT') (hittingAfter_ite_le hγ0 hT)
  refine ⟨⟨fun hT' ↦ ⟨_, (hcanon hT').1, fun ω ↦ ?_, (hcanon hT').2⟩, ?_⟩, hcanon⟩
  · -- the canonical witness vanishes at time `0`, since `T ≥ 1`
    have h1 : T ω ≠ 0 := fun h ↦ by simpa [h] using hT.2 ω
    simp [h1]
  · rintro ⟨D, hD, -, rfl⟩
    exact isOptionallyARLValid_hittingAfter hD hγ0 hγtop

end Ramdas2026Complete
