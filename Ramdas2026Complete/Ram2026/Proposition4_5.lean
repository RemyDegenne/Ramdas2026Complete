/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Fixed-scale universality of e-detectors

[Ram26, Proposition 4.5]: an alarm time is optionally ARL-valid at scale `γ` exactly when it is the
threshold rule at `γ` of an e-detector, and `γ 𝟙{T ≤ t}` is then such an e-detector. E-detectors
are LMLExplore's `ProbabilityTheory.IsEDetector`, whose inequality is asked at everywhere finite
stopping times, with `D_0 = 0`; by [Ram26, Lemma 4.2] this is the paper's notion.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Fixed-scale universality of e-detectors** [Ram26, Proposition 4.5]: for a scale `1 ≤ γ < ∞`
and an alarm time `T`, `T` is optionally ARL-valid at scale `γ` exactly when
`T = inf {t ≥ 1 | D_t ≥ γ}` for some e-detector `D` for `𝒫` with `D_0 = 0`; and then
`D_t = γ 𝟙{T ≤ t}` is one. -/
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
  sorry

end Ramdas2026Complete
