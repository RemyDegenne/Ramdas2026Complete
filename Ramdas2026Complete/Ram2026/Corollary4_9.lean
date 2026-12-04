/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem4_8

/-!
# Detection at attainable rate profiles

[Ram26, Corollary 4.9]: for a profile `0 < r ≤ Γ`, countably many bounded block bets dominating `r`,
a fixed-horizon ARL-valid family with `limsup J_Q(T_γ) / log γ ≤ 1 / r(Q)`, and, for every `η > 0`,
one calibrated e-detector with this delay, are equivalent.

## Main statements

* `Ramdas2026Complete.corollary_4_9`: [Ram26, Corollary 4.9].

## Implementation notes

The proof is that of [Ram26, Theorem 4.8] with the profile `r` in place of `Γ`: the two halves of
that proof are stated for a profile, as `Ramdas2026Complete.exists_detector_of_le_iSup` and
`Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_limsup_le`. The equivalences do not use
`r ≤ Γ`; under it, Proposition 4.7 of [Ram26] shows that the delay bound is sharp.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Detection at attainable rate profiles** [Ram26, Corollary 4.9]: for `r` with
`0 < r(Q) ≤ Γ(Q)` on `𝒬` (infinite values allowed), the following are equivalent: countably many
bounded block bets have `sup_j (1 / n j) 𝔼 log (e j) ≥ r(Q)` on `𝒬`; a fixed-horizon ARL-valid
family
has `limsup J_Q(T_γ) / log γ ≤ 1 / r(Q)` [Ram26, (4.31)]; and for every `η > 0` the threshold family
of one e-detector is optionally ARL-valid, calibrated, and satisfies this bound. The proof does
not use `r(Q) ≤ Γ(Q)`. -/
theorem corollary_4_9 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {r : Measure 𝓧 → EReal}
    (hr : ∀ Q ∈ Qcal, 0 < r Q ∧ r Q ≤ bipolarRate Q Pcal) :
    List.TFAE [
      ∃ (n : ℕ → ℕ) (e : (j : ℕ) → (Fin (n j) → 𝓧) → ℝ), (∀ j, 1 ≤ n j) ∧
        (∀ j, IsBoundedBet Pcal (n j) (e j)) ∧ ∀ Q ∈ Qcal, r Q ≤
          ⨆ j, (((∫ x, Real.log (e j x) ∂Measure.pi (fun _ : Fin (n j) ↦ Q)) / n j : ℝ) : EReal),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal
            (Real.log γ)) atTop ≤
          (r Q).toENNReal⁻¹,
      ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X :=
          fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
        (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
            (ENNReal.ofReal γ)) 1)) ∧
        IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
        ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
            (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop ≤
          (r Q).toENNReal⁻¹] := by
  tfae_have 1 → 3 := fun ⟨_, _, hn, he, hle⟩ _ hη ↦ exists_detector_of_le_iSup hP hQ hn he hle hη
  tfae_have 3 → 2 := fun h ↦ by
    obtain ⟨D, -, -, hvalid, hcal, hlim⟩ := h 1 one_pos
    exact ⟨fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1,
      fun γ hγ ↦ (hvalid γ hγ).isFixedHorizonARLValid hP (hcal γ hγ).1, hlim⟩
  tfae_have 2 → 1 := fun ⟨_, hT, hrate⟩ ↦
    exists_isBoundedBet_le_iSup_of_limsup_le hP hQ (fun Q hQm ↦ (hr Q hQm).1) hT hrate
  tfae_finish

end Ramdas2026Complete
