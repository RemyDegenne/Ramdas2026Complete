/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem3_23
public import LMLExplore.EValues.BipolarRate.AlmostSure

/-!
# Attainment of the raw KL projection

[Ram26, Corollary 3.26]: one e-process attains the KL projection `Φ(Q)` at every alternative,
almost surely and in expectation, exactly when `Γ = Φ` on the alternatives and countable rate
recovery holds: the e-process grows at most at the rate `Γ ≤ Φ` almost surely
(`ProbabilityTheory.IsEProcess.ae_limsup_log_div_le_bipolarRate`), and Theorem 3.23
(`Ramdas2026Complete.theorem_3_23`) does the rest.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Attainment of the raw KL projection** [Ram26, Corollary 3.26]: some e-process for `𝒫` has
`(1/n) log E_n → Φ(Q)` almost surely and `(1/n) 𝔼 log E_n → Φ(Q)` under every `Q ∈ 𝒬` exactly when
`Γ(Q) = Φ(Q)` throughout `𝒬` and countable rate recovery holds. -/
theorem corollary_3_26 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    (∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
      ∀ Q ∈ Qcal,
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) /
            (n : EReal)) atTop
          (nhds (klInf Q Pcal))) ∧
        Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
            (n : EReal)) atTop
          (nhds (klInf Q Pcal))) ↔
      (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal := by
  constructor
  · rintro ⟨E, hE, hlim⟩
    -- `Φ(Q) ≤ Γ(Q)`, as the e-process grows at most at the rate `Γ(Q)` almost surely
    have hΓ (Q : Measure 𝓧) (hQm : Q ∈ Qcal) : bipolarRate Q Pcal = klInf Q Pcal := by
      have := hQ Q hQm
      refine le_antisymm (bipolarRate_le_klInf Q hP) ?_
      obtain ⟨ω, hω1, hω2⟩ := ((hlim Q hQm).1.and
        (hE.ae_limsup_log_div_le_bipolarRate Q hP)).exists
      exact hω1.limsup_eq.symm.le.trans hω2
    refine ⟨hΓ, hasRateRecovery_of_le_growthRate hP hQ hE fun Q hQm ↦ ?_⟩
    rw [hΓ Q hQm]
    exact (hlim Q hQm).2.liminf_eq.ge
  · rintro ⟨hΓ, hrec⟩
    obtain ⟨E, hcash, -, hlim⟩ := ((theorem_3_23 hP hQ).out 2 3).1 hrec
    refine ⟨E, hcash.1, fun Q hQm ↦ ?_⟩
    rw [← hΓ Q hQm]
    exact hlim Q hQm

end Ramdas2026Complete
