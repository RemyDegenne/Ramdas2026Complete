/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Proposition3_24
public import Ramdas2026Complete.Ram2026.Proposition3_27

/-!
# Testing at attainable rate profiles

[Ram26, Corollary 3.28]: a profile `0 < r ≤ Γ` is attainable exactly when level-`α` power-one tests
have `limsup 𝔼_Q τ_α / log (1/α) ≤ 1 / r(Q)` at every alternative, and the tests can then be the
threshold family of one e-process.

Attainability is domination by countably many bounded block bets [Ram26, Proposition 3.27 (i)].
The e-process of Lemma 3.22 for such bets has the stated expected stopping times
(`Ramdas2026Complete.exists_isCashHedged_limsup_le`), and conversely the bets of the restarted
tests at the levels `1/k` dominate `r`
(`Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_isLevelStoppingTime`), as in the proof of
Proposition 3.24. The hypothesis `r ≤ Γ` is not used.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Testing at attainable rate profiles** [Ram26, Corollary 3.28]: for a profile with
`0 < r(Q) ≤ Γ(Q)` on `𝒬` (infinite values allowed), the following are equivalent: `r` is
attainable; some level-`α` sequential tests `τ α` have
`limsup_{α → 0} 𝔼_{Q^∞} τ α / log (1/α) ≤ 1 / r(Q)` for every `Q ∈ 𝒬`; and the threshold tests of
one e-process do. The hypothesis `r(Q) ≤ Γ(Q)` is not used by the proof. -/
theorem corollary_3_28 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {r : Measure 𝓧 → EReal}
    (hr : ∀ Q ∈ Qcal, 0 < r Q ∧ r Q ≤ bipolarRate Q Pcal) :
    List.TFAE [
      IsAttainableProfile Pcal Qcal r,
      ∃ τ : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ α : ℝ, 0 < α → α < 1 →
        IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
            (ENNReal.ofReal α)) ∧
        ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
              (Real.log (1 / α))) (nhdsWithin 0 (Ioi 0)) ≤
            (r Q).toENNReal⁻¹,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
        ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
              (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
                  (Real.log (1 / α)))
            (nhdsWithin 0 (Ioi 0)) ≤ (r Q).toENNReal⁻¹] := by
  have hr0 (Q : Measure 𝓧) (hQm : Q ∈ Qcal) : 0 ≤ r Q := (hr Q hQm).1.le
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨m, f, hm, hf, hle⟩ := ((proposition_3_27_i hP hQ).1 r hr0).1 h
    obtain ⟨E, hcash, hE⟩ := exists_isCashHedged_limsup_le hP hm hf
    refine ⟨E, hcash.1, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    exact (hE Q ((hr Q hQm).1.trans_le (hle Q hQm))).2.trans
      (ENNReal.inv_le_inv.2 (EReal.toENNReal_le_toENNReal (hle Q hQm)))
  tfae_have 3 → 2 := fun ⟨E, hE, hlim⟩ ↦
    ⟨fun α ↦ hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 1,
      fun α _ _ ↦ isLevelStoppingTime_hittingAfter_one hE _, hlim⟩
  tfae_have 2 → 1 := fun ⟨τ, hτ, hrate⟩ ↦ by
    obtain ⟨m, f, hm, hf, hle⟩ := exists_isBoundedBet_le_iSup_of_isLevelStoppingTime hP hQ
      (fun Q hQm ↦ (hr Q hQm).1) hτ hrate
    exact ((proposition_3_27_i hP hQ).1 r hr0).2 ⟨m, f, hm, hf, hle⟩
  tfae_finish

end Ramdas2026Complete
