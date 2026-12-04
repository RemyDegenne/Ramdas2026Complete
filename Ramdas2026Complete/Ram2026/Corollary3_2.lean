/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem3_1

/-!
# Logarithmic expected sample size

[Ram26, Corollary 3.2]: under the conditions of [Ram26, Theorem 3.1], the level-`α` tests can be
chosen with `𝔼_{Q^∞} τ_α ≤ A_Q + B_Q log (1/α)` for every alternative `Q`. The tests are the
first times at which the e-process of [Ram26, proof of Theorem 3.1] reaches `α⁻¹`
(`ProbabilityTheory.exists_isEProcess_of_scores`), whose expected values are bounded by Wald's bound
on first passage times along the blocks of one bet with a positive drift.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Logarithmic expected sample size** [Ram26, Corollary 3.2]: if finite-block certificates exist,
there are level-`α` sequential tests `τ α`, `α ∈ (0, 1)`, and for every `Q ∈ 𝒬` finite constants
`A, B` with `𝔼_{Q^∞} τ α ≤ A + B log (1/α)`; in particular they have power one. -/
theorem corollary_3_2 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ τ : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ α : ℝ, 0 < α → α < 1 →
        IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
            (ENNReal.ofReal α) ∧ ∀ ω, 1 ≤ τ α ω) ∧
      ∀ Q ∈ Qcal, ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α < 1 →
        ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (A + B * Real.log (1 / α)) := by
  obtain ⟨n, φ, q, hn, hφ, -, hcert⟩ := exists_tests_of_hasFiniteBlockCertificates hQ h
  obtain ⟨n', g, hn', hg, hnull, hpos⟩ := exists_scores_of_tests hP hQ hn hφ fun Q hQm ↦
    let ⟨m, h1, h2⟩ := hcert Q hQm
    ⟨m, h1.trans_lt (EReal.coe_lt_coe_iff.2 h2)⟩
  obtain ⟨E, hE, hEQ⟩ := exists_isEProcess_of_scores hP hn' (fun m ↦ (hg m).1)
    (fun m ↦ (hg m).2) hnull
  refine ⟨fun α ω ↦ max (hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 0 ω) ((1 : ℕ) : WithTop ℕ),
    fun α _ _ ↦ ⟨(hE.isLevelStoppingTime_hittingAfter _).max_natCast 1,
      fun ω ↦ le_max_of_le_right (by simp)⟩, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  obtain ⟨A, B, hAB⟩ := (hEQ Q (hpos Q hQm)).2
  refine ⟨|A| + 1, |B|, fun α hα0 hα1 ↦ ?_⟩
  have hL : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hα0).2 hα1.le)
  calc ∫⁻ ω, ENat.toENNReal (max (hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 0 ω)
        ((1 : ℕ) : WithTop ℕ)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ ≤ ∫⁻ ω, (ENat.toENNReal (hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 0 ω) + 1)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    refine lintegral_mono fun ω ↦ ?_
    have hb (b : ℕ∞) : ENat.toENNReal (max b 1) ≤ ENat.toENNReal b + 1 := by
      rw [← ENat.toENNReal_one, ← ENat.toENNReal_add]
      exact ENat.toENNReal_le.2 (max_le le_self_add le_add_self)
    exact hb _
  _ = ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) + 1 := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  _ ≤ ENNReal.ofReal (A + B * Real.log (1 / α)) + 1 := by gcongr; exact hAB α hα0 hα1.le
  _ ≤ ENNReal.ofReal (|A| + 1 + |B| * Real.log (1 / α)) := by
    have h1 : A + B * Real.log (1 / α) ≤ |A| + |B| * Real.log (1 / α) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self B) hL
      linarith [le_abs_self A]
    have h2 : 0 ≤ |A| + |B| * Real.log (1 / α) := by positivity
    calc ENNReal.ofReal (A + B * Real.log (1 / α)) + 1
    _ ≤ ENNReal.ofReal (|A| + |B| * Real.log (1 / α)) + ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      gcongr
    _ = ENNReal.ofReal (|A| + 1 + |B| * Real.log (1 / α)) := by
      rw [← ENNReal.ofReal_add h2 zero_le_one]
      ring_nf

end Ramdas2026Complete
