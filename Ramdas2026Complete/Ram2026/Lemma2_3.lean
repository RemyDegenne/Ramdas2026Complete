/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Bounded stopping times suffice for e-processes

[Ram26, Lemma 2.3]: a nonnegative adapted process whose stopped values have expectation at most
one at every bounded stopping time has expectation at most one at every stopping time, with the
value `liminf_n E n` at `∞`. LMLExplore's `ProbabilityTheory.IsEProcess` asks for bounded stopping
times, and `ProbabilityTheory.IsEProcess.isEVar_stoppedValue_liminf` gives the conclusion.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Bounded stopping times suffice** [Ram26, Lemma 2.3]: if `𝔼_{P^∞} E_σ ≤ 1` for every bounded
stopping time `σ`, then `𝔼_{P^∞} E_τ ≤ 1` for every stopping time `τ`, with `E_∞ = liminf_n E_n`. -/
theorem lemma_2_3 {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : Adapted (Filtration.piLT (X :=
    fun _ : ℕ ↦ 𝓧)) E) {P : Measure 𝓧}
    (h : ∀ σ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) σ →
        (∃ N : ℕ, ∀ ω, σ ω ≤ N) →
      ∫⁻ ω, stoppedValue E σ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1)
    {τ : (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ) :
    ∫⁻ ω, (if τ ω = ⊤ then liminf (fun n ↦ E n ω) atTop else stoppedValue E τ ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1 := by
  have hEP : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      {Measure.infinitePi (fun _ : ℕ ↦ P)} := by
    refine ⟨hE, fun σ hσ N hσN ↦ ⟨?_, fun Q hQ ↦ ?_⟩⟩
    · exact (stronglyMeasurable_stoppedValue_of_le
        hE.stronglyAdapted.isStronglyProgressive_of_discrete hσ hσN).measurable.mono
          ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).le N) le_rfl
    · rw [Set.mem_singleton_iff.1 hQ]
      exact h σ hσ ⟨N, hσN⟩
  exact (hEP.isEVar_stoppedValue_liminf hτ).lintegral_le_one rfl

end Ramdas2026Complete
