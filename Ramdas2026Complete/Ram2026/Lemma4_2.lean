/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Ramdas2026Complete.ForLMLExplore.EValues.Detection.Basic

/-!
# Bounded stopping times suffice for e-detectors

[Ram26, Lemma 4.2]: a nonnegative adapted process with `𝔼 D_σ ≤ 𝔼 σ` at every bounded stopping time
has `𝔼 D_τ ≤ 𝔼 τ` at every stopping time, with the value `liminf_t D_t` at `∞`. This is the
i.i.d. case of `ProbabilityTheory.lintegral_liminf_stoppedValue_le_of_bounded`, which holds for
every measure and every filtration.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Bounded stopping times suffice for e-detectors** [Ram26, Lemma 4.2]: if
`𝔼_{P^∞} D_σ ≤ 𝔼_{P^∞} σ` for every bounded stopping time `σ`, then the same holds for every
stopping time `τ`, with `D_∞ = liminf_t D_t`. -/
theorem lemma_4_2 {D : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hD : Adapted (Filtration.piLT (X :=
    fun _ : ℕ ↦ 𝓧)) D) {P : Measure 𝓧}
    (h : ∀ σ : (ℕ → 𝓧) → WithTop ℕ, IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) σ →
        (∃ N : ℕ, ∀ ω, σ ω ≤ N) →
      ∫⁻ ω, stoppedValue D σ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ ∫⁻ ω, ENat.toENNReal
          (σ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P))
    {τ : (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ) :
    ∫⁻ ω, (if τ ω = ⊤ then liminf
        (fun n ↦ D n ω) atTop else stoppedValue D τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) :=
  lintegral_liminf_stoppedValue_le_of_bounded hD h hτ

end Ramdas2026Complete
