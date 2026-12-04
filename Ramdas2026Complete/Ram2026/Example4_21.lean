/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Ordinary ARL does not characterize testability

[Ram26, Example 4.21]: on `[0, 1] × {0, 1}^ℕ`, the alternative `Q` (uniform times fair bits) has
intrinsic rate `0` against the null of the laws `P_k` that force the `k`-th bit to `1`, so no
finite-block certificate separates it; yet a data-only alarm family has every null average run
length in `[γ, γ + 2)` and robust Lorden delay at most `2`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Ordinary ARL does not characterize testability** [Ram26, Example 4.21]: for `Q` the uniform
law times independent fair bits and `P_k` the same law with the `k`-th bit equal to `1`,
`Γ(Q) = 0` against `𝒫 = {P_k}`, and some alarm family has `γ ≤ 𝔼_{P_k^∞} T_γ < γ + 2` for every `k`
and `γ ≥ 1` and `J_Q(T_γ) ≤ 2` [Ram26, (4.32)]. -/
theorem example_4_21 :
    let Q : Measure (unitInterval × (ℕ → Bool)) := (volume : Measure unitInterval).prod
        (Measure.infinitePi fun _ : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)))
    let Pcal : Set (Measure (unitInterval × (ℕ → Bool))) := Set.range fun k : ℕ ↦
      (volume : Measure unitInterval).prod (Measure.infinitePi fun i : ℕ ↦ if i =
          k then Measure.dirac true else ((2 : ℝ≥0∞)⁻¹ •
              (Measure.dirac true + Measure.dirac false)))
    bipolarRate Q Pcal = 0 ∧
    ∃ T : ℝ → (ℕ → unitInterval × (ℕ → Bool)) → WithTop ℕ,
      (∀ γ : ℝ, 1 ≤ γ → IsAlarmTime (T γ)) ∧ ∀ γ : ℝ, 1 ≤ γ →
        (∀ P ∈ Pcal, ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi
            (fun _ : ℕ ↦ P) ∧
          ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) < ENNReal.ofReal
              (γ + 2)) ∧
        lordenDelay Pcal Q (T γ) ≤ 2 := by
  sorry

end Ramdas2026Complete
