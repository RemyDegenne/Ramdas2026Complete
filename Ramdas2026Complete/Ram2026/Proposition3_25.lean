/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Sufficient conditions for countable rate recovery

[Ram26, Proposition 3.25]: countable rate recovery holds when the alternatives are separable for
the total variation distance, with no condition on the null; or, on a Polish space, when the KL
projection `Φ` is weakly lower semicontinuous at every alternative, in which case `Γ = Φ` on the
alternatives, in particular for every weakly compact null. The domination example of (a) is not
formalized.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Separable alternatives** [Ram26, Proposition 3.25 (a)]: if `𝒬` is separable for the total
variation distance, countable rate recovery holds. -/
theorem proposition_3_25_a {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hsep : IsTVSeparable Qcal) :
    HasRateRecovery Pcal Qcal := by
  sorry

/-- **Lower semicontinuous KL projections** [Ram26, Proposition 3.25 (b)]: on a Polish space with
its Borel σ-algebra, if `Φ = klInf · 𝒫` is weakly lower semicontinuous at every `Q ∈ 𝒬`, then
`Γ(Q) = Φ(Q)` on `𝒬` and countable rate recovery holds. -/
theorem proposition_3_25_b [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]
    {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal,
        IsProbabilityMeasure Q)
    (hlsc : ∀ Q : ProbabilityMeasure 𝓧, (Q : Measure 𝓧) ∈ Qcal →
      LowerSemicontinuousAt (fun μ : ProbabilityMeasure 𝓧 ↦ klInf (μ : Measure 𝓧) Pcal) Q) :
    (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal := by
  sorry

/-- **Weakly compact nulls** [Ram26, Proposition 3.25 (b)]: on a Polish space with its Borel
σ-algebra, for a weakly compact null, `Γ(Q) = Φ(Q)` on `𝒬` and countable rate recovery holds. -/
theorem proposition_3_25_compact [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]
    {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hcpt : IsCompact {μ : ProbabilityMeasure 𝓧 |
        (μ : Measure 𝓧) ∈ Pcal}) :
    (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal := by
  sorry

end Ramdas2026Complete
