/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.BipolarRate.WeakSemicontinuity
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The KL projection outside a weakly compact null

On a pseudo-metrizable space with its Borel σ-algebra, let the members of a null `S` of probability
measures form a compact set for the topology of weak convergence. Then the smallest relative
entropy `klInf Q S` from a probability measure `Q` outside `S` is positive: the relative entropy
`P ↦ klDiv Q P` is lower semicontinuous, so it attains its infimum on the compact set at some
`P₀ ∈ S`, and `klDiv Q P₀ > 0` since `Q ≠ P₀`. With LMLExplore's
`ProbabilityTheory.bipolarRate_eq_klInf_of_isCompact`, the bipolar rate of every probability
measure outside a weakly compact null is positive [Ram26, Proposition 3.25 (b)].

## Main statements

* `ProbabilityTheory.klInf_pos_of_isCompact`: `0 < klInf Q S` for `Q ∉ S` when `S` is weakly
  compact.

## Implementation notes

A port puts the lemma in `LMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean`, next to
`ProbabilityTheory.lowerSemicontinuous_klInf_of_isCompact`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} [TopologicalSpace 𝓧] {m𝓧 : MeasurableSpace 𝓧}
  [TopologicalSpace.PseudoMetrizableSpace 𝓧] [BorelSpace 𝓧]

/-- **The KL projection outside a weakly compact null is positive** [Ram26, Proposition 3.25 (b)].
On a pseudo-metrizable space with its Borel σ-algebra, if the members of a null `S` of probability
measures form a compact set of `ProbabilityMeasure 𝓧`, then `0 < klInf Q S` for every probability
measure `Q ∉ S`: the lower semicontinuous relative entropy `P ↦ klDiv Q P` attains its infimum on
the compact set, at a measure different from `Q`. -/
lemma klInf_pos_of_isCompact {Q : Measure 𝓧} [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hS_compact : IsCompact {P : ProbabilityMeasure 𝓧 | (P : Measure 𝓧) ∈ S}) (hQ : Q ∉ S) :
    0 < klInf Q S := by
  set K := {P : ProbabilityMeasure 𝓧 | (P : Measure 𝓧) ∈ S}
  rcases S.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp
  have hK : K.Nonempty := ⟨⟨P, hS P hP⟩, hP⟩
  let Q' : ProbabilityMeasure 𝓧 := ⟨Q, ‹_›⟩
  have hlsc : LowerSemicontinuous fun R : ProbabilityMeasure 𝓧 ↦ klDiv Q (R : Measure 𝓧) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      ((continuous_const (y := Q')).prodMk continuous_id)
  obtain ⟨P₀, hP₀, hmin⟩ := hlsc.lowerSemicontinuousOn K |>.exists_isMinOn hK hS_compact
  have hP₀Q : klDiv Q (P₀ : Measure 𝓧) ≠ 0 := fun h ↦
    hQ ((klDiv_eq_zero_iff.1 h).symm ▸ hP₀)
  have hle : klDiv Q (P₀ : Measure 𝓧) ≤ ⨅ P ∈ S, klDiv Q P :=
    le_iInf₂ fun P hP ↦ hmin (a := ⟨P, hS P hP⟩) hP
  rw [klInf_eq_coe_iInf_klDiv fun P hP ↦ by simp [(hS P hP).measure_univ]]
  exact EReal.coe_ennreal_pos.2 (pos_iff_ne_zero.2 hP₀Q |>.trans_le hle)

end ProbabilityTheory
