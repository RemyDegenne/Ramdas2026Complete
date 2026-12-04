/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.ScoreCertificates
public import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Automatic assembly from continuous certificates

[Ram26, Proposition 3.15]: on a Polish space, if every alternative is separated by a bounded
continuous finite-block score, then finite-block certificates exist.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Automatic assembly from continuous certificates** [Ram26, Proposition 3.15]: on a Polish
space with its Borel σ-algebra, if every `Q ∈ 𝒬` has `n ≥ 1` and a bounded continuous `h` with
`sup_{P ∈ 𝒫} 𝔼_{P^n} h ≤ 0 < 𝔼_{Q^n} h`, then finite-block certificates exist. -/
theorem proposition_3_15 [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧] {Pcal Qcal : Set
    (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hcert : ∀ Q ∈ Qcal, ∃ n : ℕ, 1 ≤ n ∧ ∃ h : (Fin n → 𝓧) → ℝ, Continuous h ∧
      (∃ C, ∀ x, |h x| ≤ C) ∧ (∀ P ∈ Pcal, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0) ∧
      0 < ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)) :
    HasFiniteBlockCertificates Pcal Qcal := by
  -- the admissible continuous scores, and their positivity sets, which are weakly open
  let ι := {p : (n : ℕ) × ((Fin n → 𝓧) → ℝ) // Continuous p.snd ∧ (∃ C, ∀ x, |p.snd x| ≤ C) ∧
    ∀ P ∈ Pcal, ∫ x, p.snd x ∂Measure.pi (fun _ : Fin p.fst ↦ P) ≤ 0}
  let U : ι → Set (ProbabilityMeasure 𝓧) := fun p ↦
    {μ | 0 < ∫ x, p.val.snd x ∂Measure.pi (fun _ : Fin p.val.fst ↦ (μ : Measure 𝓧))}
  have hUo (p : ι) : IsOpen (U p) := by
    obtain ⟨⟨n, h⟩, hc, ⟨C, hC⟩, -⟩ := p
    let f : BoundedContinuousFunction (Fin n → 𝓧) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨h, hc⟩ (2 * C) fun x y ↦ by
        change |h x - h y| ≤ 2 * C
        exact abs_le.2 ⟨by linarith [abs_le.1 (hC x), abs_le.1 (hC y)],
          by linarith [abs_le.1 (hC x), abs_le.1 (hC y)]⟩
    -- `μ ↦ 𝔼_{μ^n} h` is weakly continuous, since `μ ↦ μ^n` is
    have hcont : Continuous fun μ : ProbabilityMeasure 𝓧 ↦
        ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ (μ : Measure 𝓧)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id))
    exact isOpen_lt continuous_const hcont
  -- the weak topology is second countable: countably many of these sets cover the alternatives
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have : Countable T := hT.to_subtype
  refine hasFiniteBlockCertificates_of_scores (ι := T) hP hQ (n := fun p ↦ p.val.val.fst)
    (h := fun p ↦ p.val.val.snd) (fun p ↦ p.val.prop.left.measurable)
    (fun p ↦ p.val.prop.right.left) (fun p ↦ p.val.prop.right.right) fun Q hQ' ↦ ?_
  obtain ⟨n, -, h, hc, hb, hnull, hQh⟩ := hcert Q hQ'
  have : (⟨Q, hQ Q hQ'⟩ : ProbabilityMeasure 𝓧) ∈ ⋃ i ∈ T, U i := by
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨⟨n, h⟩, hc, hb, hnull⟩, hQh⟩
  obtain ⟨p, hp, hQp⟩ := mem_iUnion₂.1 this
  exact ⟨⟨p, hp⟩, hQp⟩

end Ramdas2026Complete
