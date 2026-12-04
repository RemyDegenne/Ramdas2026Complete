/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Universal sequential goodness-of-fit

[Ram26, Example 5.1]: on a countably generated space, one-observation scores separate every
probability measure from a fixed `P₀`, so that one power-one sequential test, and one change
detector, work against every alternative `Q ≠ P₀`.

The certificates are events of one observation. A countable generating π-system containing the
whole space determines the probability measures, so every `Q ≠ P₀` gives one of its sets `A` a
probability different from `P₀ (A)`: then `A` or its complement has a larger probability under `Q`
than under `P₀`.

## Main statements

* `hasFiniteBlockCertificates_of_iSup_lt`: one-observation events `S m` such that every alternative
  gives one of them a probability larger than every null does are finite-block certificates.
* `hasFiniteBlockCertificates_singleton_of_ne`: [Ram26, Corollary 3.6], the implication from
  countably many separating sets to finite-block certificates for a simple null.
* `example_5_1`: [Ram26, Example 5.1].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- One-observation events `S m` such that every `Q ∈ 𝒬` has `Q (S m) > sup_{P ∈ 𝒫} P (S m)` for
some `m` are finite-block certificates, with blocks of one observation. The measures need not be
probability measures. -/
lemma hasFiniteBlockCertificates_of_iSup_lt {Pcal Qcal : Set (Measure 𝓧)} {S : ℕ → Set 𝓧}
    (hS : ∀ m, MeasurableSet (S m)) (hsep : ∀ Q ∈ Qcal, ∃ m, ⨆ P ∈ Pcal, P (S m) < Q (S m)) :
    HasFiniteBlockCertificates Pcal Qcal := by
  have h (μ : Measure 𝓧) (m : ℕ) :
      Measure.pi (fun _ : Fin 1 ↦ μ) (MeasurableEquiv.funUnique (Fin 1) 𝓧 ⁻¹' S m) = μ (S m) :=
    (measurePreserving_funUnique μ (Fin 1)).measure_preimage (hS m).nullMeasurableSet
  refine ⟨fun _ ↦ 1, fun m ↦ MeasurableEquiv.funUnique (Fin 1) 𝓧 ⁻¹' S m, fun _ ↦ le_rfl,
    fun m ↦ (hS m).preimage (MeasurableEquiv.measurable _), fun Q hQ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hsep Q hQ
  exact ⟨m, by simpa only [nullSize, h] using hm⟩

/-- **Separating sets give certificates for a simple null** [Ram26, Corollary 3.6], the implication
from countably many measurable sets `A j` such that every `Q ∈ 𝒬` has `Q (A j) ≠ P₀ (A j)` for some
`j` to finite-block certificates for `{P₀}`: the sets `A j` and their complements are certificates
of one observation. -/
lemma hasFiniteBlockCertificates_singleton_of_ne {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀]
    {Qcal : Set (Measure 𝓧)} (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {A : ℕ → Set 𝓧}
    (hA : ∀ j, MeasurableSet (A j)) (hsep : ∀ Q ∈ Qcal, ∃ j, Q (A j) ≠ P₀ (A j)) :
    HasFiniteBlockCertificates {P₀} Qcal := by
  refine hasFiniteBlockCertificates_of_iSup_lt
    (S := fun m ↦ if Even m then A (m / 2) else (A (m / 2))ᶜ)
    (fun m ↦ by split_ifs <;> simp [hA]) fun Q hQ' ↦ ?_
  have := hQ Q hQ'
  obtain ⟨j, hj⟩ := hsep Q hQ'
  rcases hj.lt_or_gt with h | h
  · refine ⟨2 * j + 1, ?_⟩
    have h1 : ¬ Even (2 * j + 1) := by simp
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp only [iSup_singleton, h1, h2, ite_false]
    rw [prob_compl_eq_one_sub (hA j), prob_compl_eq_one_sub (hA j)]
    exact ((ENNReal.cancel_of_ne ENNReal.one_ne_top).tsub_lt_tsub_iff_left_of_le
      (ENNReal.cancel_of_ne (measure_ne_top _ _)) prob_le_one).2 h
  · exact ⟨2 * j, by simpa using h⟩

/-- **Universal sequential goodness-of-fit** [Ram26, Example 5.1]: on a countably generated space,
finite-block certificates exist for the null `{P₀}` against all probability measures `Q ≠ P₀`. -/
theorem example_5_1 [MeasurableSpace.CountablyGenerated 𝓧] (P₀ : Measure 𝓧)
    [IsProbabilityMeasure P₀] :
    HasFiniteBlockCertificates {P₀} {Q | IsProbabilityMeasure Q ∧ Q ≠ P₀} := by
  obtain ⟨C, hCc, hCpi, hCuniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := 𝓧)
  obtain ⟨A, rfl⟩ := hCc.exists_eq_range ⟨_, hCuniv⟩
  have hA (j : ℕ) : MeasurableSet (A j) := by
    rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom (mem_range_self j)
  refine hasFiniteBlockCertificates_singleton_of_ne (fun Q hQ ↦ hQ.1) hA fun Q ⟨hQ, hne⟩ ↦ ?_
  by_contra! h
  exact hne (ext_of_generate_finite _ hgen hCpi (by rintro _ ⟨j, rfl⟩; exact h j) (by simp))

end Ramdas2026Complete
