/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Individual testability need not assemble countably

[Ram26, Example 3.21]: on an uncountable set with the countable–cocountable σ-algebra, the
measure `P₀` that is `0` on countable sets and `1` on cocountable ones is a probability measure,
every point mass is perfectly separated from it by one observation, and yet no countable family of
finite-block certificates separates all point masses from `P₀`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- In the countable–cocountable σ-algebra, countable sets are measurable. -/
lemma measurableSet_of_countable_of_eq_generateFrom
    (hm : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom {s | s.Countable}) {s : Set 𝓧}
    (hs : s.Countable) : MeasurableSet s := by
  rw [hm]; exact MeasurableSpace.measurableSet_generateFrom hs

/-- In the countable–cocountable σ-algebra, a measurable set is countable or cocountable. -/
lemma countable_or_countable_compl_of_eq_generateFrom
    (hm : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom {s | s.Countable}) {s : Set 𝓧}
    (hs : MeasurableSet s) : s.Countable ∨ sᶜ.Countable := by
  subst hm
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => exact .inl ht
  | empty => exact .inl countable_empty
  | compl t _ ht => rw [compl_compl]; exact ht.symm
  | iUnion s _ hs =>
    by_cases h : ∃ k, (s k)ᶜ.Countable
    · obtain ⟨k, hk⟩ := h
      exact .inr (hk.mono (compl_subset_compl.2 (subset_iUnion s k)))
    · push Not at h
      exact .inl (countable_iUnion fun k ↦ (hs k).resolve_right (h k))

/-- In the countable–cocountable σ-algebra, every measurable set of `n` observations contains or
misses a box `(Sᶜ)ⁿ` with `S` countable. -/
lemma exists_countable_pi_compl_subset_or_disjoint
    (hm : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom {s | s.Countable}) {n : ℕ}
    {B : Set (Fin n → 𝓧)} (hB : MeasurableSet B) :
    ∃ S : Set 𝓧, S.Countable ∧
      (Set.pi univ (fun _ ↦ Sᶜ) ⊆ B ∨ Disjoint (Set.pi univ (fun _ ↦ Sᶜ)) B) := by
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hB
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    -- a cylinder `{y | y i ∈ A}` with `A` countable or cocountable
    obtain ⟨i, A, hA, rfl⟩ := ht
    rcases countable_or_countable_compl_of_eq_generateFrom hm hA with hA | hA
    · exact ⟨A, hA, .inr (Set.disjoint_left.2 fun y hy hyA ↦ hy i (mem_univ i) hyA)⟩
    · exact ⟨Aᶜ, hA, .inl fun y hy ↦ by simpa using hy i (mem_univ i)⟩
  | empty => exact ⟨∅, countable_empty, .inr (disjoint_empty _)⟩
  | compl t _ ht =>
    obtain ⟨S, hS, h | h⟩ := ht
    · exact ⟨S, hS, .inr (disjoint_compl_right_iff_subset.2 h)⟩
    · exact ⟨S, hS, .inl (subset_compl_iff_disjoint_right.2 h)⟩
  | iUnion s _ hs =>
    choose S hS hSs using hs
    by_cases h : ∃ k, Set.pi univ (fun _ ↦ (S k)ᶜ) ⊆ s k
    · obtain ⟨k, hk⟩ := h
      exact ⟨S k, hS k, .inl (hk.trans (subset_iUnion s k))⟩
    · -- all boxes miss their sets: take the union of the countable sets
      push Not at h
      refine ⟨⋃ k, S k, countable_iUnion hS, .inr (disjoint_iUnion_right.2 fun k ↦ ?_)⟩
      refine ((hSs k).resolve_left (h k)).mono_left (pi_mono fun _ _ ↦ ?_)
      exact compl_subset_compl.2 (subset_iUnion S k)

/-- On an uncountable set with the countable–cocountable σ-algebra, some probability measure
vanishes on the countable sets. -/
lemma exists_isProbabilityMeasure_forall_countable_eq_zero [Uncountable 𝓧]
    (hm : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom {s | s.Countable}) :
    ∃ P₀ : Measure 𝓧, IsProbabilityMeasure P₀ ∧ ∀ s : Set 𝓧, s.Countable → P₀ s = 0 := by
  classical
  -- the outer measure that is `0` on countable sets and `1` on uncountable ones
  let m : OuterMeasure 𝓧 :=
    { measureOf := fun s ↦ if s.Countable then 0 else 1
      empty := by simp
      mono := fun {s₁ s₂} h ↦ by
        by_cases h₂ : s₂.Countable
        · simp [h₂, h₂.mono h]
        · simp only [h₂, ite_false]; split_ifs <;> simp
      iUnion_nat := fun s _ ↦ by
        by_cases h : (⋃ i, s i).Countable
        · simp [h]
        · obtain ⟨i, hi⟩ : ∃ i, ¬ (s i).Countable := by
            by_contra! h'; exact h (countable_iUnion h')
          simp only [h, ite_false]
          exact le_of_eq_of_le (by simp [hi]) (le_tsum _ i) }
  have hm0 : ∀ s, s.Countable → m s = 0 := fun s hs ↦ by simp [m, hs]
  -- countable sets are Carathéodory-measurable
  have hle : ‹MeasurableSpace 𝓧› ≤ m.caratheodory := by
    rw [hm]
    refine MeasurableSpace.generateFrom_le fun s hs ↦
      (OuterMeasure.isCaratheodory_iff_le m).2 fun t ↦ ?_
    rw [hm0 _ (hs.mono inter_subset_right), zero_add]
    exact m.mono sdiff_subset
  refine ⟨m.toMeasure hle, ⟨?_⟩, fun s hs ↦ ?_⟩
  · rw [toMeasure_apply _ _ MeasurableSet.univ]
    simpa [m] using not_countable_univ
  · rw [toMeasure_apply _ _ (measurableSet_of_countable_of_eq_generateFrom hm hs)]
    exact hm0 s hs

/-- **Individual testability need not assemble countably** [Ram26, Example 3.21]: let `𝓧` be
uncountable with the countable–cocountable σ-algebra (generated by the countable sets). Some
probability measure `P₀` vanishes on the countable sets; and for every such `P₀`, each point mass
`δ_x` is perfectly separated by the event `{x}` (`π_1 = 0 < 1`), while no finite-block certificates
exist for the null `{P₀}` against all point masses. -/
theorem example_3_21 [Uncountable 𝓧]
    (hm : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom {s | s.Countable}) :
    (∃ P₀ : Measure 𝓧, IsProbabilityMeasure P₀ ∧ ∀ s : Set 𝓧, s.Countable → P₀ s = 0) ∧
    ∀ P₀ : Measure 𝓧, IsProbabilityMeasure P₀ → (∀ s : Set 𝓧, s.Countable → P₀ s = 0) →
      (∀ x : 𝓧, nullSize {P₀} 1 {y | y 0 = x} = 0 ∧
        Measure.pi (fun _ : Fin 1 ↦ Measure.dirac x) {y | y 0 = x} = 1) ∧
      ¬ HasFiniteBlockCertificates {P₀} (Set.range fun x : 𝓧 ↦ Measure.dirac x) := by
  refine ⟨exists_isProbabilityMeasure_forall_countable_eq_zero hm,
    fun P₀ hP₀ h0 ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · -- `{y | y 0 = x}` is the box `{x}¹`
    have hbox : {y : Fin 1 → 𝓧 | y 0 = x} = Set.pi univ (fun _ ↦ {x}) := by
      ext y; simp [Fin.forall_fin_one]
    have hx := measurableSet_of_countable_of_eq_generateFrom hm (countable_singleton x)
    rw [hbox, nullSize, iSup_singleton, Measure.pi_pi, Measure.pi_pi]
    simp [h0 _ (countable_singleton x), hx]
  · rintro ⟨n, B, -, hB, hsep⟩
    -- one countable set `S` for all certificates, and a point `x ∉ S`
    choose S hS hSB using fun m ↦ exists_countable_pi_compl_subset_or_disjoint hm (hB m)
    obtain ⟨x, hx⟩ : (⋃ m, S m)ᶜ.Nonempty :=
      nonempty_compl.2 fun h ↦ not_countable_univ (h ▸ countable_iUnion hS)
    obtain ⟨m, hlt⟩ := hsep _ ⟨x, rfl⟩
    rw [nullSize, iSup_singleton] at hlt
    have hSm := measurableSet_of_countable_of_eq_generateFrom hm (hS m)
    rcases hSB m with h | h
    · -- `P₀ⁿ(B m) = 1`, which no probability measure exceeds
      have h1 : Measure.pi (fun _ : Fin (n m) ↦ P₀) (Set.pi univ fun _ ↦ (S m)ᶜ) = 1 := by
        rw [Measure.pi_pi]
        simp [(prob_compl_eq_one_iff hSm).2 (h0 _ (hS m))]
      exact (prob_le_one.trans (h1.symm.le.trans (measure_mono h))).not_gt hlt
    · -- `δ_xⁿ(B m) = 0` since `δ_xⁿ` charges the box
      have hxS : x ∈ (S m)ᶜ := fun h ↦ hx (mem_iUnion_of_mem m h)
      have h1 :
          Measure.pi (fun _ : Fin (n m) ↦ Measure.dirac x) (Set.pi univ fun _ ↦ (S m)ᶜ) = 1 := by
        rw [Measure.pi_pi]
        simp [Measure.dirac_apply_of_mem hxS]
      have h0' := measure_mono_null h.subset_compl_left
        ((prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ hSm.compl)).2 h1)
      exact not_lt_zero (h0' ▸ hlt)

end Ramdas2026Complete
