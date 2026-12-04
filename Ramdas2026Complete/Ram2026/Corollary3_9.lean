/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Proposition3_10
public import Ramdas2026Complete.Ram2026.Theorem3_1

/-!
# Geometric characterization of power-one testing

[Ram26, Corollary 3.9]: the conditions of [Ram26, Theorem 3.1] hold exactly when the alternatives
are covered by countably many subfamilies whose block hulls, for some block length each, are at
positive total-variation distance from the hull of the null.

## Main statements

* `Ramdas2026Complete.exists_cover_hullTVDist_pos_of_testSize_lt`: the alternatives detected by
  countably many randomized tests are covered by countably many subfamilies at positive distance.
* `Ramdas2026Complete.corollary_3_9`: [Ram26, Corollary 3.9].

## Implementation notes

Both directions go through condition (vi) of [Ram26, Theorem 3.1], countably many randomized
tests each with power above its size at some alternative. Its subfamilies are those of the
alternatives at which the power of the test `φ m` exceeds a rational `r` above its size; on each
of them, `φ m` has a uniform gap, so that the hulls are at positive distance by the equivalence
(i) ⇔ (ii) of [Ram26, Proposition 3.10] (`exists_testSize_lt_iff_hullTVDist_pos`). Only the
pairs `(m, r)` with `r` above the size of `φ m` and a nonempty subfamily are kept, enumerated by a
surjection from `ℕ`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- [Ram26, proof of Corollary 3.9], the direct part: if every alternative is detected by one of
countably many randomized tests `φ m` of `n m` observations, power above size, then the
alternatives are a countable union of nonempty subfamilies `𝒜 k` with
`d_TV(𝒞_{n' k}, 𝒟_{n' k}(𝒜 k)) > 0` for block lengths `n' k` among the `n m`. -/
lemma exists_cover_hullTVDist_pos_of_testSize_lt {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) {n : ℕ → ℕ}
    {φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ} (hφ : ∀ m, Measurable (φ m) ∧ ∀ x, φ m x ∈ Icc (0 : ℝ) 1)
    (hQφ : ∀ Q ∈ Qcal, ∃ m, testSize Pcal (n m) (φ m) <
      ((∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) : ℝ) : EReal)) :
    ∃ (A : ℕ → Set (Measure 𝓧)) (n' : ℕ → ℕ), (∀ k, (A k).Nonempty ∧ A k ⊆ Qcal) ∧
      Qcal = ⋃ k, A k ∧ (∀ k, ∃ m, n' k = n m) ∧
      ∀ k, 0 < hullTVDist (blockHull Pcal (n' k)) (blockHull (A k) (n' k)) := by
  classical
  -- the alternatives at which the power of `φ m` exceeds `r`
  let B : ℕ × ℚ → Set (Measure 𝓧) := fun p ↦
    {Q ∈ Qcal | (p.2 : ℝ) < ∫ x, φ p.1 x ∂Measure.pi (fun _ : Fin (n p.1) ↦ Q)}
  let good : ℕ × ℚ → Prop := fun p ↦
    testSize Pcal (n p.1) (φ p.1) < ((p.2 : ℝ) : EReal) ∧ (B p).Nonempty
  have hcover : ∀ Q ∈ Qcal, ∃ p, good p ∧ Q ∈ B p := by
    intro Q hQm
    obtain ⟨m, hm⟩ := hQφ Q hQm
    obtain ⟨r, hr₁, hr₂⟩ := EReal.lt_iff_exists_rat_btwn.1 hm
    have hQB : Q ∈ B (m, r) := ⟨hQm, EReal.coe_lt_coe_iff.1 hr₂⟩
    exact ⟨(m, r), ⟨hr₁, Q, hQB⟩, hQB⟩
  obtain ⟨Q₀, hQ₀⟩ := hQne
  obtain ⟨p₀, hp₀, -⟩ := hcover Q₀ hQ₀
  have : Nonempty {p // good p} := ⟨⟨p₀, hp₀⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {p // good p}
  refine ⟨fun k ↦ B (e k), fun k ↦ n (e k).val.1, fun k ↦ ⟨(e k).property.2, fun Q hQ' ↦ hQ'.1⟩, ?_,
    fun k ↦ ⟨(e k).val.1, rfl⟩, fun k ↦ ?_⟩
  · refine subset_antisymm (fun Q hQm ↦ ?_)
      (iUnion_subset fun k Q (hQ' : Q ∈ B (e k)) ↦ hQ'.1)
    obtain ⟨p, hp, hQp⟩ := hcover Q hQm
    obtain ⟨k, hk⟩ := he ⟨p, hp⟩
    exact mem_iUnion.2 ⟨k, hk ▸ hQp⟩
  · refine (exists_testSize_lt_iff_hullTVDist_pos hP (fun Q (hQ' : Q ∈ B (e k)) ↦ hQ Q hQ'.1)
      hPne (e k).property.2 _).1 ⟨φ (e k).val.1, (hφ _).1, (hφ _).2, (e k).property.1.trans_le
        (le_iInf₂ fun Q hQ' ↦ EReal.coe_le_coe_iff.2 hQ'.2.le)⟩

/-- **Geometric characterization of power-one testing** [Ram26, Corollary 3.9]: finite-block
certificates exist exactly when `𝒬` is a countable union of nonempty subfamilies `𝒜 m` with
`d_TV(𝒞_{n m}, 𝒟_{n m}(𝒜 m)) > 0` for some `n m ≥ 1` [Ram26, (3.3)]. -/
theorem corollary_3_9 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) :
    HasFiniteBlockCertificates Pcal Qcal ↔
      ∃ (A : ℕ → Set (Measure 𝓧)) (n : ℕ → ℕ), (∀ m, (A m).Nonempty ∧ A m ⊆ Qcal) ∧
        Qcal = ⋃ m, A m ∧ (∀ m, 1 ≤ n m) ∧
        ∀ m, 0 < hullTVDist (blockHull Pcal (n m)) (blockHull (A m) (n m)) := by
  have h45 := (theorem_3_1 hP hQ).out 5 6
  refine h45.trans ⟨fun ⟨n, φ, hn, hφ, hQφ⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨A, n', hA, hQA, hn', hpos⟩ :=
      exists_cover_hullTVDist_pos_of_testSize_lt hP hQ hPne hQne hφ hQφ
    refine ⟨A, n', hA, hQA, fun k ↦ ?_, hpos⟩
    obtain ⟨m, hm⟩ := hn' k
    exact hm ▸ hn m
  · obtain ⟨A, n, hA, hQA, hn, hpos⟩ := h
    have key : ∀ m, ∃ φ : (Fin (n m) → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        testSize Pcal (n m) φ <
          ⨅ Q ∈ A m, ((∫ x, φ x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) : ℝ) : EReal) := fun m ↦
      (exists_testSize_lt_iff_hullTVDist_pos hP (fun Q hQm ↦ hQ Q ((hA m).2 hQm)) hPne (hA m).1
        (n m)).2 (hpos m)
    choose φ hφm hφ hlt using key
    refine ⟨n, φ, hn, fun m ↦ ⟨hφm m, hφ m⟩, fun Q hQm ↦ ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hQA ▸ hQm)
    exact ⟨m, (hlt m).trans_le (iInf₂_le Q hm)⟩

end Ramdas2026Complete
