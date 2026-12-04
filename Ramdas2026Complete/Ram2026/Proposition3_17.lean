/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.ScoreCertificates
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Countable discrete sample spaces

[Ram26, Proposition 3.17]: on a countable discrete sample space, finite-block certificates exist
exactly when every alternative lies outside the `ℓ¹`-closure of the null, and bounded symmetric
two-observation scores then suffice.

The `ℓ¹` distance of two laws on a countable space is their total-variation distance
(`MeasureTheory.tvDist_eq_tsum_abs_singleton`). Certificates force a positive distance since
`d_TV(P^n, Q^n) ≤ n d_TV(P, Q)`. Conversely, the paper uses the kernel `1{x = y}` and the
continuous assembly of Proposition 3.15 of [Ram26]; here the scores are explicit and countably
many from the start: `c - ∑_{(z, a) ∈ F} (1{x = z} - a) (1{y = z} - a)`, for a finite set `F` of
points with rational weights `a` and a rational `c`, whose mean under `P²` is
`c - ∑_{(z, a) ∈ F} (P {z} - a)²`. A finite set carrying most of the mass of `Q`, the
Cauchy–Schwarz inequality and rational approximations of the masses of `Q` give such a score for
every alternative at positive distance from the null.

## Main statements

* `Ramdas2026Complete.exists_le_tvDist_of_hasFiniteBlockCertificates`: [Ram26, proof of
  Proposition 3.17], necessity, on any measurable space.
* `Ramdas2026Complete.exists_finset_rat_of_le_tvDist`: [Ram26, proof of Proposition 3.17], the
  degree-two score of an alternative at positive distance from the null.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Certificates force a positive total-variation distance** [Ram26, proof of
Proposition 3.17]: if finite-block certificates exist, every alternative `Q` has `ε > 0` with
`ε ≤ d_TV(P, Q)` for every `P ∈ 𝒫`, since `Q^n(B) ≤ P^n(B) + n d_TV(Q, P)`. -/
lemma exists_le_tvDist_of_hasFiniteBlockCertificates {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hcert : HasFiniteBlockCertificates Pcal Qcal) :
    ∀ Q ∈ Qcal, ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ Pcal, ε ≤ tvDist P Q := by
  obtain ⟨n, B, hn, hB, hsep⟩ := hcert
  intro Q hQ'
  have := hQ Q hQ'
  obtain ⟨m, hm⟩ := hsep Q hQ'
  have hN : (0 : ℝ) < n m := by exact_mod_cast hn m
  have hfin : nullSize Pcal (n m) (B m) ≠ ∞ := ne_top_of_lt hm
  have hQfin : Measure.pi (fun _ : Fin (n m) ↦ Q) (B m) ≠ ∞ := measure_ne_top _ _
  refine ⟨((Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)).toReal -
    (nullSize Pcal (n m) (B m)).toReal) / n m,
    div_pos (sub_pos.2 ((ENNReal.toReal_lt_toReal hfin hQfin).2 hm)) hN, fun P hP' ↦ ?_⟩
  have := hP P hP'
  -- `Q^N(B) ≤ P^N(B) + N d_TV(Q, P) ≤ π_N(B) + N d_TV(Q, P)`
  have h1 : Measure.pi (fun _ : Fin (n m) ↦ Q) (B m) ≤
      nullSize Pcal (n m) (B m) + n m * etvDist Q P := by
    calc Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)
        ≤ Measure.pi (fun _ : Fin (n m) ↦ P) (B m) +
          etvDist (Measure.pi fun _ : Fin (n m) ↦ Q) (Measure.pi fun _ : Fin (n m) ↦ P) :=
        measure_le_add_etvDist _ _ (hB m)
      _ ≤ nullSize Pcal (n m) (B m) + n m * etvDist Q P := by
        gcongr
        · exact le_iSup₂ (f := fun P (_ : P ∈ Pcal) ↦ Measure.pi (fun _ : Fin (n m) ↦ P) (B m))
            P hP'
        · simpa using etvDist_pi_const_le_card_mul (ι := Fin (n m)) Q P
  have hne : (n m : ℝ≥0∞) * etvDist Q P ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (etvDist_ne_top Q P)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hne⟩) h1
  rw [ENNReal.toReal_add hfin hne, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
  have htv : (etvDist Q P).toReal = tvDist P Q := by rw [tvDist_comm]; rfl
  rw [div_le_iff₀ hN]
  rw [htv] at h2
  linarith

/-- The mean under `P²` of the score `c - ∑_{(z, a) ∈ F} (1{x = z} - a) (1{y = z} - a)` is
`c - ∑_{(z, a) ∈ F} (P {z} - a)²`. -/
lemma integral_prod_sub_sum_indicator [MeasurableSingletonClass 𝓧] (P : Measure 𝓧)
    [IsProbabilityMeasure P] (F : Finset (𝓧 × ℚ)) (c : ℝ) :
    ∫ p, (c - ∑ w ∈ F, (({w.1} : Set 𝓧).indicator 1 p.1 - (w.2 : ℝ)) *
      (({w.1} : Set 𝓧).indicator 1 p.2 - (w.2 : ℝ))) ∂(P.prod P) =
      c - ∑ w ∈ F, (P.real {w.1} - w.2) ^ 2 := by
  have hi (w : 𝓧 × ℚ) : Integrable (({w.1} : Set 𝓧).indicator (1 : 𝓧 → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
  have hg (w : 𝓧 × ℚ) :
      Integrable (fun x ↦ ({w.1} : Set 𝓧).indicator (1 : 𝓧 → ℝ) x - (w.2 : ℝ)) P :=
    (hi w).sub (integrable_const _)
  have hg' (w : 𝓧 × ℚ) :
      ∫ x, (({w.1} : Set 𝓧).indicator (1 : 𝓧 → ℝ) x - (w.2 : ℝ)) ∂P = P.real {w.1} - w.2 := by
    rw [integral_sub (hi w) (integrable_const _),
      integral_indicator_one (measurableSet_singleton _), integral_const, probReal_univ, one_smul]
  rw [integral_sub (integrable_const _)
      (integrable_finsetSum _ fun w _ ↦ (hg w).mul_prod (hg w)), integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun w _ ↦ (hg w).mul_prod (hg w)]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_prod_mul (fun x ↦ ({w.1} : Set 𝓧).indicator (1 : 𝓧 → ℝ) x - (w.2 : ℝ))
    (fun x ↦ ({w.1} : Set 𝓧).indicator (1 : 𝓧 → ℝ) x - (w.2 : ℝ)), hg', sq]

/-- **A degree-two score from a positive distance** [Ram26, proof of Proposition 3.17]: on a
countable discrete space, if `ε ≤ d_TV(P, Q)` for every `P ∈ 𝒫`, some finite set `F` of points with
rational weights and some rational `c` have `c ≤ ∑_{(z, a) ∈ F} (P {z} - a)²` for every `P ∈ 𝒫` and
`∑_{(z, a) ∈ F} (Q {z} - a)² < c`. -/
lemma exists_finset_rat_of_le_tvDist [Countable 𝓧] [DiscreteMeasurableSpace 𝓧]
    {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 < ε) (hsep : ∀ P ∈ Pcal, ε ≤ tvDist P Q) :
    ∃ (F : Finset (𝓧 × ℚ)) (c : ℚ),
      (∀ P ∈ Pcal, (c : ℝ) ≤ ∑ w ∈ F, (P.real {w.1} - w.2) ^ 2) ∧
      ∑ w ∈ F, (Q.real {w.1} - w.2) ^ 2 < c := by
  classical
  -- a finite set `F₀` carrying all but `ε / 8` of the mass of `Q`
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Finset 𝓧, 1 - ε / 8 < Q.real F₀ := by
    have : Nonempty 𝓧 := nonempty_of_isProbabilityMeasure Q
    obtain ⟨e, he⟩ := exists_surjective_nat 𝓧
    have hmono : Monotone fun N : ℕ ↦ (((Finset.range N).image e : Finset 𝓧) : Set 𝓧) :=
      fun N N' hNN' ↦ Finset.coe_subset.2
        (Finset.image_subset_image (Finset.range_subset_range.2 hNN'))
    have hU : ⋃ N : ℕ, (((Finset.range N).image e : Finset 𝓧) : Set 𝓧) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨N, rfl⟩ := he x
      exact mem_iUnion.2 ⟨N + 1, Finset.mem_coe.2
        (Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_self N)))⟩
    have ht := tendsto_measure_iUnion_atTop (μ := Q) hmono
    rw [hU, measure_univ] at ht
    have hlt : ENNReal.ofReal (1 - ε / 8) < 1 := by
      rw [ENNReal.ofReal_lt_one]; linarith
    obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
    refine ⟨(Finset.range N).image e, ?_⟩
    rcases le_or_gt 0 (1 - ε / 8) with h | h
    · exact (ENNReal.ofReal_lt_iff_lt_toReal h (measure_ne_top _ _)).1 hN
    · exact h.trans_le measureReal_nonneg
  -- every law of the null is `3 ε / 8`-far from `Q` on `F₀`
  have hfar (P : Measure 𝓧) (hP' : P ∈ Pcal) :
      3 * ε / 8 < ∑ z ∈ F₀, |P.real {z} - Q.real {z}| := by
    have := hP P hP'
    have hsum : ∑' z, (F₀ : Set 𝓧).indicator (fun z ↦ ‖P.real {z} - Q.real {z}‖ₑ) z =
        ∑ z ∈ F₀, ‖P.real {z} - Q.real {z}‖ₑ := by
      rw [tsum_eq_sum (s := F₀) fun z hz ↦ by simp [hz]]
      exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
    have hle : etvDist P Q ≤ ∑ z ∈ F₀, ‖P.real {z} - Q.real {z}‖ₑ + P (F₀ : Set 𝓧)ᶜ +
        Q (F₀ : Set 𝓧)ᶜ := by
      rw [etvDist_eq_tsum_enorm_singleton, ← hsum,
        ← Measure.tsum_indicator_apply_singleton P _ F₀.measurableSet.compl,
        ← Measure.tsum_indicator_apply_singleton Q _ F₀.measurableSet.compl, ← tsum_add,
        ← tsum_add]
      refine tsum_le_tsum fun z ↦ ?_
      by_cases hz : z ∈ F₀
      · simp [hz]
      · have hz' : z ∉ (F₀ : Set 𝓧) := by simpa using hz
        rw [indicator_of_notMem hz', indicator_of_mem (mem_compl hz'),
          indicator_of_mem (mem_compl hz'), zero_add]
        calc ‖P.real {z} - Q.real {z}‖ₑ ≤ ‖P.real {z}‖ₑ + ‖Q.real {z}‖ₑ := eNorm_sub_le
          _ = P {z} + Q {z} := by
            rw [Real.eNorm_eq_ofReal measureReal_nonneg, Real.eNorm_eq_ofReal measureReal_nonneg,
              ofReal_measureReal, ofReal_measureReal]
    have hS : ∑ z ∈ F₀, ‖P.real {z} - Q.real {z}‖ₑ ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ eNorm_ne_top
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hS, measure_ne_top _ _⟩, measure_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hS, measure_ne_top _ _⟩) (measure_ne_top _ _),
      ENNReal.toReal_add hS (measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top] at hle'
    simp only [toReal_eNorm, Real.norm_eq_abs] at hle'
    have htv : tvDist P Q ≤ ∑ z ∈ F₀, |P.real {z} - Q.real {z}| + P.real (F₀ : Set 𝓧)ᶜ +
        Q.real (F₀ : Set 𝓧)ᶜ := hle'
    rw [probReal_compl_eq_one_sub F₀.measurableSet, probReal_compl_eq_one_sub F₀.measurableSet,
      ← sum_measureReal_singleton, ← sum_measureReal_singleton] at htv
    rw [← sum_measureReal_singleton] at hF₀
    have hdiff : ∑ z ∈ F₀, Q.real {z} - ∑ z ∈ F₀, P.real {z} ≤
        ∑ z ∈ F₀, |P.real {z} - Q.real {z}| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun z _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
    linarith [hsep P hP']
  -- by Cauchy–Schwarz, `∑_{z ∈ F₀} (P {z} - Q {z})² ≥ η` on the null
  set η : ℝ := (3 * ε / 8) ^ 2 / (F₀.card + 1) with hη
  have hη0 : 0 < η := by positivity
  have hsq (P : Measure 𝓧) (hP' : P ∈ Pcal) :
      η ≤ ∑ z ∈ F₀, (P.real {z} - Q.real {z}) ^ 2 := by
    have h1 := hfar P hP'
    have h2 := sq_sum_le_card_mul_sum_sq (s := F₀) (f := fun z ↦ |P.real {z} - Q.real {z}|)
    simp only [sq_abs] at h2
    have h3 : (3 * ε / 8) ^ 2 ≤ (∑ z ∈ F₀, |P.real {z} - Q.real {z}|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1.le 2
    have h4 : 0 ≤ ∑ z ∈ F₀, (P.real {z} - Q.real {z}) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith
  -- rational approximations `a z` of the masses `Q {z}`
  set δ : ℝ := min 1 (η / (8 * (F₀.card + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have ha (z : 𝓧) : ∃ a : ℚ, |Q.real {z} - a| < δ := by
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show Q.real {z} - δ < Q.real {z} + δ by linarith)
    exact ⟨a, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose a ha using ha
  have hqa (z : 𝓧) : (Q.real {z} - a z) ^ 2 ≤ η / (8 * (F₀.card + 1)) := by
    have h1 := ha z
    have h0 := abs_nonneg (Q.real {z} - a z)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have h2 : |Q.real {z} - a z| ^ 2 ≤ δ := by nlinarith
    rw [sq_abs] at h2
    exact h2.trans (min_le_right _ _)
  have hQsum : ∑ z ∈ F₀, (Q.real {z} - a z) ^ 2 < η / 8 := by
    have hlt : (F₀.card : ℝ) / (F₀.card + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc ∑ z ∈ F₀, (Q.real {z} - a z) ^ 2 ≤ ∑ _z ∈ F₀, η / (8 * (F₀.card + 1)) :=
          Finset.sum_le_sum fun z _ ↦ hqa z
      _ = η / 8 * ((F₀.card : ℝ) / (F₀.card + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ < η / 8 := mul_lt_of_lt_one_right (by positivity) hlt
  have hPsum (P : Measure 𝓧) (hP' : P ∈ Pcal) :
      3 * η / 8 ≤ ∑ z ∈ F₀, (P.real {z} - a z) ^ 2 := by
    have h1 := hsq P hP'
    have h2 : ∑ z ∈ F₀, ((P.real {z} - Q.real {z}) ^ 2 / 2 - (Q.real {z} - a z) ^ 2) ≤
        ∑ z ∈ F₀, (P.real {z} - a z) ^ 2 :=
      Finset.sum_le_sum fun z _ ↦ by
        nlinarith [sq_nonneg (P.real {z} - a z + (Q.real {z} - a z))]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h2
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show η / 8 < 3 * η / 8 by linarith)
  have hinj : Set.InjOn (fun z ↦ (z, a z)) (F₀ : Set 𝓧) :=
    fun z _ z' _ h ↦ congrArg Prod.fst h
  refine ⟨F₀.image fun z ↦ (z, a z), c, fun P hP' ↦ ?_, ?_⟩
  · rw [Finset.sum_image hinj]
    exact hc2.le.trans (hPsum P hP')
  · rw [Finset.sum_image hinj]
    exact hQsum.trans hc1

/-- **Complete characterization on countable discrete sample spaces** [Ram26, Proposition 3.17]:
on a countable space with the discrete σ-algebra, finite-block certificates exist exactly when
every `Q ∈ 𝒬` is at positive `ℓ¹` distance `∑_x |P {x} - Q {x}|` from the null; and then countably
many bounded symmetric scores of two observations witness [Ram26, Theorem 3.1 (vi)]. -/
theorem proposition_3_17 [Countable 𝓧] [DiscreteMeasurableSpace 𝓧] {Pcal Qcal : Set
    (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal,
        IsProbabilityMeasure Q) :
    (HasFiniteBlockCertificates Pcal Qcal ↔
      ∀ Q ∈ Qcal, ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ Pcal, ε ≤ ∑' x, |(P {x}).toReal - (Q {x}).toReal|) ∧
    (HasFiniteBlockCertificates Pcal Qcal →
      ∃ h : ℕ → 𝓧 → 𝓧 → ℝ, (∀ m, Measurable (Function.uncurry (h m))) ∧
        (∀ m, ∃ C, ∀ x y, |h m x y| ≤ C) ∧ (∀ m x y, h m x y = h m y x) ∧
        (∀ m, ∀ P ∈ Pcal, ∫ p, h m p.1 p.2 ∂(P.prod P) ≤ 0) ∧
        ∀ Q ∈ Qcal, ∃ m, 0 < ∫ p, h m p.1 p.2 ∂(Q.prod Q)) := by
  classical
  -- the `ℓ¹` distance is the total-variation distance
  have hl1 (P Q : Measure 𝓧) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
      ∑' x, |(P {x}).toReal - (Q {x}).toReal| = tvDist P Q :=
    tvDist_eq_tsum_abs_singleton.symm
  -- certificates force a positive distance
  have hA : HasFiniteBlockCertificates Pcal Qcal → ∀ Q ∈ Qcal, ∃ ε : ℝ, 0 < ε ∧
      ∀ P ∈ Pcal, ε ≤ ∑' x, |(P {x}).toReal - (Q {x}).toReal| := by
    intro hcert Q hQ'
    obtain ⟨ε, hε, h⟩ := exists_le_tvDist_of_hasFiniteBlockCertificates hP hQ hcert Q hQ'
    refine ⟨ε, hε, fun P hP' ↦ ?_⟩
    have := hP P hP'
    have := hQ Q hQ'
    rw [hl1]
    exact h P hP'
  -- a positive distance gives countably many symmetric scores of two observations
  have hB : (∀ Q ∈ Qcal, ∃ ε : ℝ, 0 < ε ∧
      ∀ P ∈ Pcal, ε ≤ ∑' x, |(P {x}).toReal - (Q {x}).toReal|) →
      ∃ h : ℕ → 𝓧 → 𝓧 → ℝ, (∀ m, Measurable (Function.uncurry (h m))) ∧
        (∀ m, ∃ C, ∀ x y, |h m x y| ≤ C) ∧ (∀ m x y, h m x y = h m y x) ∧
        (∀ m, ∀ P ∈ Pcal, ∫ p, h m p.1 p.2 ∂(P.prod P) ≤ 0) ∧
        ∀ Q ∈ Qcal, ∃ m, 0 < ∫ p, h m p.1 p.2 ∂(Q.prod Q) := by
    intro hsep
    let ι := {p : Finset (𝓧 × ℚ) × ℚ //
      ∀ P ∈ Pcal, (p.2 : ℝ) ≤ ∑ w ∈ p.1, (P.real {w.1} - w.2) ^ 2}
    have : Nonempty ι := ⟨⟨(∅, 0), fun P _ ↦ by simp⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let score : ι → 𝓧 → 𝓧 → ℝ := fun p x y ↦ (p.val.2 : ℝ) - ∑ w ∈ p.val.1,
      (({w.1} : Set 𝓧).indicator 1 x - (w.2 : ℝ)) * (({w.1} : Set 𝓧).indicator 1 y - (w.2 : ℝ))
    refine ⟨fun m ↦ score (e m), fun m ↦ measurable_of_countable _, fun m ↦ ?_,
      fun m x y ↦ ?_, fun m P hP' ↦ ?_, fun Q hQ' ↦ ?_⟩
    · -- each factor is bounded by `1 + |a|`
      have hb (w : 𝓧 × ℚ) (x : 𝓧) :
          |({w.1} : Set 𝓧).indicator (1 : 𝓧 → ℝ) x - w.2| ≤ 1 + |(w.2 : ℝ)| := by
        refine (abs_sub _ _).trans (add_le_add_left ?_ _)
        by_cases hx : x ∈ ({w.1} : Set 𝓧) <;> simp [hx]
      refine ⟨|((e m).val.2 : ℝ)| + ∑ w ∈ (e m).val.1, (1 + |(w.2 : ℝ)|) ^ 2, fun x y ↦ ?_⟩
      calc |score (e m) x y| ≤ |((e m).val.2 : ℝ)| + |∑ w ∈ (e m).val.1,
            (({w.1} : Set 𝓧).indicator 1 x - (w.2 : ℝ)) *
              (({w.1} : Set 𝓧).indicator 1 y - (w.2 : ℝ))| := abs_sub _ _
        _ ≤ |((e m).val.2 : ℝ)| + ∑ w ∈ (e m).val.1,
            |(({w.1} : Set 𝓧).indicator 1 x - (w.2 : ℝ)) *
              (({w.1} : Set 𝓧).indicator 1 y - (w.2 : ℝ))| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |((e m).val.2 : ℝ)| + ∑ w ∈ (e m).val.1, (1 + |(w.2 : ℝ)|) ^ 2 := by
          gcongr with w hw
          rw [abs_mul, sq]
          exact mul_le_mul (hb w x) (hb w y) (abs_nonneg _) (by positivity)
    · exact congrArg (_ - ·) (Finset.sum_congr rfl fun w _ ↦ mul_comm _ _)
    · have := hP P hP'
      rw [integral_prod_sub_sum_indicator]
      exact sub_nonpos.2 ((e m).prop P hP')
    · have := hQ Q hQ'
      obtain ⟨ε, hε, hεP⟩ := hsep Q hQ'
      obtain ⟨F, c, hFP, hFQ⟩ := exists_finset_rat_of_le_tvDist hP Q hε fun P hP' ↦ by
        have := hP P hP'
        rw [← hl1]
        exact hεP P hP'
      obtain ⟨m, hm⟩ := he ⟨(F, c), hFP⟩
      refine ⟨m, ?_⟩
      change 0 < ∫ p, score (e m) p.1 p.2 ∂(Q.prod Q)
      rw [hm, integral_prod_sub_sum_indicator]
      exact sub_pos.2 hFQ
  -- countably many scores of two observations give certificates
  have hC : (∃ h : ℕ → 𝓧 → 𝓧 → ℝ, (∀ m, Measurable (Function.uncurry (h m))) ∧
        (∀ m, ∃ C, ∀ x y, |h m x y| ≤ C) ∧ (∀ m x y, h m x y = h m y x) ∧
        (∀ m, ∀ P ∈ Pcal, ∫ p, h m p.1 p.2 ∂(P.prod P) ≤ 0) ∧
        ∀ Q ∈ Qcal, ∃ m, 0 < ∫ p, h m p.1 p.2 ∂(Q.prod Q)) →
      HasFiniteBlockCertificates Pcal Qcal := by
    rintro ⟨h, hm, hb, -, hnull, hpos⟩
    have hfin (R : Measure 𝓧) [IsProbabilityMeasure R] (m : ℕ) :
        ∫ x, h m (x 0) (x 1) ∂Measure.pi (fun _ : Fin 2 ↦ R) = ∫ p, h m p.1 p.2 ∂(R.prod R) :=
      (measurePreserving_finTwoArrow R).integral_comp' (fun p ↦ h m p.1 p.2)
    refine hasFiniteBlockCertificates_of_scores (ι := ℕ) (n := fun _ ↦ 2)
      (h := fun m x ↦ h m (x 0) (x 1)) hP hQ
      (fun m ↦ (hm m).comp ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply 1) :
        Measurable fun x : Fin 2 → 𝓧 ↦ (x 0, x 1)))
      (fun m ↦ ?_) (fun m P hP' ↦ ?_) (fun Q hQ' ↦ ?_)
    · obtain ⟨C, hC⟩ := hb m
      exact ⟨C, fun x ↦ hC _ _⟩
    · have := hP P hP'
      rw [hfin]
      exact hnull m P hP'
    · have := hQ Q hQ'
      obtain ⟨m, hm'⟩ := hpos Q hQ'
      exact ⟨m, by rw [hfin]; exact hm'⟩
  exact ⟨⟨hA, fun h ↦ hC (hB h)⟩, fun h ↦ hB (hA h)⟩

end Ramdas2026Complete
