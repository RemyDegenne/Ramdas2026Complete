/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.BipolarRate.SequentialTest
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.ENat.Basic
import LMLExplore.EValues.TestSupermartingale.IID
import LMLExplore.Probability.Process.Filtration
import LMLExplore.Probability.Process.HittingTime

/-!
# Block tests with an expected number of observations bounded under every alternative

Let `S₁` be a set of probability measures on `𝓧` (the null). The observations are the coordinates
of `ℕ → 𝓧`, with the i.i.d. laws `Measure.infinitePi fun _ ↦ P` and the filtration
`Filtration.piLT`. Let `v` be a measurable function on blocks of `m ≠ 0` observations, bounded
above by `C`, such that the bet `exp v` has expectation at most `1` under the `m`-fold product of
every member of the null.

For every level `α ∈ (0, 1)`, the test that stops at the end of the first complete block where the
product of the bets over the blocks reaches `α⁻¹` is a level-`α` sequential test for the i.i.d.
null, by Ville's inequality, and it makes at most `m (log (1/α) + C) / a` observations in
expectation under the i.i.d. law of every `Q₁` under which `v` has mean `a > 0`, by Wald's
argument. The test does not depend on `Q₁`: a lower bound on the mean of `v` over a set of
alternatives gives a bound on the expected number of observations uniform over that set, as in the
uniform sequential tests of Proposition 3.10 of [Ram26].

## Main statements

* `ProbabilityTheory.exists_isLevelStoppingTime_forall_lintegral_le`: the block test, of level
  `α`, with `τ ≥ 1` and `𝔼_{Q₁^ℕ} τ ≤ m (log (1/α) + C) / 𝔼_{Q₁^m} v` for every `Q₁` with
  `𝔼_{Q₁^m} v > 0`.

## Implementation notes

The construction and the two auxiliary lemmas are those of LMLExplore's
`EValues/BipolarRate/SequentialTest.lean` (`exists_isLevelStoppingTime_limsup_lintegral_div_log_le`
and its private lemmas), stated for a given bet rather than for a bet chosen for one alternative.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- The test that stops when the product of the bets over the complete blocks reaches `c > 1`
makes at most `m` times as many observations as the number of blocks over which the product of the
bets first reaches `c`. -/
lemma toENNReal_hittingAfter_seqBlockProd_div_add_one_le {m : ℕ} (hm : m ≠ 0)
    (V : (Fin m → 𝓧) → ℝ≥0∞) {c : ℝ≥0∞} (hc : 1 < c) (ω : ℕ → 𝓧) :
    ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω) (Set.Ici c) 0 ω) +
        1 ≤ m * ENat.toENNReal (hittingAfter (seqBlockProd m V) (Set.Ici c) 0 ω) := by
  set N : ℕ∞ := hittingAfter (seqBlockProd m V) (Set.Ici c) 0 ω with hN
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENat.toENNReal_top, ENNReal.mul_top (by exact_mod_cast hm)]
    exact le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hNtop
  have hck : c ≤ seqBlockProd m V k ω := by
    have h := hittingAfter_mem_set_of_ne_top (u := seqBlockProd m V) (s := Set.Ici c) (n := 0)
      (ω := ω) hNtop
    rwa [← hN, ← hk] at h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (hck.trans_eq (seqBlockProd_zero m V ω)).not_gt hc
  have hmk : 1 ≤ m * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm hk0)
  -- at the time `m k - 1`, the product over the complete blocks is the product over `k` blocks
  have hτ : hittingAfter (fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω) (Set.Ici c) 0 ω ≤
      WithTop.some (m * k - 1) := by
    refine hittingAfter_le_of_mem (Nat.zero_le _) ?_
    rw [Set.mem_Ici, Nat.sub_add_cancel hmk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)]
    exact hck
  rw [← hk, ENat.toENNReal_coe]
  calc ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω) (Set.Ici c) 0 ω)
      + 1
  _ ≤ ((m * k - 1 : ℕ) : ℝ≥0∞) + 1 := by
    gcongr
    rw [← ENat.toENNReal_coe]
    exact ENat.toENNReal_le.2 hτ
  _ = ((m * k - 1 + 1 : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, Nat.cast_one]
  _ = m * k := by rw [Nat.sub_add_cancel hmk, Nat.cast_mul]

/-- **Expected number of observations of a block test.** Let `v` be a measurable function on `m`
observations, bounded above by `C`, of mean `a > 0` under `Q₁ ^ m`. Under the i.i.d. law of
`Q₁`, the test that stops when the product of the bets `exp v` over the complete blocks reaches
`c = exp b > 1` makes at most `m (b + C) / a` observations in expectation. -/
lemma lintegral_hittingAfter_seqBlockProd_div_add_one_le (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v)
    {C : ℝ} (hvC : ∀ x, v x ≤ C) (ha : 0 < ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁)
    {c : ℝ≥0∞} (hc : 1 < c) {b : ℝ} (hcb : ENNReal.log c = b) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m
        (fun x ↦ ENNReal.ofReal (Real.exp (v x))) ((n + 1) / m) ω) (Set.Ici c) 0 ω) + 1
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≤
      m * ENNReal.ofReal ((b + C) / ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) := by
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ seqBlockProd m
        (fun x ↦ ENNReal.ofReal (Real.exp (v x))) ((n + 1) / m) ω) (Set.Ici c) 0 ω) + 1
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  _ ≤ ∫⁻ ω, m * ENat.toENNReal (hittingAfter (seqBlockProd m
        fun x ↦ ENNReal.ofReal (Real.exp (v x))) (Set.Ici c) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) :=
    lintegral_mono fun ω ↦ toENNReal_hittingAfter_seqBlockProd_div_add_one_le hm _ hc ω
  _ = m * ∫⁻ ω, ENat.toENNReal (hittingAfter (seqBlockProd m
        fun x ↦ ENNReal.ofReal (Real.exp (v x))) (Set.Ici c) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) :=
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)
  _ ≤ m * ENNReal.ofReal ((b + C) / ∫ x, v x ∂Measure.pi fun _ : Fin m ↦ Q₁) := by
    gcongr
    exact lintegral_hittingAfter_seqBlockProd_le Q₁ hv hvC ha hcb

/-- **Block tests with an expected number of observations bounded under every alternative.**
Let `v` be a measurable function on blocks of `m ≠ 0` observations, bounded above by `C`, such that
the bet `exp v` has expectation at most `1` under `P ^ m` for every member `P` of the null. For
every level `α ∈ (0, 1)` there is a level-`α` sequential test `τ ≥ 1` for the i.i.d. null, which
makes at most `m (log (1/α) + C) / a` observations in expectation under the i.i.d. law of every
`Q₁` under which `v` has mean `a > 0`. The test stops at the end of the first complete block where
the product of the bets over the blocks reaches `α⁻¹`; it does not depend on `Q₁`. -/
lemma exists_isLevelStoppingTime_forall_lintegral_le (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {v : (Fin m → 𝓧) → ℝ} (hv : Measurable v) {C : ℝ} (hvC : ∀ x, v x ≤ C)
    (hvP : ∀ P ∈ S₁,
      ∫⁻ x, ENNReal.ofReal (Real.exp (v x)) ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ τ : (ℕ → 𝓧) → WithTop ℕ, IsLevelStoppingTime τ Filtration.piLT (iidNull S₁) α ∧
      (∀ ω, 1 ≤ τ ω) ∧ ∀ Q₁ : Measure 𝓧, IsProbabilityMeasure Q₁ →
        0 < ∫ x, v x ∂Measure.pi (fun _ : Fin m ↦ Q₁) →
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≤
          m * ENNReal.ofReal (((ENNReal.log α⁻¹).toReal + C) /
            ∫ x, v x ∂Measure.pi (fun _ : Fin m ↦ Q₁)) := by
  set V : (Fin m → 𝓧) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (v x))
  have hVm : Measurable V := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hv)
  -- the product of the bets over the complete blocks among the first `n + 1` observations
  set E : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun n ω ↦ seqBlockProd m V ((n + 1) / m) ω
  have hE : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧)) E := fun n ↦
    Filtration.measurable_piLE_of_dependsOn (measurable_seqBlockProd hVm _)
      ((dependsOn_seqBlockProd V _).mono (Set.Iio_subset_Iio (Nat.div_mul_le_self _ _)))
  -- the level, by Ville's inequality, for `Filtration.piLE`
  have hσ : IsLevelStoppingTime (hittingAfter E (Set.Ici α⁻¹) 0)
      (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) α := by
    refine ⟨hE.isStoppingTime_hittingAfter measurableSet_Ici, forall_mem_iidNull.2 fun P hP ↦ ?_⟩
    have := hS₁ P hP
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((measure_exists_le_seqBlockProd_le P hVm (hvP P hP) α⁻¹).trans_eq (inv_inv α))
    obtain ⟨n, -, hn⟩ := hittingAfter_lt_top_iff.1 hω
    exact ⟨_, hn⟩
  -- shifted by one, a test for `Filtration.piLT`
  refine ⟨fun ω ↦ hittingAfter E (Set.Ici α⁻¹) 0 ω + 1,
    (isLevelStoppingTime_add_one_iff Filtration.piLT_add_one).2 hσ, fun ω ↦ le_add_self,
    fun Q₁ hQ₁ ha ↦ ?_⟩
  have hlog_top : ENNReal.log α⁻¹ ≠ ⊤ := by simpa using hα0.ne'
  have hlog_bot : ENNReal.log α⁻¹ ≠ ⊥ := by simpa using hα1.ne_top
  simp only [ENat.toENNReal_add_one]
  exact lintegral_hittingAfter_seqBlockProd_div_add_one_le Q₁ hm hv hvC ha
    (ENNReal.one_lt_inv.2 hα1) (EReal.coe_toReal hlog_top hlog_bot).symm

end ProbabilityTheory
