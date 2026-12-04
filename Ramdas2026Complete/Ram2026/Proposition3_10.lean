/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.ForLMLExplore.EValues.BlockTest
public import Ramdas2026Complete.Ram2026.Proposition3_8

/-!
# Uniform sequential testability

[Ram26, Proposition 3.10]: one randomized test of `n` observations with a uniform power-size gap,
a positive distance between the block hulls, power-one tests with a uniform logarithmic bound on
the expected sample size, and a level-`α` test that stops uniformly fast under the alternatives,
are equivalent. The closing remark on exponential tails is not formalized.

## Main statements

* `Ramdas2026Complete.exists_testSize_lt_iff_hullTVDist_pos`: (i) ⇔ (ii), from Proposition 3.8
  of [Ram26].
* `Ramdas2026Complete.exists_isLevelStoppingTime_lintegral_le_of_testSize_lt`: (i) ⇒ (iii), by
  betting `1 + λ (φ - size)` on independent blocks.
* `Ramdas2026Complete.tendsto_iSup_measure_lt_of_lintegral_le`: (iii) ⇒ (iv), by Markov's
  inequality.
* `Ramdas2026Complete.exists_testSize_lt_of_tendsto_iSup_measure_lt`: (iv) ⇒ (i), through the
  rejection events `{τ ≤ k}`.
* `Ramdas2026Complete.proposition_3_10`: [Ram26, Proposition 3.10].

## Implementation notes

The paper bounds the expected sample size in (i) ⇒ (iii) with Hoeffding's inequality and a tail
sum. This file uses Wald's argument instead
(`ProbabilityTheory.lintegral_hittingAfter_seqBlockProd_le`), which bounds the expected number of
blocks by `(log (1/α) + C) / g₀`, where `C = 1` bounds the logarithm of the bet and `g₀ = δ² / 8`
is a lower bound on its mean under every alternative.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### (i) ⇔ (ii) -/

/-- (i) ⇔ (ii) of [Ram26, Proposition 3.10]: a randomized test of `n` observations with a uniform
power-size gap exists exactly when the block hulls of the null and of the alternatives are at
positive total-variation distance, by Proposition 3.8 of [Ram26]. -/
lemma exists_testSize_lt_iff_hullTVDist_pos {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) (n : ℕ) :
    (∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) ↔
      0 < hullTVDist (blockHull Pcal n) (blockHull Qcal n) := by
  rw [← (proposition_3_8 hP hQ hPne subset_rfl hQne n).1]
  constructor
  · rintro ⟨φ, hφm, hφ, hlt⟩
    obtain ⟨i, t, hi, ht, hgap, -⟩ := exists_testGap_eq hP hQ hPne hQne hφ
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun φ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) ↦
      (⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
        testSize Pcal n φ) φ ⟨hφm, hφ⟩)
    rw [hi, ht, EReal.coe_lt_coe_iff] at hlt
    rw [hgap, ← EReal.coe_zero, EReal.coe_lt_coe_iff, sub_pos]
    exact hlt
  · intro hpos
    obtain ⟨φ, hφ⟩ := lt_iSup_iff.1 hpos
    obtain ⟨⟨hφm, hφ01⟩, hφpos⟩ := lt_iSup_iff.1 hφ
    obtain ⟨i, t, hi, ht, hgap, -⟩ := exists_testGap_eq hP hQ hPne hQne hφ01
    refine ⟨φ, hφm, hφ01, ?_⟩
    rw [hgap, ← EReal.coe_zero, EReal.coe_lt_coe_iff, sub_pos] at hφpos
    rw [hi, ht, EReal.coe_lt_coe_iff]
    exact hφpos

/-! ### (i) ⇒ (iii) -/

private lemma sub_two_mul_sq_le_log_one_add {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have hu' := abs_le.1 hu
  have h1 : 0 < 1 + u := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
  have : (1 + u)⁻¹ ≤ 1 - u + 2 * u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' h1]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 1 + 2 * u)]
  linarith

private lemma integrable_add_mul_sub {R : Measure 𝓧} {n : ℕ} [IsFiniteMeasure R]
    {φ : (Fin n → 𝓧) → ℝ} (hφ : Integrable φ (Measure.pi fun _ : Fin n ↦ R)) (a b t : ℝ) :
    Integrable (fun x ↦ a + b * (φ x - t)) (Measure.pi fun _ : Fin n ↦ R) := by
  have h1 : Integrable (fun x ↦ φ x - t) (Measure.pi fun _ : Fin n ↦ R) :=
    hφ.sub (integrable_const t)
  have h2 : Integrable (fun x ↦ b * (φ x - t)) (Measure.pi fun _ : Fin n ↦ R) := h1.const_mul b
  exact (integrable_const a).add h2

private lemma integral_add_mul_sub {R : Measure 𝓧} [IsProbabilityMeasure R] {n : ℕ}
    {φ : (Fin n → 𝓧) → ℝ} (hφ : Integrable φ (Measure.pi fun _ : Fin n ↦ R)) (a b t : ℝ) :
    ∫ x, (a + b * (φ x - t)) ∂Measure.pi (fun _ : Fin n ↦ R) =
      a + b * (∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) - t) := by
  have h1 : Integrable (fun x ↦ φ x - t) (Measure.pi fun _ : Fin n ↦ R) :=
    hφ.sub (integrable_const t)
  have h2 : Integrable (fun x ↦ b * (φ x - t)) (Measure.pi fun _ : Fin n ↦ R) := h1.const_mul b
  rw [integral_add (integrable_const a) h2, integral_const_mul,
    integral_sub hφ (integrable_const t)]
  simp

/-- **The bet of a uniformly separating test** [Ram26, proof of Proposition 3.10, (i) ⇒ (iii)]: a
randomized test `φ` of `n` observations whose power under every alternative exceeds its size `c` by
at least `δ > 0` gives the bet `1 + λ (φ - c)`, `λ = δ / 4`: its logarithm `v` is measurable, at
most `1`, `exp v` has expectation at most `1` under every `P^n`, `P ∈ 𝒫`, and `v` has mean at least
`g = δ² / 8 > 0` under every `Q^n`, `Q ∈ 𝒬`. -/
lemma exists_bet_of_testSize_lt {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) {n : ℕ}
    {φ : (Fin n → 𝓧) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hlt : testSize Pcal n φ <
      ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) :
    ∃ (v : (Fin n → 𝓧) → ℝ) (g : ℝ), Measurable v ∧ (∀ x, v x ≤ 1) ∧
      (∀ P ∈ Pcal, ∫⁻ x, ENNReal.ofReal (Real.exp (v x)) ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 1) ∧
      0 < g ∧ ∀ Q ∈ Qcal, g ≤ ∫ x, v x ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  obtain ⟨i, t, hi, ht, -, hi_le, -, ht_le, ht_ge⟩ := exists_testGap_eq hP hQ hPne hQne hφ
  rw [hi, ht, EReal.coe_lt_coe_iff] at hlt
  have hint : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      Integrable φ (Measure.pi fun _ : Fin n ↦ R) := fun R _ ↦
    Integrable.of_mem_Icc 0 1 hφm.aemeasurable (Eventually.of_forall hφ)
  obtain ⟨P₀, hP₀⟩ := hPne
  have ht0 : 0 ≤ t := by
    have := hP P₀ hP₀
    exact (integral_nonneg fun x ↦ (hφ x).1).trans (ht_le P₀ hP₀)
  have ht1 : t ≤ 1 := ht_ge 1 fun P hP' ↦ by
    have := hP P hP'
    refine (integral_mono (hint P this) (integrable_const 1) fun x ↦ (hφ x).2).trans ?_
    simp
  -- the margin `δ` and the bet `1 + l (φ - t)`, `l = δ / 4`
  set δ := i - t with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt
  have hi1 : i ≤ 1 := by
    obtain ⟨Q₀, hQ₀⟩ := hQne
    have := hQ Q₀ hQ₀
    refine (hi_le Q₀ hQ₀).trans ?_
    refine (integral_mono (hint Q₀ this) (integrable_const 1) fun x ↦ (hφ x).2).trans ?_
    simp
  set l := δ / 4 with hl
  have hl0 : 0 < l := by positivity
  have hl4 : l ≤ 1 / 4 := by rw [hl]; linarith
  have hu : ∀ x, |l * (φ x - t)| ≤ l := fun x ↦ by
    rw [abs_mul, abs_of_pos hl0]
    exact mul_le_of_le_one_right hl0.le (abs_le.2 ⟨by linarith [(hφ x).1], by linarith [(hφ x).2]⟩)
  have hpos : ∀ x, 0 < 1 + l * (φ x - t) := fun x ↦ by linarith [(abs_le.1 (hu x)).1]
  set v : (Fin n → 𝓧) → ℝ := fun x ↦ Real.log (1 + l * (φ x - t)) with hv
  have hvm : Measurable v :=
    Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul (hφm.sub measurable_const)))
  have hvC : ∀ x, v x ≤ 1 := fun x ↦
    (Real.log_le_sub_one_of_pos (hpos x)).trans (by linarith [(abs_le.1 (hu x)).2])
  have hvlow : ∀ x, -2 * l ^ 2 + l * (φ x - t) ≤ v x := fun x ↦ by
    have h := sub_two_mul_sq_le_log_one_add ((hu x).trans (by linarith))
    have hsq : (l * (φ x - t)) ^ 2 ≤ l ^ 2 := sq_le_sq' (abs_le.1 (hu x)).1 (abs_le.1 (hu x)).2
    linarith
  -- the bet has expectation at most `1` under the null
  have hvP : ∀ P ∈ Pcal,
      ∫⁻ x, ENNReal.ofReal (Real.exp (v x)) ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 1 := by
    intro P hP'
    have := hP P hP'
    simp_rw [hv, Real.exp_log (hpos _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_add_mul_sub (hint P this) 1 l t)
      (Eventually.of_forall fun x ↦ (hpos x).le), ENNReal.ofReal_le_one,
      integral_add_mul_sub (hint P this)]
    nlinarith [ht_le P hP']
  -- the logarithm of the bet has mean at least `g = δ² / 8` under every alternative
  set g := δ ^ 2 / 8 with hg
  have hg0 : 0 < g := by positivity
  have hmean : ∀ Q ∈ Qcal, g ≤ ∫ x, v x ∂Measure.pi (fun _ : Fin n ↦ Q) := by
    intro Q hQ'
    have := hQ Q hQ'
    have hvi : Integrable v (Measure.pi fun _ : Fin n ↦ Q) :=
      Integrable.of_mem_Icc (Real.log (3 / 4)) 1 hvm.aemeasurable (Eventually.of_forall fun x ↦
        ⟨Real.log_le_log (by norm_num) (by linarith [(abs_le.1 (hu x)).1]), hvC x⟩)
    refine le_trans ?_ (integral_mono (integrable_add_mul_sub (hint Q this) _ l t) hvi hvlow)
    rw [integral_add_mul_sub (hint Q this)]
    have hQi := hi_le Q hQ'
    have : l * δ ≤ l * (∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) - t) :=
      mul_le_mul_of_nonneg_left (by linarith) hl0.le
    rw [hg, hl] at *
    nlinarith
  exact ⟨v, g, hvm, hvC, hvP, hg0, hmean⟩

/-- (i) ⇒ (iii) of [Ram26, Proposition 3.10]: a randomized test `φ` of `n ≥ 1` observations whose
power under every alternative exceeds its size `c` by at least `δ > 0` gives, for every level
`α ∈ (0, 1)`, a level-`α` power-one test with `sup_{Q ∈ 𝒬} 𝔼_{Q^∞} τ_α ≤ A + B log (1/α)`. The
test bets `1 + λ (φ - c)`, with `λ = δ / 4`, on consecutive blocks of `n` observations; the
logarithm of the bet is at most `1` and has mean at least `δ² / 8` under every alternative, and
Wald's argument bounds the expected number of blocks. -/
lemma exists_isLevelStoppingTime_lintegral_le_of_testSize_lt {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) {n : ℕ} (hn : 1 ≤ n)
    {φ : (Fin n → 𝓧) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hlt : testSize Pcal n φ <
      ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) :
    ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α < 1 → ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
          (ENNReal.ofReal α) ∧ (∀ ω, 1 ≤ τ ω) ∧
      ∀ Q ∈ Qcal, ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        ENNReal.ofReal (A + B * Real.log (1 / α)) := by
  obtain ⟨v, g, hvm, hvC, hvP, hg0, hmean⟩ := exists_bet_of_testSize_lt hP hQ hPne hQne hφm hφ hlt
  refine ⟨n / g, n / g, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨τ, hτ, hτ1, hτQ⟩ := exists_isLevelStoppingTime_forall_lintegral_le hP
    (by omega : n ≠ 0) hvm hvC hvP (ENNReal.ofReal_pos.2 hα0) (ENNReal.ofReal_lt_one.2 hα1)
  refine ⟨τ, hτ, hτ1, fun Q hQ' ↦ ?_⟩
  have hQp := hQ Q hQ'
  have ha := hmean Q hQ'
  refine (hτQ Q hQp (hg0.trans_le ha)).trans ?_
  have hlog : (ENNReal.log (ENNReal.ofReal α)⁻¹).toReal = Real.log (1 / α) := by
    rw [← ENNReal.ofReal_inv_of_pos hα0, ENNReal.log_ofReal_of_pos (inv_pos.2 hα0),
      EReal.toReal_coe, one_div]
  have hb : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  rw [hlog, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (n : ℝ) * ((Real.log (1 / α) + 1) / ∫ x, v x ∂Measure.pi (fun _ : Fin n ↦ Q))
  _ ≤ n * ((Real.log (1 / α) + 1) / g) := by gcongr
  _ = n / g + n / g * Real.log (1 / α) := by ring

/-! ### (iii) ⇒ (iv) -/

omit [MeasurableSpace 𝓧] in
private lemma setOf_lt_eq_compl (τ : (ℕ → 𝓧) → WithTop ℕ) (k : ℕ) :
    {ω | (k : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (k : WithTop ℕ)}ᶜ := by
  ext
  simp

private lemma measurableSet_le_of_isStoppingTime {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ) (k : ℕ) :
    MeasurableSet {ω | τ ω ≤ (k : WithTop ℕ)} :=
  (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).le k _ (hτ k)

/-- (iii) ⇒ (iv) of [Ram26, Proposition 3.10]: the test of level `1/2` of (iii) has expected
sample size at most a constant `K` under every alternative, so `Q^∞(τ > k) ≤ K / (k + 1)` by
Markov's inequality, uniformly in `Q`. -/
lemma tendsto_iSup_measure_lt_of_lintegral_le {Pcal Qcal : Set (Measure 𝓧)}
    (h : ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α < 1 → ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
          (ENNReal.ofReal α) ∧ (∀ ω, 1 ≤ τ ω) ∧
      ∀ Q ∈ Qcal, ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        ENNReal.ofReal (A + B * Real.log (1 / α))) :
    ∃ α : ℝ≥0∞, 0 < α ∧ α < 1 ∧ ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) α ∧
        (∀ ω, 1 ≤ τ ω) ∧
        Tendsto (fun k : ℕ ↦ ⨆ Q ∈ Qcal, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω |
            (k : WithTop ℕ) < τ ω})
          atTop (nhds 0) := by
  obtain ⟨A, B, h⟩ := h
  obtain ⟨τ, hτ, hτ1, hτQ⟩ := h (1 / 2) (by norm_num) (by norm_num)
  refine ⟨ENNReal.ofReal (1 / 2), ENNReal.ofReal_pos.2 (by norm_num),
    ENNReal.ofReal_lt_one.2 (by norm_num), τ, hτ, hτ1, ?_⟩
  set K := ENNReal.ofReal (A + B * Real.log (1 / (1 / 2)))
  have hmeas : ∀ k : ℕ, MeasurableSet {ω : ℕ → 𝓧 | (k : WithTop ℕ) < τ ω} := fun k ↦ by
    rw [setOf_lt_eq_compl]
    exact (measurableSet_le_of_isStoppingTime hτ.isStoppingTime k).compl
  have hbound : ∀ k : ℕ, ∀ Q ∈ Qcal,
      Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω} ≤
        K * ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k Q hQ'
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl (by simp)), mul_comm]
    refine le_trans ?_ (hτQ Q hQ')
    rw [← lintegral_indicator_const (hmeas k)]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : (k : WithTop ℕ) < τ ω
    · rw [indicator_of_mem hω]
      have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ τ ω := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt hω
      calc (k : ℝ≥0∞) + 1 = ENat.toENNReal ((k + 1 : ℕ) : ℕ∞) := by simp
      _ ≤ ENat.toENNReal (τ ω) := ENat.toENNReal_le.2 hk1
    · rw [indicator_of_notMem hω]
      exact zero_le
  have hlim : Tendsto (fun k : ℕ ↦ K * ((k : ℝ≥0∞) + 1)⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (nhds 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add] using this
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun k ↦ iSup₂_le (hbound k)

/-! ### (iv) ⇒ (i) -/

/-- (iv) ⇒ (i) of [Ram26, Proposition 3.10]: if a level-`α` test `τ ≥ 1` has
`sup_{Q ∈ 𝒬} Q^∞(τ > k) → 0`, then for some `k ≥ 1` the rejection event `{τ ≤ k}`, an event of
the first `k` observations, has worst-case null probability at most `α` and probability above
`α` under every alternative. -/
lemma exists_testSize_lt_of_tendsto_iSup_measure_lt {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (h : ∃ α : ℝ≥0∞, 0 < α ∧ α < 1 ∧ ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
      IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) α ∧
        (∀ ω, 1 ≤ τ ω) ∧
        Tendsto (fun k : ℕ ↦ ⨆ Q ∈ Qcal, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω |
            (k : WithTop ℕ) < τ ω})
          atTop (nhds 0)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal) := by
  obtain ⟨α, -, hα1, τ, hτ, -, hlim⟩ := h
  have hα' : 0 < 1 - α := tsub_pos_of_lt hα1
  obtain ⟨k, hk, hk1⟩ := ((hlim.eventually (gt_mem_nhds hα')).and (eventually_ge_atTop 1)).exists
  set s := ⨆ Q ∈ Qcal, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω} with hs
  -- the rejection event `{τ ≤ k}` is an event `B` of the first `k` observations
  have hmk := hτ.isStoppingTime k
  have hmk' := measurableSet_le_of_isStoppingTime hτ.isStoppingTime k
  rw [Filtration.piLT_eq_comap_initSeg, MeasurableSpace.measurableSet_comap] at hmk
  obtain ⟨B, hB, hBeq⟩ := hmk
  have hBeq' : initSeg k ⁻¹' B = {ω | τ ω ≤ (k : WithTop ℕ)} := hBeq
  have hint : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      ∫ x, B.indicator 1 x ∂Measure.pi (fun _ : Fin k ↦ R) =
        (Measure.infinitePi (fun _ : ℕ ↦ R) {ω | τ ω ≤ (k : WithTop ℕ)}).toReal := by
    intro R _
    rw [integral_indicator_one hB, measureReal_def, ← hBeq',
      (measurePreserving_initSeg R k).measure_preimage hB.nullMeasurableSet]
  refine ⟨k, hk1, B.indicator 1, measurable_one.indicator hB, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ B <;> simp [hx]
  -- its size is at most `α`
  have hsize : testSize Pcal k (B.indicator 1) ≤ (α.toReal : EReal) := by
    refine iSup₂_le fun P hP' ↦ ?_
    have := hP P hP'
    rw [hint P this, EReal.coe_le_coe_iff]
    refine ENNReal.toReal_mono hα1.ne_top ((measure_mono fun ω hω ↦ ?_).trans
      (hτ.measure_lt_top_le _ (infinitePi_mem_iidNull hP')))
    exact lt_of_le_of_lt hω (ENat.natCast_lt_top k)
  -- its power is at least `1 - s`
  have hs1 : s ≤ 1 := iSup₂_le fun Q hQ' ↦ have := hQ Q hQ'; prob_le_one
  have hpow : ((1 - s.toReal : ℝ) : EReal) ≤
      ⨅ Q ∈ Qcal, ((∫ x, B.indicator 1 x ∂Measure.pi (fun _ : Fin k ↦ Q) : ℝ) : EReal) := by
    refine le_iInf₂ fun Q hQ' ↦ ?_
    have := hQ Q hQ'
    rw [hint Q this, EReal.coe_le_coe_iff]
    have hc : Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | τ ω ≤ (k : WithTop ℕ)} =
        1 - Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω} := by
      rw [setOf_lt_eq_compl, prob_compl_eq_one_sub hmk',
        ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    have hle : Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω} ≤ s :=
      le_iSup₂ (f := fun Q (_ : Q ∈ Qcal) ↦
        Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | (k : WithTop ℕ) < τ ω}) Q hQ'
    rw [hc, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith [ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hs1) hle]
  -- and `α < 1 - s`
  have hlt : α.toReal < 1 - s.toReal := by
    have hsα : s + α < 1 := by
      have := ENNReal.add_lt_add_right hα1.ne_top hk
      rwa [tsub_add_cancel_of_le hα1.le] at this
    have h1 := ENNReal.toReal_strict_mono ENNReal.one_ne_top hsα
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hs1) hα1.ne_top,
      ENNReal.toReal_one] at h1
    linarith
  exact hsize.trans_lt ((EReal.coe_lt_coe_iff.2 hlt).trans_le hpow)

/-! ### The equivalence -/

/-- **Uniform sequential testability** [Ram26, Proposition 3.10]: for a nonempty null and nonempty
alternatives, the following are equivalent:
* (i) for some `n ≥ 1`, a randomized test `φ` has `inf_{Q ∈ 𝒬} 𝔼_{Q^n} φ > sup_{P ∈ 𝒫} 𝔼_{P^n} φ`;
* (ii) for some `n ≥ 1`, `d_TV(𝒞_n, 𝒟_n(𝒬)) > 0`;
* (iii) finite `A, B` and level-`α` power-one tests `τ_α` with
  `sup_{Q ∈ 𝒬} 𝔼_{Q^∞} τ_α ≤ A + B log (1/α)` for every `α ∈ (0, 1)`;
* (iv) for some `α ∈ (0, 1)`, a level-`α` test with `sup_{Q ∈ 𝒬} Q^∞(τ > k) → 0`. -/
theorem proposition_3_10 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) :
    List.TFAE [
      ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal),
      ∃ n : ℕ, 1 ≤ n ∧ 0 < hullTVDist (blockHull Pcal n) (blockHull Qcal n),
      ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α < 1 → ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
        IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
            (ENNReal.ofReal α) ∧ (∀ ω, 1 ≤ τ ω) ∧
        ∀ Q ∈ Qcal, ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (A + B * Real.log (1 / α)),
      ∃ α : ℝ≥0∞, 0 < α ∧ α < 1 ∧ ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
        IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) α ∧ (∀ ω,
            1 ≤ τ ω) ∧
        Tendsto (fun k : ℕ ↦ ⨆ Q ∈ Qcal, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω |
            (k : WithTop ℕ) < τ ω})
          atTop (nhds 0)] := by
  tfae_have 1 ↔ 2 := exists_congr fun n ↦ and_congr_right fun _ ↦
    exists_testSize_lt_iff_hullTVDist_pos hP hQ hPne hQne n
  tfae_have 1 → 3 := fun ⟨_, hn, _, hφm, hφ, hlt⟩ ↦
    exists_isLevelStoppingTime_lintegral_le_of_testSize_lt hP hQ hPne hQne hn hφm hφ hlt
  tfae_have 3 → 4 := tendsto_iSup_measure_lt_of_lintegral_le
  tfae_have 4 → 1 := exists_testSize_lt_of_tendsto_iSup_measure_lt hP hQ
  tfae_finish

end Ramdas2026Complete
