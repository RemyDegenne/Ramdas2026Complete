/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Ramdas2026Complete.ForLMLExplore.EValues.PowerOne.FiniteBlock

/-!
# Finite-block characterizations of power-one testing

[Ram26, Theorem 3.1]: for a null `𝒫` and alternatives `𝒬` of i.i.d. observations, the existence of
level-`α` sequential tests with power one against every alternative (for some, or every, `α`), of
an e-process diverging under every alternative, of countably many finite-block events, randomized
tests, bounded scores or bounded estimable functionals separating every alternative from the
null, and of a test supermartingale on a reduced filtration diverging under every alternative, are
equivalent.

The constructions are those of
`Ramdas2026Complete.ForLMLExplore.EValues.PowerOne.FiniteBlock`: one e-process, the time mixture of
the bets `log (1 + h / (2 C (k + 1)))` of the scores, and one test supermartingale on the reduced
clock `⌊√k⌋²`, the product of the same bets on the blocks `[j², (j + 1)²)` of observations.

## Main statements

* `Ramdas2026Complete.theorem_3_1`: [Ram26, Theorem 3.1].
* `Ramdas2026Complete.hasPowerOneTest_of_isEProcess`: [Ram26, proof of Theorem 3.1, (iii′) ⇒ (ii)].
* `Ramdas2026Complete.hasFiniteBlockCertificates_of_hasPowerOneTest`: [Ram26, proof of
  Theorem 3.1, (i) ⇒ (iv)].
* `Ramdas2026Complete.isBoundedEstimable_integral`: [Ram26, proof of Theorem 3.1, (vi) ⇒ (vii)].
* `Ramdas2026Complete.hasPowerOneTest_of_supermartingale`: [Ram26, proof of Theorem 3.1,
  (viii) ⇒ (ii)].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### From e-processes and sequential tests to finite-block events -/

/-- **Thresholding an unbounded e-process** [Ram26, proof of Theorem 3.1, (iii′) ⇒ (ii)]. If an
e-process for the i.i.d. null is unbounded almost surely under the i.i.d. law of every alternative,
then for every `α ≠ 0` the first time `τ ≥ 1` at which it reaches `α⁻¹` is a level-`α` sequential
test with power one. -/
lemma hasPowerOneTest_of_isEProcess {Pcal Qcal : Set (Measure 𝓧)} {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal))
    (hEQ : ∀ Q ∈ Qcal, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ⨆ n, E n ω = ∞)
    {α : ℝ≥0∞} (hα : α ≠ 0) : HasPowerOneTest Pcal Qcal α := by
  obtain ⟨τ, hτ, hτQ⟩ := hE.exists_isLevelStoppingTime_ae_lt_top hα
  refine ⟨fun ω ↦ max (τ ω) ((1 : ℕ) : WithTop ℕ), hτ.max_natCast 1,
    fun ω ↦ le_max_of_le_right (by simp), fun Q hQ ↦ ?_⟩
  have h0 := ae_iff.1 (hτQ _ (hEQ Q hQ))
  refine measure_mono_null (fun ω hω ↦ ?_) h0
  simp only [mem_ofPred_eq] at hω ⊢
  exact fun hlt ↦ (max_lt hlt (WithTop.natCast_lt_top 1)).ne hω

/-- **The rejection events of a power-one test are finite-block certificates** [Ram26, proof of
Theorem 3.1, (i) ⇒ (iv)]. For a level-`α` sequential test `τ` with power one, `α < 1`, the events
`B_n` of the first `n` observations with `{τ ≤ n} = {(X_1, …, X_n) ∈ B_n}` have
`π_n(B_n) ≤ α`, and `Q^n(B_n) = Q^∞(τ ≤ n) → 1 > α` for every alternative `Q`. -/
lemma hasFiniteBlockCertificates_of_hasPowerOneTest {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {α : ℝ≥0∞} (hα : α < 1) (h : HasPowerOneTest Pcal Qcal α) :
    HasFiniteBlockCertificates Pcal Qcal := by
  obtain ⟨τ, hτ, -, hτQ⟩ := h
  choose B hB hBτ using fun m : ℕ ↦
    hτ.isStoppingTime.exists_measurableSet_initSeg_preimage (m + 1)
  refine ⟨fun m ↦ m + 1, B, fun m ↦ Nat.le_add_left 1 m, hB, fun Q hQm ↦ ?_⟩
  -- `R ^ (m + 1) (B m) = R^∞ (τ ≤ m + 1)` for every probability measure `R`
  have hRB (R : Measure 𝓧) [IsProbabilityMeasure R] (m : ℕ) :
      Measure.pi (fun _ : Fin (m + 1) ↦ R) (B m) =
        Measure.infinitePi (fun _ : ℕ ↦ R) {ω | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} := by
    rw [← hBτ m, (measurePreserving_initSeg R (m + 1)).measure_preimage
      (hB m).nullMeasurableSet]
  have := hQ Q hQm
  -- `Q^∞ (τ ≤ m + 1)` tends to `Q^∞ (τ < ∞) = 1 > α`
  have hmono : Monotone fun m : ℕ ↦ {ω : ℕ → 𝓧 | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} :=
    fun a b hab ω (hω : τ ω ≤ _) ↦ (show τ ω ≤ ((b + 1 : ℕ) : WithTop ℕ) from
      hω.trans (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hU : ⋃ m : ℕ, {ω : ℕ → 𝓧 | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} = {ω | τ ω ≠ ⊤} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ ↦ ne_top_of_le_ne_top (WithTop.natCast_ne_top _) hm, fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
    exact ⟨k, by rw [← hk, Nat.cast_withTop]; exact WithTop.coe_le_coe.2 (Nat.le_add_right k 1)⟩
  have hone : Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | τ ω ≠ ⊤} = 1 := by
    rw [measure_congr (ae_eq_univ.2 ?_), measure_univ]
    convert hτQ Q hQm using 2
    ext ω
    simp
  have hlim := tendsto_measure_iUnion_atTop (μ := Measure.infinitePi (fun _ : ℕ ↦ Q)) hmono
  rw [hU, hone] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds hα)).exists
  refine ⟨m, lt_of_le_of_lt ?_ (by rw [hRB]; exact hm)⟩
  refine iSup₂_le fun P hPm ↦ ?_
  have := hP P hPm
  calc Measure.pi (fun _ : Fin (m + 1) ↦ P) (B m)
  _ = Measure.infinitePi (fun _ : ℕ ↦ P) {ω | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} := hRB P m
  _ ≤ Measure.infinitePi (fun _ : ℕ ↦ P) {ω | τ ω < ⊤} :=
    measure_mono fun ω (hω : τ ω ≤ _) ↦
      (show τ ω < ⊤ from lt_of_le_of_lt hω (WithTop.natCast_lt_top _))
  _ ≤ α := hτ.measure_lt_top_le _ (infinitePi_mem_iidNull hPm)

/-! ### Randomized tests and scores -/

/-- **Rational declared levels** [Ram26, Theorem 3.1 (v)]. From finite-block certificates, the
indicators of the events, each declared at every rational level in `[0, 1]`, form a countable
family of tests such that every alternative `Q` has one with `size ≤ q < 𝔼_{Q^n} φ`. -/
lemma exists_tests_of_hasFiniteBlockCertificates {Pcal Qcal : Set (Measure 𝓧)}
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ (n : ℕ → ℕ) (φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ) (q : ℕ → ℚ), (∀ m, 1 ≤ n m) ∧
      (∀ m, Measurable (φ m) ∧ ∀ x, φ m x ∈ Icc (0 : ℝ) 1) ∧ (∀ m, q m ∈ Icc (0 : ℚ) 1) ∧
      ∀ Q ∈ Qcal, ∃ m, testSize Pcal (n m) (φ m) ≤ ((q m : ℝ) : EReal) ∧
        (q m : ℝ) < ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) := by
  obtain ⟨n, B, hn, hB, hcert⟩ := h
  set r : ℕ → ℚ := fun j ↦ max 0 (min 1 ((Encodable.decode (α := ℚ) j).getD 0))
  refine ⟨fun i ↦ n (Nat.unpair i).1, fun i ↦ (B (Nat.unpair i).1).indicator 1,
    fun i ↦ r (Nat.unpair i).2, fun i ↦ hn _,
    fun i ↦ ⟨measurable_const.indicator (hB _), fun x ↦ ?_⟩,
    fun i ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun Q hQm ↦ ?_⟩
  · by_cases hx : x ∈ B (Nat.unpair i).1 <;> simp [hx]
  have := hQ Q hQm
  obtain ⟨m, hm⟩ := hcert Q hQm
  obtain ⟨q₀, hq₀, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hm
  change nullSize Pcal (n m) (B m) < ENNReal.ofReal q₀ at hlo
  change ENNReal.ofReal q₀ < Measure.pi (fun _ : Fin (n m) ↦ Q) (B m) at hhi
  have hq₁ : (q₀ : ℝ) < 1 :=
    (ENNReal.ofReal_lt_one).1 (hhi.trans_le prob_le_one)
  have hq₀' : (0 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hr : r (Encodable.encode q₀) = q₀ := by
    simp only [r, Encodable.encodek, Option.getD_some]
    rw [min_eq_right (by exact_mod_cast hq₁.le), max_eq_right hq₀]
  have key : ∀ p : ℕ × ℕ, p = (m, Encodable.encode q₀) →
      testSize Pcal (n p.1) ((B p.1).indicator 1) ≤ ((r p.2 : ℝ) : EReal) ∧
        (r p.2 : ℝ) < ∫ x, (B p.1).indicator 1 x ∂Measure.pi (fun _ : Fin (n p.1) ↦ Q) := by
    rintro p rfl
    rw [hr]
    refine ⟨iSup₂_le fun P hPm ↦ EReal.coe_le_coe_iff.2 ?_, ?_⟩
    · rw [integral_indicator_one (hB m), measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal hq₀' (le_trans ?_ hlo.le)
      exact le_iSup₂ (f := fun P (_ : P ∈ Pcal) ↦ Measure.pi (fun _ : Fin (n m) ↦ P) (B m)) P hPm
    · rw [integral_indicator_one (hB m), measureReal_def]
      exact (ENNReal.ofReal_lt_iff_lt_toReal hq₀' (measure_ne_top _ _)).1 hhi
  exact ⟨Nat.pair m (Encodable.encode q₀), key _ (Nat.unpair_pair _ _)⟩

/-- A measurable function with values in `[0, 1]` has an integral in `[0, 1]` under a probability
measure. -/
private lemma integral_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∫ x, φ x ∂μ ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun x ↦ (hφ x).1,
    (integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hφ x).1) (integrable_const 1)
      (ae_of_all _ fun x ↦ (hφ x).2)).trans (by simp)⟩

/-- **Centering randomized tests** [Ram26, proof of Theorem 3.1, (v) ⇒ (vi)]. A countable family
of randomized tests with a strict power-size gap at every alternative gives bounded scores
`φ_m - size(φ_m)` with nonpositive null means and a positive mean at every alternative. When the
null is empty, the size is `⊥` and the score is `φ_m + 1`. -/
lemma exists_scores_of_tests {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {n : ℕ → ℕ} {φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ} (hn : ∀ m, 1 ≤ n m)
    (hφ : ∀ m, Measurable (φ m) ∧ ∀ x, φ m x ∈ Icc (0 : ℝ) 1)
    (hcert : ∀ Q ∈ Qcal, ∃ m, testSize Pcal (n m) (φ m) <
      ((∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) : ℝ) : EReal)) :
    ∃ (n : ℕ → ℕ) (h : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ), (∀ m, 1 ≤ n m) ∧
      (∀ m, Measurable (h m) ∧ ∃ C, ∀ x, |h m x| ≤ C) ∧
      (∀ m, ∀ P ∈ Pcal, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ 0) ∧
      ∀ Q ∈ Qcal, ∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) := by
  set c : ℕ → ℝ := fun m ↦
    if testSize Pcal (n m) (φ m) = ⊥ then -1 else (testSize Pcal (n m) (φ m)).toReal
  have hint (m : ℕ) (R : Measure 𝓧) [IsProbabilityMeasure R] :
      Integrable (φ m) (Measure.pi fun _ : Fin (n m) ↦ R) :=
    Integrable.of_bound (hφ m).1.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [((hφ m).2 x).1, ((hφ m).2 x).2])
  -- the size is at most `1`
  have hsize_ne_top (m : ℕ) : testSize Pcal (n m) (φ m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top 1) (iSup₂_le fun P hPm ↦ ?_)
    have := hP P hPm
    exact EReal.coe_le_coe_iff.2 (integral_mem_Icc (hφ m).2).2
  -- where the size is finite, `c m` is the size
  have hc (m : ℕ) (h : testSize Pcal (n m) (φ m) ≠ ⊥) :
      ((c m : ℝ) : EReal) = testSize Pcal (n m) (φ m) := by
    simp only [c, h, ite_false]
    exact EReal.coe_toReal (hsize_ne_top m) h
  have hsub (m : ℕ) (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, (φ m x - c m) ∂Measure.pi (fun _ : Fin (n m) ↦ R) =
        ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ R) - c m := by
    rw [integral_sub (hint m R) (integrable_const _), integral_const, probReal_univ, one_smul]
  refine ⟨n, fun m x ↦ φ m x - c m, hn, fun m ↦ ⟨(hφ m).1.sub_const _, 1 + |c m|, fun x ↦ ?_⟩,
    fun m P hPm ↦ ?_, fun Q hQm ↦ ?_⟩
  · refine (abs_sub _ _).trans ?_
    have := ((hφ m).2 x)
    rw [abs_of_nonneg this.1]
    linarith [this.2]
  · have := hP P hPm
    have hle : ((∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) : ℝ) : EReal) ≤
        testSize Pcal (n m) (φ m) :=
      le_iSup₂ (f := fun P (_ : P ∈ Pcal) ↦
        ((∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) : ℝ) : EReal)) P hPm
    have hne : testSize Pcal (n m) (φ m) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
    rw [← hc m hne, EReal.coe_le_coe_iff] at hle
    rw [hsub m P]
    linarith
  · have := hQ Q hQm
    obtain ⟨m, hm⟩ := hcert Q hQm
    refine ⟨m, ?_⟩
    rw [hsub m Q, sub_pos]
    by_cases hbot : testSize Pcal (n m) (φ m) = ⊥
    · simp only [c, hbot, ite_true]
      linarith [(integral_mem_Icc (μ := Measure.pi fun _ : Fin (n m) ↦ Q) (hφ m).2).1]
    · rw [← hc m hbot, EReal.coe_lt_coe_iff] at hm
      exact hm

/-! ### Scores and estimable functionals -/

/-- The integral of a measurable bounded function of `n` observations is invariant under the
permutations of the observations, under a product law. -/
private lemma integral_comp_perm {n : ℕ} (R : Measure 𝓧) [IsProbabilityMeasure R]
    (σ : Equiv.Perm (Fin n)) (h : (Fin n → 𝓧) → ℝ) :
    ∫ x, h (x ∘ σ) ∂Measure.pi (fun _ : Fin n ↦ R) = ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ R) := by
  have hmp := measurePreserving_arrowCongr' (fun _ : Fin n ↦ R) (fun _ : Fin n ↦ R) σ.symm
    (MeasurableEquiv.refl 𝓧) fun _ ↦ MeasurePreserving.id R
  rw [← hmp.integral_comp' h]
  congr 1

/-- **Bounded estimable functionals** [Ram26, proof of Theorem 3.1, (vi) ⇒ (vii)]. The integral
against `R ^ n` of a measurable bounded function `h` of `n` observations is a bounded estimable
functional of `R`: its symmetrization `(1/n!) ∑_σ h (x ∘ σ)` is a bounded measurable symmetric
kernel with the same integral under every product law. -/
lemma isBoundedEstimable_integral {n : ℕ} {h : (Fin n → 𝓧) → ℝ} (hh : Measurable h)
    (hb : ∃ C, ∀ x, |h x| ≤ C) :
    IsBoundedEstimable fun R ↦ ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ R) := by
  obtain ⟨C, hC⟩ := hb
  set c : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have hperm (σ : Equiv.Perm (Fin n)) : Measurable fun x : Fin n → 𝓧 ↦ x ∘ σ :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  refine ⟨n, fun x ↦ c⁻¹ * ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ),
    (Finset.measurable_sum _ fun σ _ ↦ hh.comp (hperm σ)).const_mul _, ⟨C, fun x ↦ ?_⟩,
    fun τ x ↦ ?_, fun R _ ↦ ?_⟩
  · rw [abs_mul, abs_inv, abs_of_pos hc]
    calc c⁻¹ * |∑ σ : Equiv.Perm (Fin n), h (x ∘ σ)|
    _ ≤ c⁻¹ * ∑ _σ : Equiv.Perm (Fin n), C := by
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ hC _)
    _ = C := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change c⁻¹ * (c * C) = C
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · dsimp only
    congr 1
    calc ∑ σ : Equiv.Perm (Fin n), h ((x ∘ τ) ∘ σ)
    _ = ∑ σ : Equiv.Perm (Fin n), h (x ∘ ⇑(τ * σ)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_assoc]
    _ = ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ) :=
      Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) ↦ h (x ∘ ⇑σ))
  · have hint (σ : Equiv.Perm (Fin n)) :
        Integrable (fun x ↦ h (x ∘ σ)) (Measure.pi fun _ : Fin n ↦ R) :=
      Integrable.of_bound (hh.comp (hperm σ)).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ hC _)
    rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint σ]
    simp_rw [integral_comp_perm R _ h]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = c⁻¹ * (c * _)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- The integral of a function of the first `n` of `n + 1` observations is its integral under the
`n`-sample law. -/
private lemma integral_comp_castSucc {n : ℕ} (R : Measure 𝓧) [IsProbabilityMeasure R]
    {g : (Fin n → 𝓧) → ℝ} (hg : Measurable g) :
    ∫ x, g (fun i ↦ x (Fin.castSucc i)) ∂Measure.pi (fun _ : Fin (n + 1) ↦ R) =
      ∫ x, g x ∂Measure.pi (fun _ : Fin n ↦ R) := by
  have hg' : Measurable fun x : Fin (n + 1) → 𝓧 ↦ g (fun i ↦ x (Fin.castSucc i)) :=
    hg.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
  rw [← (measurePreserving_initSeg R (n + 1)).map_eq, ← (measurePreserving_initSeg R n).map_eq,
    integral_map (measurable_initSeg _).aemeasurable hg'.aestronglyMeasurable,
    integral_map (measurable_initSeg _).aemeasurable hg.aestronglyMeasurable]
  congr 1
  funext ω
  congr 1
  funext i
  simp only [initSeg_apply, Fin.val_castSucc]

/-- **Scores from bounded estimable functionals** [Ram26, proof of Theorem 3.1, (vii) ⇒ (vi)].
The kernels of bounded estimable functionals, read on one more observation to have degree at least
one, are scores. -/
lemma exists_scores_of_isBoundedEstimable {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {F : ℕ → Measure 𝓧 → ℝ} (hF : ∀ m, IsBoundedEstimable (F m))
    (hFP : ∀ m, ∀ P ∈ Pcal, F m P ≤ 0) (hFQ : ∀ Q ∈ Qcal, ∃ m, 0 < F m Q) :
    ∃ (n : ℕ → ℕ) (h : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ), (∀ m, 1 ≤ n m) ∧
      (∀ m, Measurable (h m) ∧ ∃ C, ∀ x, |h m x| ≤ C) ∧
      (∀ m, ∀ P ∈ Pcal, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ 0) ∧
      ∀ Q ∈ Qcal, ∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) := by
  choose n g hgm hgb _ hgF using hF
  refine ⟨fun m ↦ n m + 1, fun m x ↦ g m fun i ↦ x (Fin.castSucc i),
    fun m ↦ Nat.le_add_left 1 _, fun m ↦ ⟨(hgm m).comp
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _), (hgb m).imp fun C hC x ↦ hC _⟩,
    fun m P hPm ↦ ?_, fun Q hQm ↦ ?_⟩
  · have := hP P hPm
    rw [integral_comp_castSucc P (hgm m), ← hgF m P this]
    exact hFP m P hPm
  · have := hQ Q hQm
    obtain ⟨m, hm⟩ := hFQ Q hQm
    refine ⟨m, ?_⟩
    rw [integral_comp_castSucc Q (hgm m), ← hgF m Q this]
    exact hm

/-! ### Test supermartingales on a reduced clock -/

/-- **Ville's inequality on a reduced clock** [Ram26, proof of Theorem 3.1, (viii) ⇒ (ii)]. A
nonnegative process `S`, adapted to the filtration of the observations at the times `t k` of a
monotone clock, with `S 0 = 1` and a supermartingale under the i.i.d. law of every `P ∈ 𝒫`, gives
for every `α ≠ 0` a level-`α` sequential test, the time `t κ` at which it first reaches `α⁻¹`
(at least `1`), with power one against the alternatives under which `S` tends to `∞`. -/
lemma hasPowerOneTest_of_supermartingale {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {t : ℕ → ℕ} (ht : Monotone t)
    {S : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hS : ∀ k, Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (t k)] (S k))
    (hS0 : ∀ ω, S 0 ω = 1)
    (hsup : ∀ P ∈ Pcal, ∀ k, ∀ A, MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (t k)] A →
      ∫⁻ ω in A, S (k + 1) ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
        ∫⁻ ω in A, S k ω ∂Measure.infinitePi (fun _ : ℕ ↦ P))
    (hSQ : ∀ Q ∈ Qcal, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun k ↦ S k ω) atTop (𝓝 ⊤))
    {α : ℝ≥0∞} (hα : α ≠ 0) : HasPowerOneTest Pcal Qcal α := by
  have hTS : IsTestSupermartingale S ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp ht)
      (iidNull Pcal) :=
    { adapted := fun k ↦ (Filtration.measurable_comp_iff _ _ k).2 (hS k)
      setLIntegral_succ_le := forall_mem_iidNull.2 fun P hPm k A hA ↦
        hsup P hPm k A ((Filtration.measurableSet_comp_iff _ _ k).1 hA)
      lintegral_zero_le := forall_mem_iidNull.2 fun P hPm ↦ by
        have := hP P hPm
        simp [hS0] }
  have hE := hTS.isEProcess (forall_mem_iidNull.2 fun P hPm ↦ by
    have := hP P hPm
    infer_instance)
  obtain ⟨κ, hκ, hκQ⟩ := hE.exists_isLevelStoppingTime_ae_lt_top hα
  refine ⟨fun ω ↦ max ((κ ω).map t) ((1 : ℕ) : WithTop ℕ), (hκ.map ht).max_natCast 1,
    fun ω ↦ le_max_of_le_right (by simp), fun Q hQm ↦ ?_⟩
  have hsupQ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ⨆ k, S k ω = ∞ := by
    filter_upwards [hSQ Q hQm] with ω hω
    exact top_le_iff.1 (le_of_tendsto' hω fun k ↦ le_iSup (fun k ↦ S k ω) k)
  have h0 := ae_iff.1 (hκQ _ hsupQ)
  refine measure_mono_null (fun ω hω ↦ ?_) h0
  simp only [mem_ofPred_eq] at hω ⊢
  intro hlt
  refine (max_lt ?_ (WithTop.natCast_lt_top 1)).ne hω
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hlt.ne
  rw [← hk]
  exact WithTop.coe_lt_top _

/-! ### The theorem -/

/-- **Finite-block characterizations of power-one testing** [Ram26, Theorem 3.1]: the following
are equivalent.
* (i) For some `α ∈ (0, 1)`, a level-`α` sequential test has power one against every `Q ∈ 𝒬`.
* (ii) The same for every `α ∈ (0, 1)`.
* (iii) Some e-process for `𝒫` tends to `∞` almost surely under every `Q^∞`, `Q ∈ 𝒬`.
* (iii′) Some e-process for `𝒫` has `limsup = ∞` almost surely under every `Q^∞`.
* (iv) Countably many events `B m` of `n m` observations have `Q^{n m}(B m) > π_{n m}(B m)` for some
  `m`, for every `Q ∈ 𝒬`.
* (v) The same with randomized tests `φ m`: `𝔼_{Q^{n m}} φ m > size(φ m)`; and (v′) its form with
  rational declared levels `size(φ m) ≤ q m < 𝔼_{Q^{n m}} φ m`.
* (vi) The same with bounded scores `h m` with `𝔼_{P^{n m}} h m ≤ 0` for every `P ∈ 𝒫`:
  `𝔼_{Q^{n m}} h m > 0`.
* (vii) The same with bounded estimable functionals: `F m P ≤ 0` on `𝒫` and `F m Q > 0`.
* (viii) For deterministic nondecreasing times `t k ≤ k` with `t 0 = 0` and `t k / k → 1`, a
  nonnegative process `S` adapted to the filtration at the times `t k`, with `S 0 = 1`, is an
  integrable supermartingale under every `P^∞`, `P ∈ 𝒫`, and tends to `∞` under every `Q^∞`. -/
theorem theorem_3_1 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    List.TFAE [
      ∃ α : ℝ≥0∞, 0 < α ∧ α < 1 ∧ HasPowerOneTest Pcal Qcal α,
      ∀ α : ℝ≥0∞, 0 < α → α < 1 → HasPowerOneTest Pcal Qcal α,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
        ∀ Q ∈ Qcal, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n ↦ E n ω) atTop
            (nhds ⊤),
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
        ∀ Q ∈ Qcal, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), limsup (fun n ↦ E n ω) atTop = ⊤,
      HasFiniteBlockCertificates Pcal Qcal,
      ∃ (n : ℕ → ℕ) (φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ), (∀ m, 1 ≤ n m) ∧
        (∀ m, Measurable (φ m) ∧ ∀ x, φ m x ∈ Icc (0 : ℝ) 1) ∧
        ∀ Q ∈ Qcal, ∃ m, testSize Pcal (n m) (φ m) <
          ((∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) : ℝ) : EReal),
      ∃ (n : ℕ → ℕ) (φ : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ) (q : ℕ → ℚ), (∀ m, 1 ≤ n m) ∧
        (∀ m, Measurable (φ m) ∧ ∀ x, φ m x ∈ Icc (0 : ℝ) 1) ∧ (∀ m, q m ∈ Icc (0 : ℚ) 1) ∧
        ∀ Q ∈ Qcal, ∃ m, testSize Pcal (n m) (φ m) ≤ ((q m : ℝ) : EReal) ∧
          (q m : ℝ) < ∫ x, φ m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q),
      ∃ (n : ℕ → ℕ) (h : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ), (∀ m, 1 ≤ n m) ∧
        (∀ m, Measurable (h m) ∧ ∃ C, ∀ x, |h m x| ≤ C) ∧
        (∀ m, ∀ P ∈ Pcal, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) ≤ 0) ∧
        ∀ Q ∈ Qcal, ∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q),
      ∃ F : ℕ → Measure 𝓧 → ℝ, (∀ m, IsBoundedEstimable (F m)) ∧
        (∀ m, ∀ P ∈ Pcal, F m P ≤ 0) ∧ ∀ Q ∈ Qcal, ∃ m, 0 < F m Q,
      ∃ (t : ℕ → ℕ) (S : ℕ → (ℕ → 𝓧) → ℝ≥0∞), t 0 = 0 ∧ Monotone t ∧ (∀ k, t k ≤ k) ∧
        Tendsto (fun k ↦ (t k : ℝ) / k) atTop (nhds 1) ∧
        (∀ k, Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (t k)] (S k)) ∧
        (∀ ω, S 0 ω = 1) ∧
        (∀ P ∈ Pcal, ∀ k, ∫⁻ ω, S k ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) < ∞ ∧
          ∀ A, MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (t k)] A →
            ∫⁻ ω in A, S (k + 1) ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ ∫⁻ ω in A,
                S k ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) ∧
        ∀ Q ∈ Qcal, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun k ↦ S k ω) atTop
            (nhds ⊤)] := by
  tfae_have 3 → 4 := fun ⟨E, hE, hEQ⟩ ↦
    ⟨E, hE, fun Q hQm ↦ (hEQ Q hQm).mono fun ω hω ↦ hω.limsup_eq⟩
  tfae_have 4 → 2 := fun ⟨E, hE, hEQ⟩ α hα _ ↦ by
    refine hasPowerOneTest_of_isEProcess hE (fun Q hQm ↦ ?_) hα.ne'
    filter_upwards [hEQ Q hQm] with ω hω
    exact top_le_iff.1 (hω ▸ limsup_le_iSup)
  tfae_have 2 → 1 := fun h ↦ ⟨2⁻¹, by simp, ENNReal.inv_lt_one.2 ENNReal.one_lt_two,
    h _ (by simp) (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)⟩
  tfae_have 1 → 5 := fun ⟨α, _, hα1, h⟩ ↦
    hasFiniteBlockCertificates_of_hasPowerOneTest hP hQ hα1 h
  tfae_have 5 → 7 := exists_tests_of_hasFiniteBlockCertificates hQ
  tfae_have 7 → 6 := fun ⟨n, φ, q, hn, hφ, _, hcert⟩ ↦ ⟨n, φ, hn, hφ, fun Q hQm ↦
    let ⟨m, h1, h2⟩ := hcert Q hQm
    ⟨m, h1.trans_lt (EReal.coe_lt_coe_iff.2 h2)⟩⟩
  tfae_have 6 → 8 := fun ⟨n, φ, hn, hφ, hcert⟩ ↦ exists_scores_of_tests hP hQ hn hφ hcert
  tfae_have 8 → 3 := fun ⟨n, h, hn, hh, hnull, hpos⟩ ↦ by
    obtain ⟨E, hE, hEQ⟩ := exists_isEProcess_of_scores hP hn (fun m ↦ (hh m).1)
      (fun m ↦ (hh m).2) hnull
    refine ⟨E, hE, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    exact (hEQ Q (hpos Q hQm)).1
  tfae_have 8 → 9 := fun ⟨n, h, _, hh, hnull, hpos⟩ ↦
    ⟨fun m R ↦ ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ R),
      fun m ↦ isBoundedEstimable_integral (hh m).1 (hh m).2, hnull, hpos⟩
  tfae_have 9 → 8 := fun ⟨F, hF, hFP, hFQ⟩ ↦ exists_scores_of_isBoundedEstimable hP hQ hF hFP hFQ
  tfae_have 8 → 10 := fun ⟨n, h, hn, hh, hnull, hpos⟩ ↦ by
    obtain ⟨S, hS, hS0, hSQ⟩ := exists_isTestSupermartingale_sqBlockProd_of_scores hP hn
      (fun m ↦ (hh m).1) (fun m ↦ (hh m).2) hnull
    refine ⟨fun k ↦ Nat.sqrt k ^ 2, S, by simp, monotone_sqrt_sq, sqrt_sq_le,
      tendsto_sqrt_sq_div, fun k ↦ (Filtration.measurable_comp_iff _ _ k).1 (hS.adapted k), hS0,
      fun P hPm k ↦ ⟨?_, fun A hA ↦ hS.setLIntegral_succ_le _ (infinitePi_mem_iidNull hPm) k A
        ((Filtration.measurableSet_comp_iff _ _ k).2 hA)⟩, fun Q hQm ↦ ?_⟩
    · exact (hS.lintegral_le_one (infinitePi_mem_iidNull hPm) k).trans_lt ENNReal.one_lt_top
    · have := hQ Q hQm
      exact hSQ Q (hpos Q hQm)
  tfae_have 10 → 2 := fun ⟨t, S, _, ht, _, _, hS, hS0, hsup, hSQ⟩ α hα _ ↦
    hasPowerOneTest_of_supermartingale hP ht hS hS0 (fun P hPm k ↦ (hsup P hPm k).2) hSQ hα.ne'
  tfae_finish

end Ramdas2026Complete
