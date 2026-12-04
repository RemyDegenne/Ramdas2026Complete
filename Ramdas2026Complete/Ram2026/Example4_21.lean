/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Ramdas2026Complete.ForLMLExplore.Probability.Independence.PairwiseLimit
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import LMLExplore.EValues.EffectiveSet.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Ordinary ARL does not characterize testability

[Ram26, Example 4.21]: on `[0, 1] × {0, 1}^ℕ`, the alternative `Q` (uniform times fair bits) has
intrinsic rate `0` against the null of the laws `P_k` that force the `k`-th bit to `1`, so no
finite-block certificate separates it; yet a data-only alarm family has every null average run
length in `[γ, γ + 2)` and robust Lorden delay at most `2`.

## Implementation notes

`Γ(Q) = 0`: `P_k^n` is `2^n` times `Q^n` restricted to the event `E_k` that the `k`-th bit of the
`n` observations is `1`, and the events `E_k` are pairwise independent under `Q^n`, of probability
`2^{-n}`. Bessel's inequality in `L²(Q^n)` for the centred indicators of the `E_k` gives
`Q^n(A ∩ E_k) → 2^{-n} Q^n(A)` for every measurable `A`, so that `P_k^n → Q^n` setwise and `Q^n` is
in the effective null of `{P_k^n}`, which is closed under setwise limits.

The alarm: the cell index `J = ⌊1 / U_1⌋ - 1` of the uniform coordinate of the first observation
plays the role of the paper's selector, with weights `w_j = P(J = j) > 0` (the paper's choice of
the partition is immaterial), and `T_γ = min (τ_J, ⌈γ / w_J⌉)`, with `τ_j` the first time that bit
`j` is `0`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

namespace OrdinaryARL

/-! ### The laws `Q` and `P_k` -/

/-- The fair coin on `{0, 1}`, the law of every bit under `Q` [Ram26, Example 4.21]. -/
noncomputable def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- The fair coin gives mass `1 / 2` to each point. -/
lemma fairCoin_apply (s : Set Bool) :
    fairCoin s = 2⁻¹ * (s.indicator 1 true + s.indicator 1 false) := by
  simp [fairCoin, mul_add]

/-- The fair coin is a probability measure. -/
instance : IsProbabilityMeasure fairCoin :=
  ⟨by rw [fairCoin_apply]; simp [ENNReal.inv_mul_cancel, one_add_one_eq_two]⟩

/-- The law of the `i`-th bit under `P_k` [Ram26, Example 4.21]: `1` surely if `i = k`, a fair
coin otherwise. -/
noncomputable def bitLaw (k i : ℕ) : Measure Bool :=
  if i = k then Measure.dirac true else fairCoin

/-- The laws of the bits under `P_k` are probability measures. -/
instance (k i : ℕ) : IsProbabilityMeasure (bitLaw k i) := by
  unfold bitLaw
  split_ifs <;> infer_instance

/-- [Ram26, proof of Example 4.21]: the law of the bits under `P_k` has density
`2 · 1{bit k = 1}` with respect to the fair bits. -/
lemma infinitePi_bitLaw (k : ℕ) :
    Measure.infinitePi (bitLaw k) =
      (2 : ℝ≥0∞) • (Measure.infinitePi fun _ : ℕ ↦ fairCoin).restrict {ω | ω k = true} := by
  classical
  refine (Measure.eq_infinitePi _ fun s t ht ↦ ?_).symm
  have hk : MeasurableSet {ω : ℕ → Bool | ω k = true} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  -- a box intersected with `{bit k = 1}` is a box over `insert k s`
  have hset : (s : Set ℕ).pi t ∩ {ω | ω k = true} = ((insert k s : Finset ℕ) : Set ℕ).pi
      (Function.update t k ({true} ∩ if k ∈ s then t k else univ)) := by
    ext ω
    simp only [mem_inter_iff, Set.mem_pi, Finset.coe_insert, mem_insert_iff, forall_eq_or_imp,
      Function.update_self, Finset.mem_coe, mem_ofPred_eq]
    by_cases hks : k ∈ s
    · simp only [hks, ite_true]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h2, h1 k hks⟩, fun i hi ↦ ?_⟩
        by_cases hik : i = k
        · subst hik; simpa [h2] using h1 i hi
        · simp [Function.update_of_ne hik, h1 i hi]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun i hi ↦ ?_, h1⟩
        by_cases hik : i = k
        · subst hik; simpa using h2
        · simpa [Function.update_of_ne hik] using h3 i hi
    · simp only [hks, ite_false, mem_univ, and_true, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun i hi ↦ ?_⟩
        have hik : i ≠ k := fun h ↦ hks (h ▸ hi)
        simp [Function.update_of_ne hik, h1 i hi]
      · rintro ⟨h1, h3⟩
        refine ⟨fun i hi ↦ ?_, h1⟩
        have hik : i ≠ k := fun h ↦ hks (h ▸ hi)
        simpa [Function.update_of_ne hik] using h3 i hi
  rw [smul_apply, Measure.restrict_apply' hk, hset,
    Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self k s), Finset.erase_insert_eq_erase,
    Function.update_self]
  have hrest : ∏ i ∈ s.erase k, fairCoin (Function.update t k
      ({true} ∩ if k ∈ s then t k else univ) i) = ∏ i ∈ s.erase k, fairCoin (t i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hrhs : ∏ i ∈ s, bitLaw k i (t i) =
      (if k ∈ s then Measure.dirac true (t k) else 1) * ∏ i ∈ s.erase k, fairCoin (t i) := by
    have hcongr : ∏ i ∈ s.erase k, bitLaw k i (t i) = ∏ i ∈ s.erase k, fairCoin (t i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [bitLaw, ite_eq_right (Finset.ne_of_mem_erase hi)]
    split_ifs with hks
    · rw [← Finset.mul_prod_erase _ _ hks, hcongr, bitLaw, ite_eq_left rfl]
    · rw [← hcongr, Finset.erase_eq_of_notMem hks, one_mul]
  rw [hrest, hrhs, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [fairCoin_apply]
  split_ifs with hks
  · by_cases htk : true ∈ t k
    · simp [htk, ENNReal.mul_inv_cancel]
    · simp [htk]
  · simp [ENNReal.mul_inv_cancel]

/-- The alternative `Q` of [Ram26, Example 4.21]: a uniform coordinate and independent fair
bits. -/
noncomputable def lawQ : Measure (unitInterval × (ℕ → Bool)) :=
  (volume : Measure unitInterval).prod (Measure.infinitePi fun _ : ℕ ↦ fairCoin)

/-- The null law `P_k` of [Ram26, Example 4.21]: as `Q`, except that the `k`-th bit is `1`. -/
noncomputable def lawP (k : ℕ) : Measure (unitInterval × (ℕ → Bool)) :=
  (volume : Measure unitInterval).prod (Measure.infinitePi (bitLaw k))

/-- `Q` is a probability measure. -/
instance : IsProbabilityMeasure lawQ := by
  unfold lawQ
  infer_instance

/-- `P_k` is a probability measure. -/
instance (k : ℕ) : IsProbabilityMeasure (lawP k) := by
  unfold lawP
  infer_instance

/-- [Ram26, proof of Example 4.21]: `P_k` has density `2 · 1{bit k = 1}` with respect to `Q`. -/
lemma lawP_eq (k : ℕ) : lawP k = (2 : ℝ≥0∞) • lawQ.restrict {x | x.2 k = true} := by
  have h := Measure.prod_restrict (μ := (volume : Measure unitInterval))
    (ν := Measure.infinitePi fun _ : ℕ ↦ fairCoin) univ {ω : ℕ → Bool | ω k = true}
  rw [Measure.restrict_univ, univ_prod] at h
  rw [lawP, infinitePi_bitLaw, Measure.prod_smul_right, h]
  rfl

/-- [Ram26, proof of Example 4.21]: `P_k^n` has density `2^n` times the indicator that the `k`-th
bit of every observation is `1` with respect to `Q^n`. -/
lemma pi_lawP_eq (n k : ℕ) : Measure.pi (fun _ : Fin n ↦ lawP k) = (2 : ℝ≥0∞) ^ n •
    (Measure.pi fun _ : Fin n ↦ lawQ).restrict (univ.pi fun _ ↦ {x | x.2 k = true}) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hk : MeasurableSet {x : unitInterval × (ℕ → Bool) | x.2 k = true} :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) measurable_const
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
    Measure.pi_pi, smul_eq_mul, show (2 : ℝ≥0∞) ^ n = ∏ _i : Fin n, 2 by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lawP_eq, smul_apply, Measure.restrict_apply (hs i), smul_eq_mul]

/-- Under `Q`, the bits in a finite set `s` are all `1` with probability `2^{-|s|}`. -/
lemma lawQ_setOf_forall (s : Finset ℕ) :
    lawQ {x | ∀ i ∈ s, x.2 i = true} = 2⁻¹ ^ s.card := by
  have h : {x : unitInterval × (ℕ → Bool) | ∀ i ∈ s, x.2 i = true} =
      univ ×ˢ (s : Set ℕ).pi fun _ ↦ {true} := by
    ext x
    simp
  rw [h, lawQ, Measure.prod_prod, measure_univ, one_mul,
    Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete, Finset.prod_const]
  simp [fairCoin_apply]

/-! ### `Γ(Q) = 0` -/

/-- **`Γ(Q) = 0`** [Ram26, Example 4.21]: for every `n ≥ 1`, `P_k^n → Q^n` setwise as `k → ∞`, so
that `Q^n` is in the effective null of `{P_k^n}` and no `n`-sample e-variable grows under `Q^n`. -/
lemma bipolarRate_lawQ_eq_zero : bipolarRate lawQ (range lawP) = 0 := by
  have hS : ∀ P ∈ range lawP, P univ ≤ 1 := by
    rintro _ ⟨k, rfl⟩
    exact prob_le_one
  -- `Γ(Q) = 0` as soon as `Q^n` is in the effective null of `{P_k^n}` for every `n ≥ 1`
  refine le_antisymm (bipolarRate_le_iff.2 fun n hn ↦ ?_) (bipolarRate_nonneg lawQ hS)
  rw [maxLogGrowth_def, maxEPower_eq_zero_of_mem_effectiveSet
    (measure_univ_le_one_of_mem_sampleNull hS n) ?_, mul_zero]
  set E : ℕ → Set (Fin n → unitInterval × (ℕ → Bool)) :=
    fun k ↦ univ.pi fun _ ↦ {x | x.2 k = true} with hEdef
  have hF : ∀ k, MeasurableSet {x : unitInterval × (ℕ → Bool) | x.2 k = true} := fun k ↦
    measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) measurable_const
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦ MeasurableSet.univ_pi fun _ ↦ hF k
  -- `Q^n (E k) = 2⁻ⁿ` and `Q^n (E j ∩ E k) = 4⁻ⁿ`
  have hmeas : ∀ s : Finset ℕ, (Measure.pi fun _ : Fin n ↦ lawQ).real
      (univ.pi fun _ ↦ {x : unitInterval × (ℕ → Bool) | ∀ i ∈ s, x.2 i = true}) =
        (((2 : ℝ) ^ s.card)⁻¹) ^ n := by
    intro s
    rw [measureReal_def, Measure.pi_pi, lawQ_setOf_forall, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hp : ∀ k, (Measure.pi fun _ ↦ lawQ).real (E k) = ((2 : ℝ) ^ n)⁻¹ := by
    intro k
    have : E k = univ.pi fun _ ↦ {x | ∀ i ∈ ({k} : Finset ℕ), x.2 i = true} := by
      ext
      simp [E]
    rw [this, hmeas]
    simp [inv_pow]
  have hpair : ∀ j k, j ≠ k →
      (Measure.pi fun _ ↦ lawQ).real (E j ∩ E k) = (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
    intro j k hjk
    have : E j ∩ E k = univ.pi fun _ ↦ {x | ∀ i ∈ ({j, k} : Finset ℕ), x.2 i = true} := by
      ext
      simp [E, forall_and]
    rw [this, hmeas, Finset.card_pair hjk, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hp0 : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hp1 : ((2 : ℝ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two hn)
  -- `P_k^n (A) = 2^n Q^n (A ∩ E k) → Q^n (A)`
  refine mem_effectiveSet_of_tendsto (l := atTop)
    (μs := fun k ↦ Measure.pi fun _ : Fin n ↦ lawP k)
    (Eventually.of_forall fun k ↦ subset_effectiveSet (pi_mem_sampleNull (mem_range_self k)))
    fun A hA ↦ ?_
  have h := (tendsto_measureReal_inter_of_pairwise hE hp0 hp1 hp hpair hA).const_mul
    ((2 : ℝ) ^ n)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h
  have h' := ENNReal.tendsto_ofReal h
  rw [ofReal_measureReal] at h'
  refine h'.congr fun k ↦ ?_
  rw [pi_lawP_eq, smul_apply, Measure.restrict_apply hA, smul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ofReal_measureReal, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-! ### The alarm family -/

/-- The selector `J` of [Ram26, Example 4.21], read from the uniform coordinate `u`:
`J(u) = ⌊1 / u⌋ - 1`, so that `J = j` on `(1 / (j + 2), 1 / (j + 1)]` for `j ≥ 1`. -/
noncomputable def selector (u : unitInterval) : ℕ := ⌊(u : ℝ)⁻¹⌋₊ - 1

/-- The selector is measurable. -/
lemma measurable_selector : Measurable selector :=
  (Measurable.of_discrete (f := fun n : ℕ ↦ n - 1)).comp measurable_subtypeVal.inv.nat_floor

/-- The weight `w_j = P(J = j)` of the `j`-th branch [Ram26, Example 4.21]. -/
noncomputable def weight (j : ℕ) : ℝ≥0∞ := volume (selector ⁻¹' {j})

/-- [Ram26, proof of Example 4.21]: every branch has a positive weight, as the selector is `j` on
the interval `(1 / (j + 2), 1 / (j + 1))`. -/
lemma weight_pos (j : ℕ) : 0 < weight j := by
  have hsub : Ioo (1 / ((j : ℝ) + 2)) (1 / ((j : ℝ) + 1)) ⊆
      Subtype.val '' (selector ⁻¹' {j}) := by
    rintro r ⟨h1, h2⟩
    have hr0 : 0 < r := lt_trans (by positivity) h1
    have hr1 : r ≤ 1 := h2.le.trans (by rw [div_le_one (by positivity)]; linarith)
    refine ⟨⟨r, hr0.le, hr1⟩, ?_, rfl⟩
    simp only [mem_preimage, mem_singleton_iff, selector]
    have : ⌊r⁻¹⌋₊ = j + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · rw [le_inv_comm₀ (by positivity) hr0]
        push_cast
        simpa [one_div] using h2.le
      · rw [inv_lt_comm₀ hr0 (by positivity)]
        push_cast
        simpa [one_div, add_assoc, one_add_one_eq_two] using h1
    omega
  rw [weight, unitInterval.volume_apply]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The weights are finite. -/
lemma weight_ne_top (j : ℕ) : weight j ≠ ∞ := measure_ne_top _ _

/-- The weights sum to `1`. -/
lemma tsum_weight : ∑' j, weight j = 1 := by
  simp only [weight]
  rw [← measure_iUnion (f := fun j ↦ selector ⁻¹' {j})
    (fun i j hij ↦ Set.disjoint_left.2 fun u h1 h2 ↦ hij (h1.symm.trans h2))
    fun j ↦ measurable_selector (measurableSet_singleton j)]
  have : (⋃ j, selector ⁻¹' {j}) = univ := by
    ext u
    simp
  rw [this, measure_univ]

/-- The weights are positive reals. -/
lemma toReal_weight_pos (j : ℕ) : 0 < (weight j).toReal :=
  ENNReal.toReal_pos (weight_pos j).ne' (weight_ne_top j)

/-- The cap `⌈γ / w_j⌉` of the `j`-th branch [Ram26, Example 4.21]. -/
noncomputable def alarmCap (γ : ℝ) (j : ℕ) : ℕ := ⌈γ / (weight j).toReal⌉₊

/-- For `γ > 0`, every cap is at least `1`. -/
lemma one_le_alarmCap {γ : ℝ} (hγ : 0 < γ) (j : ℕ) : 1 ≤ alarmCap γ j :=
  Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.lt_ceil.2 (by
    simpa using div_pos hγ (toReal_weight_pos j))))

/-- **The alarm** `T_γ = min (τ_J, ⌈γ / w_J⌉)` of [Ram26, Example 4.21], with `J` read from the
first observation and `τ_j` the first time `t ≥ 1` at which bit `j` of the `t`-th observation
`ω (t - 1)` is `0`: one plus the first index `i` at which bit `J` of `ω i` is `0` or the cap is
reached. -/
noncomputable def alarm (γ : ℝ) (ω : ℕ → unitInterval × (ℕ → Bool)) : ℕ :=
  Nat.find (⟨alarmCap γ (selector (ω 0).1), Or.inl (Nat.le_succ _)⟩ :
    ∃ i, alarmCap γ (selector (ω 0).1) ≤ i + 1 ∨ (ω i).2 (selector (ω 0).1) = false) + 1

/-- The alarm has not rung at time `n` exactly when the cap exceeds `n` (for `n ≥ 1`) and bit `J`
of the first `n` observations is `1`. -/
lemma lt_alarm_iff {γ : ℝ} {ω : ℕ → unitInterval × (ℕ → Bool)} {n : ℕ} :
    n < alarm γ ω ↔ ∀ i < n, i + 1 < alarmCap γ (selector (ω 0).1) ∧
      (ω i).2 (selector (ω 0).1) = true := by
  rw [alarm, Nat.lt_succ_iff, Nat.le_find_iff]
  simp only [not_or, not_le, Bool.not_eq_false]

/-- The selector of the first observation is measurable. -/
lemma measurable_selector_zero :
    Measurable fun ω : ℕ → unitInterval × (ℕ → Bool) ↦ selector (ω 0).1 :=
  measurable_selector.comp (measurable_fst.comp (measurable_pi_apply 0))

/-- The selected bit of the `i`-th observation is measurable. -/
lemma measurable_selectedBit (i : ℕ) :
    Measurable fun ω : ℕ → unitInterval × (ℕ → Bool) ↦ (ω i).2 (selector (ω 0).1) := by
  have h : Measurable fun p : ℕ × (ℕ → Bool) ↦ p.2 p.1 :=
    measurable_from_prod_countable_right fun j ↦ measurable_pi_apply j
  exact h.comp (measurable_selector_zero.prodMk (measurable_snd.comp (measurable_pi_apply i)))

/-- The alarm is measurable. -/
lemma measurable_alarm (γ : ℝ) : Measurable (alarm γ) := by
  unfold alarm
  refine (Measurable.of_discrete (f := fun n : ℕ ↦ n + 1)).comp (measurable_find _ fun k ↦ ?_)
  exact (measurable_selector_zero (t := {j | alarmCap γ j ≤ k + 1}) .of_discrete).union
    (measurable_selectedBit k (measurableSet_singleton false))

/-- [Ram26, proof of Example 4.21]: `T_γ` is an alarm time: whether it has rung at time `n` only
depends on the first `n` observations, and it is at least `1`. -/
lemma isAlarmTime_alarm (γ : ℝ) : IsAlarmTime (fun ω ↦ ((alarm γ ω : ℕ) : ℕ∞)) := by
  refine ⟨fun n ↦ ?_, fun ω ↦ ?_⟩
  · have hp : Measurable[Filtration.piLT n] fun ω : ℕ → unitInterval × (ℕ → Bool) ↦
        ∀ i < n, i + 1 < alarmCap γ (selector (ω 0).1) ∧
          (ω i).2 (selector (ω 0).1) = true := by
      refine Filtration.measurable_piLT_of_dependsOn ?_ ?_
      · refine Measurable.forall fun i ↦ Measurable.imp measurable_const (Measurable.and ?_ ?_)
        · exact measurableSet_setOfPred.1
            (measurable_selector_zero (t := {j | i + 1 < alarmCap γ j}) .of_discrete)
        · exact measurableSet_setOfPred.1
            (measurable_selectedBit i (measurableSet_singleton true))
      · -- the event only involves the observations `ω 0, …, ω (n - 1)`
        intro x y hxy
        simp only [mem_Iio] at hxy
        refine propext (forall₂_congr fun i hi ↦ ?_)
        rw [hxy 0 (by omega), hxy i hi]
    have hS := (hp (measurableSet_singleton True)).compl
    rw [preimage_singleton_true] at hS
    convert hS using 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, ← lt_alarm_iff, not_lt]
    exact WithTop.coe_le_coe
  · change ((1 : ℕ) : WithTop ℕ) ≤ (alarm γ ω : WithTop ℕ)
    exact Nat.cast_le.2 (Nat.le_add_left 1 _)

/-- The event that the first observation selects `j` and that bit `j` of the first `n`
observations is `1` is measurable. -/
lemma measurableSet_selector_bits (j n : ℕ) : MeasurableSet
    {ω : ℕ → unitInterval × (ℕ → Bool) | selector (ω 0).1 = j ∧ ∀ i < n, (ω i).2 j = true} := by
  refine measurableSet_setOfPred.2 (Measurable.and ?_
    (Measurable.forall fun i ↦ Measurable.imp measurable_const ?_))
  · exact measurableSet_setOfPred.1 (measurable_selector_zero (measurableSet_singleton j))
  · have hb : Measurable fun ω : ℕ → unitInterval × (ℕ → Bool) ↦ (ω i).2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply i))
    exact measurableSet_setOfPred.1 (hb (measurableSet_singleton true))

/-- [Ram26, proof of Example 4.21]: under the i.i.d. law of `vol ⊗ B`, the first observation
selects `j` and bit `j` of the first `n` observations is `1` with probability `w_j β_j^n`, with
`β_j = B(bit j = 1)`: the uniform coordinate is independent of the bits. -/
lemma infinitePi_selector_bits (B : Measure (ℕ → Bool)) [IsProbabilityMeasure B] (j n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval).prod B)
      {ω | selector (ω 0).1 = j ∧ ∀ i < n, (ω i).2 j = true} =
        weight j * B {z | z j = true} ^ n := by
  have hbit : MeasurableSet {z : ℕ → Bool | z j = true} :=
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hsel : MeasurableSet (selector ⁻¹' {j}) := measurable_selector (measurableSet_singleton j)
  cases n with
  | zero =>
    have : {ω : ℕ → unitInterval × (ℕ → Bool) |
        selector (ω 0).1 = j ∧ ∀ i < 0, (ω i).2 j = true} =
        (Function.eval 0 : (ℕ → unitInterval × (ℕ → Bool)) → unitInterval × (ℕ → Bool)) ⁻¹'
          ((selector ⁻¹' {j}) ×ˢ univ) := by
      ext ω
      simp
    rw [this, (measurePreserving_eval_infinitePi _ 0).measure_preimage
      (hsel.prod .univ).nullMeasurableSet, Measure.prod_prod, measure_univ, mul_one, pow_zero,
      mul_one, weight]
  | succ m =>
    -- a box over the first `m + 1` coordinates
    have : {ω : ℕ → unitInterval × (ℕ → Bool) | selector (ω 0).1 = j ∧
        ∀ i < m + 1, (ω i).2 j = true} = ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).pi
          (fun i ↦ if i = 0 then (selector ⁻¹' {j}) ×ˢ {z | z j = true}
            else univ ×ˢ {z | z j = true}) := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        split_ifs with h
        · subst h
          exact ⟨h1, h2 0 hi⟩
        · exact ⟨trivial, h2 i hi⟩
      · intro h
        have h0 := h 0 (Nat.succ_pos m)
        rw [ite_eq_left rfl] at h0
        refine ⟨h0.1, fun i hi ↦ ?_⟩
        have hi' := h i hi
        split_ifs at hi'
        · exact hi'.2
        · exact hi'.2
    rw [this, Measure.infinitePi_pi _ (fun i _ ↦ by
      split_ifs
      exacts [hsel.prod hbit, MeasurableSet.univ.prod hbit]), Finset.prod_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, Measure.prod_prod, measure_univ, one_mul,
      Finset.prod_const, Finset.card_range]
    rw [weight]
    ring

/-- [Ram26, proof of Example 4.21]: under the i.i.d. law of `vol ⊗ B`, the alarm has not rung at
time `n` with probability `∑_j 1{n < ⌈γ / w_j⌉} w_j β_j^n`, with `β_j = B(bit j = 1)`. -/
lemma infinitePi_lt_alarm (B : Measure (ℕ → Bool)) [IsProbabilityMeasure B] {γ : ℝ}
    (hcap : ∀ j, 1 ≤ alarmCap γ j) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval).prod B)
      {ω | n < alarm γ ω} =
        ∑' j, if n < alarmCap γ j then weight j * B {z | z j = true} ^ n else 0 := by
  -- split according to the selected branch
  have hset : {ω | n < alarm γ ω} = ⋃ j, {ω : ℕ → unitInterval × (ℕ → Bool) |
      n < alarmCap γ j ∧ selector (ω 0).1 = j ∧ ∀ i < n, (ω i).2 j = true} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, lt_alarm_iff]
    constructor
    · intro h
      refine ⟨selector (ω 0).1, ?_, rfl, fun i hi ↦ (h i hi).2⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact hcap _
      · have := (h (n - 1) (by omega)).1
        omega
    · rintro ⟨j, hj, rfl, h⟩ i hi
      exact ⟨by omega, h i hi⟩
  rw [hset, measure_iUnion]
  · refine tsum_congr fun j ↦ ?_
    split_ifs with hj
    · simp only [hj, true_and]
      exact infinitePi_selector_bits B j n
    · simp [hj]
  · intro j j' hjj'
    exact Set.disjoint_left.2 fun ω h1 h2 ↦ hjj' (h1.2.1.symm.trans h2.2.1)
  · intro j
    by_cases hj : n < alarmCap γ j
    · simpa [hj] using measurableSet_selector_bits j n
    · simp [hj]

/-- [Ram26, proof of Example 4.21]: under the i.i.d. law of `vol ⊗ B`, the expected alarm time is
`∑_j w_j ∑_{n < ⌈γ / w_j⌉} β_j^n`, with `β_j = B(bit j = 1)`. -/
lemma lintegral_alarm (B : Measure (ℕ → Bool)) [IsProbabilityMeasure B] {γ : ℝ}
    (hcap : ∀ j, 1 ≤ alarmCap γ j) :
    ∫⁻ ω, ENat.toENNReal ((alarm γ ω : ℕ) : ℕ∞)
        ∂Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval).prod B) =
      ∑' j, weight j * ∑ n ∈ Finset.range (alarmCap γ j), B {z | z j = true} ^ n := by
  rw [lintegral_toENNReal_eq_tsum_measure_lt (f := fun ω ↦ ((alarm γ ω : ℕ) : ℕ∞))
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℕ∞))).comp
      (measurable_alarm γ)).aemeasurable]
  simp only [Nat.cast_lt]
  simp_rw [infinitePi_lt_alarm B hcap]
  rw [tsum_comm]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (alarmCap γ j)) (fun n hn ↦ by simp_all), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.1 hn)

/-- Under a product of laws on the bits, bit `j` is `1` with the probability that its law gives
to `1`. -/
lemma infinitePi_setOf_eq_true (μ : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (j : ℕ) : Measure.infinitePi μ {z | z j = true} = μ j {true} :=
  (measurePreserving_eval_infinitePi μ j).measure_preimage
    (measurableSet_singleton true).nullMeasurableSet

/-- **Average run lengths** [Ram26, Example 4.21]: `γ ≤ 𝔼_{P_k^∞} T_γ < γ + 2` for `γ ≥ 1`. The
branch `J = k` lasts exactly `⌈γ / w_k⌉`, which contributes `w_k ⌈γ / w_k⌉ ∈ [γ, γ + w_k)`, and
every other branch lasts at most a geometric time of mean `2`. -/
lemma lintegral_alarm_lawP (k : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) :
    ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal ((alarm γ ω : ℕ) : ℕ∞)
        ∂Measure.infinitePi (fun _ ↦ lawP k) ∧
      ∫⁻ ω, ENat.toENNReal ((alarm γ ω : ℕ) : ℕ∞) ∂Measure.infinitePi (fun _ ↦ lawP k) <
        ENNReal.ofReal (γ + 2) := by
  have hcap := one_le_alarmCap (by linarith : 0 < γ)
  have hb : ∀ j, Measure.infinitePi (bitLaw k) {z | z j = true} =
      if j = k then 1 else 2⁻¹ := fun j ↦ by
    rw [infinitePi_setOf_eq_true, bitLaw]
    split_ifs <;> simp [fairCoin_apply]
  rw [lawP, lintegral_alarm _ hcap]
  simp_rw [hb]
  set w := (weight k).toReal with hwdef
  have hw : weight k = ENNReal.ofReal w := (ENNReal.ofReal_toReal (weight_ne_top k)).symm
  have hw0 : 0 < w := toReal_weight_pos k
  have hw1 : w ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  -- the branch `J = k` lasts exactly `⌈γ / w_k⌉`
  have hk : weight k *
      ∑ n ∈ Finset.range (alarmCap γ k), (if k = k then (1 : ℝ≥0∞) else 2⁻¹) ^ n =
        ENNReal.ofReal (w * alarmCap γ k) := by
    simp [hw, ENNReal.ofReal_mul hw0.le]
  -- the other branches last at most a geometric time of mean `2`
  have hj : ∀ j ≠ k,
      ∑ n ∈ Finset.range (alarmCap γ j), (if j = k then (1 : ℝ≥0∞) else 2⁻¹) ^ n ≤ 2 :=
    fun j hj ↦ by
      simp only [hj, ite_false]
      exact (sum_le_tsum _).trans ENNReal.tsum_geometric_two.le
  have hcapk : γ ≤ w * alarmCap γ k := by
    have := Nat.le_ceil (γ / w)
    calc γ = w * (γ / w) := by field_simp
      _ ≤ w * alarmCap γ k := by rw [alarmCap, ← hwdef]; gcongr
  have hcapk' : w * alarmCap γ k < γ + w := by
    have := Nat.ceil_lt_add_one (div_nonneg (by linarith) hw0.le) (a := γ / w)
    calc w * alarmCap γ k < w * (γ / w + 1) := by rw [alarmCap, ← hwdef]; gcongr
      _ = γ + w := by field_simp
  constructor
  · calc ENNReal.ofReal γ ≤ ENNReal.ofReal (w * alarmCap γ k) := ENNReal.ofReal_le_ofReal hcapk
      _ = _ := hk.symm
      _ ≤ _ := le_tsum (fun j ↦ weight j *
          ∑ n ∈ Finset.range (alarmCap γ j), (if j = k then (1 : ℝ≥0∞) else 2⁻¹) ^ n) k
  · rw [tsum_eq_add_tsum_ite k, hk]
    have hrest : (∑' j, if j = k then 0 else weight j *
        ∑ n ∈ Finset.range (alarmCap γ j), (if j = k then (1 : ℝ≥0∞) else 2⁻¹) ^ n) ≤
          (1 - weight k) * 2 := by
      calc _ ≤ ∑' j, (if j = k then 0 else weight j) * 2 := tsum_le_tsum fun j ↦ by
              split_ifs with h
              · simp
              · gcongr
                simpa [h] using hj j h
        _ = (∑' j, if j = k then 0 else weight j) * 2 := ENNReal.tsum_mul_right
        _ = (1 - weight k) * 2 := by
              have h1 : (1 : ℝ≥0∞) = weight k + ∑' j, if j = k then 0 else weight j := by
                rw [← tsum_weight]
                convert tsum_eq_add_tsum_ite (f := weight) k
              rw [h1, ENNReal.add_sub_cancel_left (weight_ne_top k)]
    calc _ ≤ ENNReal.ofReal (w * alarmCap γ k) + (1 - weight k) * 2 := by
          gcongr
          convert hrest
      _ = ENNReal.ofReal (w * alarmCap γ k + (1 - w) * 2) := by
          rw [hw, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hw0.le, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
              (by nlinarith)]
      _ < ENNReal.ofReal (γ + 2) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- [Ram26, proof of Example 4.21]: a change at time `ν = 1`: under `Q^∞`, every branch lasts at
most a geometric time of mean `2`, so `𝔼_{Q^∞} T_γ ≤ 2`. -/
lemma lintegral_alarm_lawQ_le {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ ω, ENat.toENNReal ((alarm γ ω : ℕ) : ℕ∞) ∂Measure.infinitePi (fun _ ↦ lawQ) ≤ 2 := by
  rw [lawQ, lintegral_alarm _ (one_le_alarmCap hγ)]
  have hb : ∀ j, Measure.infinitePi (fun _ ↦ fairCoin) {z | z j = true} = 2⁻¹ := fun j ↦ by
    rw [infinitePi_setOf_eq_true]
    simp [fairCoin_apply]
  calc _ ≤ ∑' j, weight j * 2 := tsum_le_tsum fun j ↦ by
          rw [hb]
          gcongr
          exact (sum_le_tsum _).trans ENNReal.tsum_geometric_two.le
    _ = 2 := by rw [ENNReal.tsum_mul_right, tsum_weight, one_mul]

/-- [Ram26, proof of Example 4.21]: a change after `m ≥ 1` observations `x`: the branch `J` is
fixed by `x`, and after the change, the alarm rings at the latest at the first post-change
observation whose bit `J` is `0`, which comes after a geometric time of mean `2` under `Q^∞`. -/
lemma lintegral_alarm_appendSeq_sub_le {γ : ℝ} {m : ℕ} (hm : 0 < m)
    (x : Fin m → unitInterval × (ℕ → Bool)) :
    ∫⁻ y, (ENat.toENNReal ((alarm γ (appendSeq x y) : ℕ) : ℕ∞) - m)
      ∂Measure.infinitePi (fun _ ↦ lawQ) ≤ 2 := by
  set J := selector (x ⟨0, hm⟩).1
  set S : ℕ → Set (ℕ → unitInterval × (ℕ → Bool)) :=
    fun n ↦ ((Finset.range n : Finset ℕ) : Set ℕ).pi fun _ ↦ {x | x.2 J = true}
  have hJ : MeasurableSet {x : unitInterval × (ℕ → Bool) | x.2 J = true} :=
    measurableSet_eq_fun ((measurable_pi_apply J).comp measurable_snd) measurable_const
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hJ
  -- pathwise, the delay is at most the number of `n` such that bit `J` of the first `n`
  -- post-change observations is `1`
  have hpath : ∀ y, ENat.toENNReal ((alarm γ (appendSeq x y) : ℕ) : ℕ∞) - m ≤
      ∑' n, (S n).indicator 1 y := by
    intro y
    rw [ENat.toENNReal_coe, ← ENNReal.natCast_sub]
    have h0 : appendSeq x y 0 = x ⟨0, hm⟩ := by simp [appendSeq, hm]
    calc ((alarm γ (appendSeq x y) - m : ℕ) : ℝ≥0∞) =
          ∑ n ∈ Finset.range (alarm γ (appendSeq x y) - m), 1 := by simp
      _ ≤ ∑ n ∈ Finset.range (alarm γ (appendSeq x y) - m), (S n).indicator 1 y := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn' : n + m < alarm γ (appendSeq x y) := by
          rw [Finset.mem_range] at hn
          omega
        rw [lt_alarm_iff, h0] at hn'
        have hy : y ∈ S n := by
          simp only [S, Set.mem_pi, Finset.coe_range, mem_Iio, mem_ofPred_eq]
          intro i hi
          simpa [appendSeq] using (hn' (m + i) (by omega)).2
        simp [hy]
      _ ≤ _ := sum_le_tsum _
  calc _ ≤ ∫⁻ y, ∑' n, (S n).indicator 1 y ∂Measure.infinitePi (fun _ ↦ lawQ) :=
        lintegral_mono hpath
    _ = ∑' n, Measure.infinitePi (fun _ ↦ lawQ) (S n) := by
        rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hS n)).aemeasurable]
        exact tsum_congr fun n ↦ lintegral_indicator_one (hS n)
    _ = ∑' n, (2⁻¹ : ℝ≥0∞) ^ n := tsum_congr fun n ↦ by
        rw [Measure.infinitePi_pi _ (fun _ _ ↦ hJ), Finset.prod_const, Finset.card_range]
        congr 1
        simpa using lawQ_setOf_forall {J}
    _ = 2 := ENNReal.tsum_geometric_two

/-- **Robust Lorden delay** [Ram26, Example 4.21]: `J_Q(T_γ) ≤ 2`, as the conditional expected
delay after every pre-change history is at most `2`. -/
lemma lordenDelay_alarm_le {γ : ℝ} (hγ : 0 < γ) :
    lordenDelay (range lawP) lawQ (fun ω ↦ ((alarm γ ω : ℕ) : ℕ∞)) ≤ 2 := by
  refine iSup₂_le fun P _ ↦ iSup_le fun m ↦ essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : ∀ y, appendSeq x y = y := fun y ↦ funext fun n ↦ by simp [appendSeq]
    simp only [this, Nat.cast_zero, tsub_zero]
    exact lintegral_alarm_lawQ_le hγ
  · exact lintegral_alarm_appendSeq_sub_le hm x

end OrdinaryARL

/-- **Ordinary ARL does not characterize testability** [Ram26, Example 4.21]: for `Q` the uniform
law times independent fair bits and `P_k` the same law with the `k`-th bit equal to `1`,
`Γ(Q) = 0` against `𝒫 = {P_k}`, and some alarm family has `γ ≤ 𝔼_{P_k^∞} T_γ < γ + 2` for every `k`
and `γ ≥ 1` and `J_Q(T_γ) ≤ 2` [Ram26, (4.32)]. -/
theorem example_4_21 :
    let Q : Measure (unitInterval × (ℕ → Bool)) := (volume : Measure unitInterval).prod
        (Measure.infinitePi fun _ : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)))
    let Pcal : Set (Measure (unitInterval × (ℕ → Bool))) := Set.range fun k : ℕ ↦
      (volume : Measure unitInterval).prod (Measure.infinitePi fun i : ℕ ↦ if i =
          k then Measure.dirac true else ((2 : ℝ≥0∞)⁻¹ •
              (Measure.dirac true + Measure.dirac false)))
    bipolarRate Q Pcal = 0 ∧
    ∃ T : ℝ → (ℕ → unitInterval × (ℕ → Bool)) → WithTop ℕ,
      (∀ γ : ℝ, 1 ≤ γ → IsAlarmTime (T γ)) ∧ ∀ γ : ℝ, 1 ≤ γ →
        (∀ P ∈ Pcal, ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi
            (fun _ : ℕ ↦ P) ∧
          ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) < ENNReal.ofReal
              (γ + 2)) ∧
        lordenDelay Pcal Q (T γ) ≤ 2 := by
  intro Q Pcal
  refine ⟨OrdinaryARL.bipolarRate_lawQ_eq_zero, fun γ ω ↦ ((OrdinaryARL.alarm γ ω : ℕ) : ℕ∞),
    fun γ _ ↦ OrdinaryARL.isAlarmTime_alarm γ,
    fun γ hγ ↦ ⟨?_, OrdinaryARL.lordenDelay_alarm_le (by linarith)⟩⟩
  rintro _ ⟨k, rfl⟩
  exact OrdinaryARL.lintegral_alarm_lawP k hγ

end Ramdas2026Complete
