/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Ramdas2026Complete.ForLMLExplore.EValues.BipolarRate.FamilyBet
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import TauCeti.Probability.Process.Filtration.Comp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Power-one sequential tests from finite-block scores

Observations are i.i.d. on a measurable space `𝓧`, under a null `S₁` of probability measures. A
*score* is a bounded measurable function `h` of `n` observations whose mean under `P ^ n` is
nonpositive for every `P ∈ S₁`. From countably many scores `h m`, of `N m ≥ 1` observations, this
file builds the procedures of [Ram26, proof of Theorem 3.1], which detect every alternative `Q`
under which one of the scores has a positive mean:

* the bets `log (1 + h m / (2 C (k + 1)))`, `k : ℕ`, of a score bounded by `C`, are the logarithms
  of e-variables for the sample nulls, and one of them has a positive mean under `Q ^ N m` as soon
  as `h m` has (`ProbabilityTheory.exists_bets_of_scores`);
* the time mixture of the bets of this countable family (`ProbabilityTheory.familyBet`) is an
  e-process for the i.i.d. null that tends to `∞` under the i.i.d. law of every such `Q`, and the
  first time at which it reaches `α⁻¹` has expectation `O(log (1/α))` under it
  (`ProbabilityTheory.exists_isEProcess_of_scores`);
* the product of the bets of the family on the consecutive blocks `[j², (j + 1)²)` of observations
  is a test supermartingale for the filtration of the observations sampled at the times
  `⌊√k⌋²`, which tend to `∞` with `⌊√k⌋² / k → 1`, and tends to `∞` under the i.i.d. law of every
  such `Q` (`ProbabilityTheory.exists_isTestSupermartingale_sqBlockProd_of_scores`).

Conversely, the rejection events `{τ ≤ n}` of a stopping time `τ` of the observations are events of
the first `n` observations (`MeasureTheory.IsStoppingTime.exists_measurableSet_initSeg_preimage`),
and a level-`α` sequential test of a sampled filtration, read on the original clock, is one of the
original filtration (`ProbabilityTheory.IsLevelStoppingTime.map`).

## Main definitions

* `ProbabilityTheory.sqBlockProd G k ω`: the product of the bets `G (2 j + 1)` on the blocks
  `[j², (j + 1)²)` of observations, `j < ⌊√k⌋`.

## Main statements

* `ProbabilityTheory.exists_bets_of_scores`: bounded block bets from scores.
* `ProbabilityTheory.exists_isEProcess_of_scores`: one e-process detects every alternative that a
  score detects, with logarithmic expected detection times [Ram26, proof of Theorem 3.1,
  (vi) ⇒ (iii), and proof of Corollary 3.2].
* `ProbabilityTheory.isTestSupermartingale_sqBlockProd`,
  `ProbabilityTheory.ae_tendsto_sqBlockProd_top`,
  `ProbabilityTheory.exists_isTestSupermartingale_sqBlockProd_of_scores`: one test supermartingale
  on the reduced clock `⌊√k⌋²` detects every alternative that a score detects [Ram26, proof of
  Theorem 3.1, (vi) ⇒ (viii)].

## Implementation notes

[Ram26] averages, for each bet, the products over the blocks of the `N` offsets, and mixes the
averages; the time mixture of `ProbabilityTheory.timeMixture` does the same job with the products
over the blocks from the first observation only. For the reduced clock, [Ram26] interleaves the
blocks of the bets on the times `∑ i, ⌊k / (2 ^ i N i)⌋ N i`; the product of the bets of the
family on blocks of growing lengths `2 j + 1` is simpler, and Borel–Cantelli replaces the strong
law of large numbers.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory Filter
open TauCeti.Probability (shift shift_iterate_apply measurable_shift_iterate)
open scoped ENNReal Topology

namespace MeasureTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- **Rejection events are finite-block events** [Ram26, proof of Theorem 3.1, (i) ⇒ (iv)]. For a
stopping time `τ` of the filtration `Filtration.piLT` of the observations, the event `{τ ≤ n}` is
the event that the first `n` observations fall in a measurable set `B`. -/
lemma IsStoppingTime.exists_measurableSet_initSeg_preimage {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ) (n : ℕ) :
    ∃ B : Set (Fin n → 𝓧), MeasurableSet B ∧ initSeg n ⁻¹' B = {ω | τ ω ≤ n} := by
  have h := hτ n
  rw [Filtration.piLT_eq_comap_initSeg] at h
  exact MeasurableSpace.measurableSet_comap.1 h

end MeasureTheory

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### Sequential tests on a reduced clock -/

section LevelStoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {α : ℝ≥0∞}

/-- **A sequential test on a reduced clock.** For a monotone time map `t`, a level-`α` sequential
test `κ` of the sampled filtration `ℱ.comp ht`, read on the clock of `ℱ`, is a level-`α`
sequential test of `ℱ`: it rejects on the same event. -/
lemma IsLevelStoppingTime.map {t : ℕ → ℕ} (ht : Monotone t) {κ : Ω → WithTop ℕ}
    (hκ : IsLevelStoppingTime κ (ℱ.comp ht) S α) :
    IsLevelStoppingTime (fun ω ↦ (κ ω).map t) ℱ S α where
  isStoppingTime := hκ.isStoppingTime.map ht
  measure_lt_top_le P hP := by
    have h_eq : {ω | (κ ω).map t < ⊤} = {ω | κ ω < ⊤} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      generalize κ ω = x
      cases x <;> simp
    rw [h_eq]
    exact hκ.measure_lt_top_le P hP

/-- A level-`α` sequential test that does not reject before time `n` is a level-`α` sequential
test. -/
lemma IsLevelStoppingTime.max_natCast {τ : Ω → WithTop ℕ} (hτ : IsLevelStoppingTime τ ℱ S α)
    (n : ℕ) : IsLevelStoppingTime (fun ω ↦ max (τ ω) n) ℱ S α where
  isStoppingTime := hτ.isStoppingTime.max (isStoppingTime_const ℱ n)
  measure_lt_top_le P hP := by
    have h_eq : {ω | max (τ ω) (n : WithTop ℕ) < ⊤} = {ω | τ ω < ⊤} := by
      ext ω
      simp [max_lt_iff, WithTop.natCast_lt_top]
    rw [h_eq]
    exact hτ.measure_lt_top_le P hP

end LevelStoppingTime

/-! ### Bets from bounded scores -/

/-- `log (1 + u) ≥ u - 2 u ^ 2` for `u ≥ -1/2`. -/
lemma sub_two_mul_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2) ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  -- `1 - 1 / (1 + u) = u - u ^ 2 / (1 + u) ≥ u - 2 u ^ 2`
  have heq : 1 - (1 + u)⁻¹ = u - u ^ 2 / (1 + u) := by
    field_simp
    ring
  have hle : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith [sq_nonneg u]
  linarith

section Score

variable {n : ℕ} {h : (Fin n → 𝓧) → ℝ} {C : ℝ}

/-- The ratio `h / (2 C (k + 1))` of a score bounded by `C > 0` is at most `1/2` in absolute
value. -/
private lemma abs_div_le_half (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C) (k : ℕ) (x : Fin n → 𝓧) :
    |h x / (2 * C * (k + 1))| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * C * ((k : ℝ) + 1)),
    div_le_iff₀ (by positivity)]
  have : C ≤ C * (k + 1) :=
    le_mul_of_one_le_right hC.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  linarith [hhC x]

/-- The bet `log (1 + h / (2 C (k + 1)))` of a score bounded by `C > 0` is at most `log 2` in
absolute value. -/
private lemma abs_log_one_add_div_le (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C) (k : ℕ)
    (x : Fin n → 𝓧) : |Real.log (1 + h x / (2 * C * (k + 1)))| ≤ Real.log 2 := by
  have hu := abs_le.1 (abs_div_le_half hC hhC k x)
  refine abs_le.2 ⟨?_, Real.log_le_log (by linarith) (by linarith)⟩
  rw [← Real.log_inv, ← one_div]
  exact Real.log_le_log (by norm_num) (by linarith)

/-- The bet `1 + h / (2 C (k + 1))` of a score `h` bounded by `C > 0`, with nonpositive means under
the null, is an e-variable for the `n`-sample null. -/
private lemma isEVar_exp_log_one_add_div (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hh : Measurable h) (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C)
    (hnull : ∀ P ∈ S₁, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0) (k : ℕ) :
    IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (1 + h x / (2 * C * (k + 1))))))
      (sampleNull S₁ n) where
  measurable := by fun_prop
  lintegral_le_one := forall_mem_sampleNull.2 fun P hP ↦ by
    have := hS₁ P hP
    have hpos (x : Fin n → 𝓧) : 0 < 1 + h x / (2 * C * (k + 1)) := by
      linarith [(abs_le.1 (abs_div_le_half hC hhC k x)).1]
    simp_rw [Real.exp_log (hpos _)]
    have hint : Integrable (fun x ↦ 1 + h x / (2 * C * (k + 1)))
        (Measure.pi fun _ : Fin n ↦ P) :=
      Integrable.of_bound (by fun_prop) (1 + 1 / 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by
          rw [abs_one]
          linarith [abs_div_le_half hC hhC k x]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (hpos x).le),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hhint : Integrable h (Measure.pi fun _ : Fin n ↦ P) :=
      Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x ↦ hhC x)
    rw [integral_add (integrable_const _) (hhint.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
    have : (∫ x, h x ∂Measure.pi fun _ : Fin n ↦ P) / (2 * C * (k + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hnull P hP) (by positivity)
    linarith

/-- **A bet with a positive drift** [Ram26, proof of Theorem 3.1, (vi) ⇒ (iii)]. If a score `h`
bounded by `C > 0` has a positive mean under `Q ^ n`, so has the bet `log (1 + h / (2 C (k + 1)))`
for some `k`, from `log (1 + u) ≥ u - 2 u ^ 2` for `|u| ≤ 1/2`. -/
private lemma exists_integral_log_one_add_div_pos (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hh : Measurable h) (hC : 0 < C) (hhC : ∀ x, |h x| ≤ C)
    (hpos : 0 < ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)) :
    ∃ k : ℕ, 0 < ∫ x, Real.log (1 + h x / (2 * C * (k + 1)))
      ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  set μ := ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / μ)
  refine ⟨k, ?_⟩
  set c := 2 * C * ((k : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hhint : Integrable h (Measure.pi fun _ : Fin n ↦ Q) :=
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x ↦ hhC x)
  -- pointwise, `log (1 + h / c) ≥ h / c - 2 C ^ 2 / c ^ 2`
  have hpt (x : Fin n → 𝓧) : h x / c - 2 * (C / c) ^ 2 ≤ Real.log (1 + h x / c) := by
    have hu := abs_le.1 (abs_div_le_half hC hhC k x)
    refine le_trans ?_ (sub_two_mul_sq_le_log_one_add hu.1)
    have : (h x / c) ^ 2 ≤ (C / c) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_right (sq_le_sq' (abs_le.1 (hhC x)).1 (abs_le.1 (hhC x)).2)
        (by positivity)
    linarith
  have hlint : Integrable (fun x ↦ Real.log (1 + h x / c)) (Measure.pi fun _ : Fin n ↦ Q) :=
    Integrable.of_bound
      (Real.measurable_log.comp (measurable_const.add (hh.div_const c))).aestronglyMeasurable
      (Real.log 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_log_one_add_div_le hC hhC k x)
  refine lt_of_lt_of_le ?_ (integral_mono (f := fun x ↦ h x / c - 2 * (C / c) ^ 2)
    ((hhint.div_const c).sub (integrable_const _)) hlint hpt)
  rw [integral_sub (hhint.div_const c) (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_div]
  -- `μ / c - 2 C ^ 2 / c ^ 2 = (μ - C / (k + 1)) / c > 0`
  have hCk : C / ((k : ℝ) + 1) < μ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hk
    nlinarith
  have heq : μ / c - 2 * (C / c) ^ 2 = (μ - C / ((k : ℝ) + 1)) / c := by
    simp only [c]
    field_simp
  rw [heq]
  exact div_pos (by linarith) hc

end Score

/-- **Bounded block bets from scores** [Ram26, proof of Theorem 3.1, (vi) ⇒ (iii)]. Let `h m` be
measurable bounded functions of `N m` observations with nonpositive means under `P ^ N m` for every
`P` of a null `S₁` of probability measures. There is a countable family of measurable functions
`g i` of `len i` observations, each `len i` one of the `N m`, bounded by `log 2`, with `exp (g i)`
an e-variable for the `len i`-sample null, such that for every probability measure `Q` and every
`m` with `0 < ∫ h m ∂Q ^ N m`, some `g i` on `len i = N m` observations has a positive mean under
`Q ^ len i`. The bets are `log (1 + h m / (2 C (k + 1)))`, for a bound `C` of `h m` and `k : ℕ`. -/
lemma exists_bets_of_scores (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {N : ℕ → ℕ}
    {h : (m : ℕ) → (Fin (N m) → 𝓧) → ℝ} (hh : ∀ m, Measurable (h m))
    (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ P) ≤ 0) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ),
      (∀ i, ∃ m, len i = N m) ∧ (∀ i, Measurable (g i)) ∧ (∀ i x, |g i x| ≤ Real.log 2) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull S₁ (len i))) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (m : ℕ),
        0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ Q) →
          ∃ i, len i = N m ∧ 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q) := by
  choose C hC using hb
  set C' : ℕ → ℝ := fun m ↦ max (C m) 1
  have hC'pos (m : ℕ) : 0 < C' m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC' (m : ℕ) (x : Fin (N m) → 𝓧) : |h m x| ≤ C' m := (hC m x).trans (le_max_left _ _)
  refine ⟨fun i ↦ N (Nat.unpair i).1, fun i x ↦ Real.log (1 + h (Nat.unpair i).1 x /
      (2 * C' (Nat.unpair i).1 * ((Nat.unpair i).2 + 1))), fun i ↦ ⟨_, rfl⟩,
    fun i ↦ by have := hh (Nat.unpair i).1; fun_prop,
    fun i x ↦ abs_log_one_add_div_le (hC'pos _) (hC' _) _ x,
    fun i ↦ isEVar_exp_log_one_add_div hS₁ (hh _) (hC'pos _) (hC' _) (hnull _) _, ?_⟩
  intro Q _ m hm
  obtain ⟨k, hk⟩ := exists_integral_log_one_add_div_pos Q (hh m) (hC'pos m) (hC' m) hm
  refine ⟨Nat.pair m k, by simp, ?_⟩
  have key : ∀ p : ℕ × ℕ, p = (m, k) → 0 < ∫ x, Real.log (1 + h p.1 x /
      (2 * C' p.1 * (p.2 + 1))) ∂Measure.pi (fun _ : Fin (N p.1) ↦ Q) := by
    rintro p rfl
    exact hk
  exact key _ (Nat.unpair_pair m k)

/-! ### One e-process from scores -/

/-- **One e-process from countably many scores** [Ram26, proof of Theorem 3.1, (vi) ⇒ (iii), and
proof of Corollary 3.2]. Let `h m` be measurable bounded functions of `N m ≥ 1` observations with
nonpositive means under `P ^ N m` for every `P` of a null `S₁` of probability measures. There is
one e-process `E` for the i.i.d. null, in the filtration `Filtration.piLT` of the observations,
such that for every probability measure `Q` under which some `h m` has a positive mean:

* `E n → ∞` almost surely under the i.i.d. law of `Q`;
* for some constants `A, B`, the first time at which `E` reaches `α⁻¹` has expectation at most
  `A + B log (1/α)` under the i.i.d. law of `Q`, for every `α ∈ (0, 1]`. -/
lemma exists_isEProcess_of_scores (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {N : ℕ → ℕ}
    (hN : ∀ m, 1 ≤ N m) {h : (m : ℕ) → (Fin (N m) → 𝓧) → ℝ} (hh : ∀ m, Measurable (h m))
    (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ P) ≤ 0) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ Q)) →
          (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n ↦ E n ω) atTop (𝓝 ∞)) ∧
          ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α ≤ 1 →
            ∫⁻ ω, ENat.toENNReal (hittingAfter E (Set.Ici (ENNReal.ofReal α)⁻¹) 0 ω)
                ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
              ENNReal.ofReal (A + B * Real.log (1 / α)) := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ := exists_bets_of_scores hS₁ hh hb hnull
  refine ⟨timeMixture (familyBet len g), isEProcess_timeMixture_familyBet hS₁ hge,
    fun Q _ ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨i, hi, hipos⟩ := hgpos Q m hm
  have hlen1 : 1 ≤ len i := hi ▸ hN m
  have hint : Integrable (g i) (Measure.pi fun _ : Fin (len i) ↦ Q) :=
    Integrable.of_bound (hgm i).aestronglyMeasurable (Real.log 2) (ae_of_all _ fun x ↦ hgb i x)
  exact ⟨ae_tendsto_timeMixture_familyBet_top Q hlen1 hint hipos,
    exists_lintegral_hittingAfter_timeMixture_familyBet_le Q hlen1 (hgm i)
      (fun x ↦ (le_abs_self _).trans (hgb i x)) hipos⟩

/-! ### One test supermartingale on a reduced clock -/

/-- The reduced clock `k ↦ ⌊√k⌋²` is monotone. -/
lemma monotone_sqrt_sq : Monotone fun k : ℕ ↦ Nat.sqrt k ^ 2 :=
  fun _ _ hab ↦ Nat.pow_le_pow_left (Nat.sqrt_le_sqrt hab) 2

/-- The reduced clock `⌊√k⌋²` is at most `k`. -/
lemma sqrt_sq_le (k : ℕ) : Nat.sqrt k ^ 2 ≤ k := Nat.sqrt_le' k

/-- The reduced clock `⌊√k⌋²` has `⌊√k⌋² / k → 1`. -/
lemma tendsto_sqrt_sq_div :
    Tendsto (fun k : ℕ ↦ ((Nat.sqrt k ^ 2 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun k hk ↦ Nat.le_sqrt'.2 hk⟩
  have hlow : Tendsto (fun k : ℕ ↦ ((Nat.sqrt k : ℝ) / (Nat.sqrt k + 1)) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hsqrt).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hlt : (k : ℝ) < ((Nat.sqrt k : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' k
    rw [div_pow, div_le_div_iff₀ (by positivity) hk']
    push_cast
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast sqrt_sq_le k

/-- The product of the bets `G (2 j + 1)` on the consecutive blocks `[j², (j + 1)²)` of
observations, of lengths `2 j + 1`, over the blocks `j < ⌊√k⌋`: a function of the first `⌊√k⌋²`
observations. -/
noncomputable def sqBlockProd (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (k : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range (Nat.sqrt k), G (2 * j + 1) (initSeg (2 * j + 1) ((shift 𝓧)^[j ^ 2] ω))

variable {G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞}

/-- The product of the bets on no block is `1`. -/
@[simp]
lemma sqBlockProd_zero (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (ω : ℕ → 𝓧) :
    sqBlockProd G 0 ω = 1 := by
  simp [sqBlockProd]

/-- The product of the bets is measurable if the bets are. -/
lemma measurable_sqBlockProd (hG : ∀ n, Measurable (G n)) (k : ℕ) :
    Measurable (sqBlockProd G k) :=
  Finset.measurable_prod _ fun _ _ ↦
    (hG _).comp ((measurable_initSeg _).comp (measurable_shift_iterate _))

/-- The product of the bets over the blocks `j < ⌊√k⌋` only depends on the first `⌊√k⌋²`
observations. -/
lemma dependsOn_sqBlockProd (G : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞) (k : ℕ) :
    DependsOn (sqBlockProd G k) (Set.Iio (Nat.sqrt k ^ 2)) := by
  intro ω ω' hωω'
  refine Finset.prod_congr rfl fun j hj ↦ congrArg _ ?_
  funext l
  simp only [initSeg_apply, shift_iterate_apply]
  refine hωω' _ ?_
  have hj' : j + 1 ≤ Nat.sqrt k := Finset.mem_range.1 hj
  have h1 : (j + 1) ^ 2 ≤ Nat.sqrt k ^ 2 := Nat.pow_le_pow_left hj' 2
  have h2 : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  have hl := l.isLt
  simp only [Set.mem_Iio]
  omega

/-- The product of the bets is adapted to the filtration of the observations sampled at the
reduced clock `⌊√k⌋²`. -/
lemma adapted_sqBlockProd (hG : ∀ n, Measurable (G n)) :
    Adapted ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp monotone_sqrt_sq) (sqBlockProd G) :=
  fun k ↦ (Filtration.measurable_comp_iff _ _ k).2
    (Filtration.measurable_piLT_of_dependsOn (measurable_sqBlockProd hG k)
      (dependsOn_sqBlockProd G k))

/-- From `k` to `k + 1`, the product of the bets gains the factor of the block `⌊√k⌋` when
`⌊√(k + 1)⌋ = ⌊√k⌋ + 1`, and is unchanged otherwise. -/
private lemma sqBlockProd_succ (k : ℕ) (ω : ℕ → 𝓧) :
    sqBlockProd G (k + 1) ω = sqBlockProd G k ω *
      if Nat.sqrt (k + 1) = Nat.sqrt k + 1 then G (2 * Nat.sqrt k + 1)
        (initSeg (2 * Nat.sqrt k + 1) ((shift 𝓧)^[Nat.sqrt k ^ 2] ω)) else 1 := by
  have hle : Nat.sqrt (k + 1) ≤ Nat.sqrt k + 1 := Nat.sqrt_succ_le_succ_sqrt k
  have hge : Nat.sqrt k ≤ Nat.sqrt (k + 1) := Nat.sqrt_le_sqrt (Nat.le_succ k)
  split_ifs with h
  · rw [sqBlockProd, sqBlockProd, h, Finset.prod_range_succ]
  · have h' : Nat.sqrt (k + 1) = Nat.sqrt k := by omega
    rw [sqBlockProd, sqBlockProd, h', mul_one]

/-- **The product of the bets on the blocks `[j², (j + 1)²)` is a test supermartingale** [Ram26,
proof of Theorem 3.1, (vi) ⇒ (viii)]. If each `G n` is an e-variable for the `n`-sample null of a
null `S₁` of probability measures, the product of the bets `G (2 j + 1)` on the blocks
`[j², (j + 1)²)`, `j < ⌊√k⌋`, is a test supermartingale for the i.i.d. null and the filtration of
the observations sampled at the reduced clock `⌊√k⌋²`: the block `⌊√k⌋` is independent of the first
`⌊√k⌋²` observations. -/
lemma isTestSupermartingale_sqBlockProd (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hG : ∀ n, IsEVar (G n) (sampleNull S₁ n)) :
    IsTestSupermartingale (sqBlockProd G)
      ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp monotone_sqrt_sq) (iidNull S₁) where
  adapted := adapted_sqBlockProd fun n ↦ (hG n).measurable
  setLIntegral_succ_le := forall_mem_iidNull.2 fun P hP k s hs ↦ by
    have := hS₁ P hP
    simp_rw [sqBlockProd_succ k]
    split_ifs with hk
    swap
    · simp
    set J := Nat.sqrt k
    set F : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ G (2 * J + 1) (initSeg (2 * J + 1) ω)
    have hF : Measurable F := (hG _).measurable.comp (measurable_initSeg _)
    have hs' : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (J ^ 2)] s :=
      (Filtration.measurableSet_comp_iff _ _ k).1 hs
    have hSk : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (J ^ 2)] (sqBlockProd G k) :=
      (Filtration.measurable_comp_iff _ _ k).1 (adapted_sqBlockProd (fun n ↦ (hG n).measurable) k)
    have hind : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (J ^ 2)]
        (s.indicator (sqBlockProd G k)) := hSk.indicator hs'
    have hsm : MeasurableSet s := Filtration.le _ _ _ hs'
    calc ∫⁻ ω in s, sqBlockProd G k ω * F ((shift 𝓧)^[J ^ 2] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ P)
    _ = ∫⁻ ω, s.indicator (sqBlockProd G k) ω * F ((shift 𝓧)^[J ^ 2] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
      rw [← lintegral_indicator hsm]
      congr 1
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    _ = (∫⁻ ω, s.indicator (sqBlockProd G k) ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) *
        ∫⁻ ω, F ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) :=
      lintegral_mul_comp_shift_iterate P (hind.mono (Filtration.le _ _) le_rfl)
        hind.dependsOn_of_piLT hF
    _ ≤ (∫⁻ ω, s.indicator (sqBlockProd G k) ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) * 1 := by
      gcongr
      rw [(measurePreserving_initSeg P (2 * J + 1)).lintegral_comp (hG _).measurable]
      exact (hG _).lintegral_le_one (pi_mem_sampleNull hP)
    _ = ∫⁻ ω in s, sqBlockProd G k ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
      rw [mul_one, lintegral_indicator hsm]
  lintegral_zero_le := forall_mem_iidNull.2 fun P hP ↦ by
    have := hS₁ P hP
    simp

/-- A product of factors in `ℝ≥0∞` that are all nonzero and eventually at least `2` tends to `∞`. -/
lemma _root_.ENNReal.tendsto_prod_range_top {a : ℕ → ℝ≥0∞} (ha : ∀ j, a j ≠ 0)
    (h2 : ∀ᶠ j in atTop, 2 ≤ a j) :
    Tendsto (fun J ↦ ∏ j ∈ Finset.range J, a j) atTop (𝓝 ∞) := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 h2
  set c := ∏ j ∈ Finset.range j₀, a j
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ ha j
  have hlim : Tendsto (fun J ↦ c * 2 ^ (J - j₀)) atTop (𝓝 ∞) := by
    have h := ENNReal.Tendsto.const_mul (a := c)
      ((ENNReal.tendsto_pow_atTop_nhds_top_iff.2 ENNReal.one_lt_two).comp
        (tendsto_sub_atTop_nat j₀))
      (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hc] at h
  refine tendsto_nhds_top_mono hlim ?_
  filter_upwards [eventually_ge_atTop j₀] with J hJ
  rw [← Finset.prod_range_mul_prod_Ico a hJ]
  gcongr
  calc (2 : ℝ≥0∞) ^ (J - j₀) = ∏ _j ∈ Finset.Ico j₀ J, (2 : ℝ≥0∞) := by
        rw [Finset.prod_const, Nat.card_Ico]
  _ ≤ ∏ j ∈ Finset.Ico j₀ J, a j :=
        Finset.prod_le_prod fun j hj ↦ hj₀ j (Finset.mem_Ico.1 hj).1

/-- **The product of the bets tends to `∞`** [Ram26, proof of Theorem 3.1, (vi) ⇒ (viii)]. Let
`G n` be positive measurable bets of `n` observations such that, under the i.i.d. law of `Q`, the
probabilities that the bet at the first `n` observations is below `2` have a finite sum over `n`.
Then almost surely the product of the bets on the blocks `[j², (j + 1)²)` tends to `∞`: by
Borel–Cantelli, the bets on all but finitely many blocks are at least `2`. -/
lemma ae_tendsto_sqBlockProd_top (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hG : ∀ n, Measurable (G n)) (hG0 : ∀ n x, G n x ≠ 0)
    (hsum : ∑' n : ℕ, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | G n (initSeg n ω) < 2} ≠ ∞) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun k ↦ sqBlockProd G k ω) atTop (𝓝 ∞) := by
  set s : ℕ → Set (ℕ → 𝓧) := fun j ↦
    {ω | G (2 * j + 1) (initSeg (2 * j + 1) ((shift 𝓧)^[j ^ 2] ω)) < 2}
  have hs (j : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ Q) (s j) =
      Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | G (2 * j + 1) (initSeg (2 * j + 1) ω) < 2} :=
    (measurePreserving_shift_iterate Q (j ^ 2)).measure_preimage
      (measurableSet_lt ((hG _).comp (measurable_initSeg _)) measurable_const).nullMeasurableSet
  have hsum' : ∑' j, Measure.infinitePi (fun _ : ℕ ↦ Q) (s j) ≠ ∞ := by
    simp_rw [hs]
    refine ne_top_of_le_ne_top hsum ?_
    exact tsum_comp_le_tsum_of_injective (f := fun j ↦ 2 * j + 1)
      (fun a b hab ↦ by simp only at hab; omega)
      (fun n ↦ Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | G n (initSeg n ω) < 2})
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun k hk ↦ Nat.le_sqrt'.2 hk⟩
  filter_upwards [ae_eventually_notMem hsum'] with ω hω
  refine (ENNReal.tendsto_prod_range_top (fun j ↦ hG0 _ _) ?_).comp hsqrt
  filter_upwards [hω] with j hj
  simpa [s] using hj

/-- **One test supermartingale on a reduced clock from countably many scores** [Ram26, proof of
Theorem 3.1, (vi) ⇒ (viii)]. Let `h m` be measurable bounded functions of `N m ≥ 1` observations
with nonpositive means under `P ^ N m` for every `P` of a null `S₁` of probability measures. There
is a process `S`, equal to `1` at time `0`, that is a test supermartingale for the i.i.d. null and
the filtration of the observations sampled at the reduced clock `⌊√k⌋²`, and that tends to `∞`
almost surely under the i.i.d. law of every probability measure `Q` under which some `h m` has a
positive mean. -/
lemma exists_isTestSupermartingale_sqBlockProd_of_scores
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m)
    {h : (m : ℕ) → (Fin (N m) → 𝓧) → ℝ} (hh : ∀ m, Measurable (h m))
    (hb : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ S₁, ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ P) ≤ 0) :
    ∃ S : ℕ → (ℕ → 𝓧) → ℝ≥0∞,
      IsTestSupermartingale S ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp monotone_sqrt_sq)
        (iidNull S₁) ∧ (∀ ω, S 0 ω = 1) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∃ m, 0 < ∫ x, h m x ∂Measure.pi (fun _ : Fin (N m) ↦ Q)) →
          ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun k ↦ S k ω) atTop (𝓝 ∞) := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ := exists_bets_of_scores hS₁ hh hb hnull
  refine ⟨sqBlockProd (familyBet len g),
    isTestSupermartingale_sqBlockProd hS₁ (isEVar_familyBet hS₁ hge), sqBlockProd_zero _,
    fun Q _ ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨i, hi, hipos⟩ := hgpos Q m hm
  exact ae_tendsto_sqBlockProd_top Q (measurable_familyBet fun i ↦ (hge i).measurable)
    (fun n x ↦ (familyBet_pos n x).ne')
    (tsum_measure_familyBet_lt_two_ne_top Q (hi ▸ hN m) (hgm i) (hgb i) hipos)

end ProbabilityTheory
