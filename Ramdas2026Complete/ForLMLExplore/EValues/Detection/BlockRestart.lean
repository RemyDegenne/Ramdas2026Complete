/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.ForLMLExplore.EValues.Detection.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.Probability.ProductMeasure.Blocks
public import LMLExplore.Probability.Process.Filtration
import LMLExplore.Probability.ProductMeasure

/-!
# The restarted block-bet e-detector

Observations are i.i.d. on a measurable space `𝓧`, under a null `S₁` of probability measures. A
*block bet* is an e-variable `V` for the null `sampleNull S₁ N` of `N` observations. Restarted
after the first `j` observations, the products of `V` over the consecutive blocks of `N`
observations, read only at the ends `j + q N` of the blocks and set to `0` at the other times,
form an e-process from time `j` (`ProbabilityTheory.restartBlockProd`): the block grid is a
supermartingale, and a stopping time of the observations stops it on the grid or kills it. The
Shiryaev–Roberts process of countable mixtures of such restarted products is an e-detector
(`ProbabilityTheory.blockRestartDetector`), and it is at least the weighted product of any one bet
over the blocks after any change time [Ram26, proof of Theorem 4.6].

## Main definitions

* `ProbabilityTheory.restartBlockProd N V j t ω`: the product of `V` over the blocks of `N`
  observations after the first `j`, at the times `t = j + q N`, `q ≥ 1`, and `0` otherwise.
* `ProbabilityTheory.blockRestartDetector len V w`: the Shiryaev–Roberts process of the mixtures
  `∑' i, w i * restartBlockProd (len i) (V i) j`.

## Main statements

* `ProbabilityTheory.setLIntegral_stoppedValue_restartBlockProd_le`: the value of the restarted
  product at a stopping time is a conditional e-variable given the first `j` observations.
* `ProbabilityTheory.isEProcessFrom_tsum_restartBlockProd`: the mixtures are e-processes from
  time `j`.
* `ProbabilityTheory.isEDetector_blockRestartDetector`: the restarted block-bet e-detector
  [Ram26, proof of Theorem 4.6].
* `ProbabilityTheory.le_blockRestartDetector`: it dominates each weighted product of bets after
  each change time.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory Filter Set
open TauCeti.Probability (shift shift_iterate_apply measurable_shift_iterate)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### The restarted block product -/

/-- **The sparse restarted block product** [Ram26, proof of Theorem 4.6]: at the times
`t = j + q N`, `q ≥ 1`, the product of the bet `V` over the first `q` blocks of `N` observations
after the first `j`, and `0` at the other times. -/
noncomputable def restartBlockProd (N : ℕ) (V : (Fin N → 𝓧) → ℝ≥0∞) (j t : ℕ) (ω : ℕ → 𝓧) :
    ℝ≥0∞ :=
  if j < t ∧ N ∣ t - j then seqBlockProd N V ((t - j) / N) ((shift 𝓧)^[j] ω) else 0

variable {N : ℕ} {V : (Fin N → 𝓧) → ℝ≥0∞}

/-- At the end `j + q N` of the block `q ≥ 1`, the restarted product is the product over the
first `q` blocks after the first `j` observations. -/
lemma restartBlockProd_add_mul (hN : N ≠ 0) (V : (Fin N → 𝓧) → ℝ≥0∞) (j : ℕ) {q : ℕ}
    (hq : q ≠ 0) (ω : ℕ → 𝓧) :
    restartBlockProd N V j (j + q * N) ω = seqBlockProd N V q ((shift 𝓧)^[j] ω) := by
  have hpos : 0 < q * N := Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hN)
  rw [restartBlockProd, ite_eq_left ⟨by omega, by simp⟩, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel q (Nat.pos_of_ne_zero hN)]

/-- The restarted product at time `t` is a function of the first `t` observations. -/
lemma dependsOn_restartBlockProd (N : ℕ) (V : (Fin N → 𝓧) → ℝ≥0∞) (j t : ℕ) :
    DependsOn (restartBlockProd N V j t) (Iio t) := by
  unfold restartBlockProd
  split_ifs with h
  · -- the product over `(t - j) / N` blocks after `j` reads the observations before `t`
    have ht : j + (t - j) / N * N = t := by
      rw [Nat.div_mul_cancel h.2]
      omega
    have hdep := dependsOn_comp_shift_iterate (dependsOn_seqBlockProd V ((t - j) / N)) j
    rw [ht] at hdep
    exact hdep
  · exact (dependsOn_const 0).mono (empty_subset _)

/-- The restarted product of a measurable bet is measurable. -/
lemma measurable_restartBlockProd (hV : Measurable V) (j t : ℕ) :
    Measurable (restartBlockProd N V j t) := by
  unfold restartBlockProd
  split_ifs
  · exact (measurable_seqBlockProd hV _).comp (measurable_shift_iterate j)
  · exact measurable_const

/-- The restarted product of a measurable bet is adapted to the filtration of the
observations. -/
lemma adapted_restartBlockProd (hV : Measurable V) (j : ℕ) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (restartBlockProd N V j) := fun t ↦
  Filtration.measurable_piLT_of_dependsOn (measurable_restartBlockProd hV j t)
    (dependsOn_restartBlockProd N V j t)

/-- The product over `q + 1` blocks after the first `j` observations is the product over the
first `q` blocks times the bet on the block that starts at `j + q N`. -/
lemma seqBlockProd_shift_iterate_succ (V : (Fin N → 𝓧) → ℝ≥0∞) (j q : ℕ) (ω : ℕ → 𝓧) :
    seqBlockProd N V (q + 1) ((shift 𝓧)^[j] ω) =
      seqBlockProd N V q ((shift 𝓧)^[j] ω) * V (initSeg N ((shift 𝓧)^[j + q * N] ω)) := by
  rw [seqBlockProd_succ, seqBlock_eq_initSeg_shift_iterate, ← Function.iterate_add_apply,
    Nat.add_comm (q * N) j]

/-- **One step of the block grid** [Ram26, proof of Theorem 4.6]. Under the i.i.d. law of `P`,
if `V` has `P ^ N`-expectation at most `1`, the product over `q + 1` blocks after `j` has, on
every event of the first `j + q N` observations, an integral at most that of the product over `q`
blocks: the block that starts at `j + q N` is independent of the first `j + q N`
observations. -/
lemma setLIntegral_seqBlockProd_shift_iterate_succ_le (P : Measure 𝓧) [IsProbabilityMeasure P]
    (hV : Measurable V) (hV1 : ∫⁻ x, V x ∂Measure.pi (fun _ : Fin N ↦ P) ≤ 1) (j q : ℕ)
    {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (j + q * N)] A) :
    ∫⁻ ω in A, seqBlockProd N V (q + 1) ((shift 𝓧)^[j] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      ∫⁻ ω in A, seqBlockProd N V q ((shift 𝓧)^[j] ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  set F : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ seqBlockProd N V q ((shift 𝓧)^[j] ω)
  have hF : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (j + q * N)] F :=
    Filtration.measurable_piLT_of_dependsOn
      ((measurable_seqBlockProd hV q).comp (measurable_shift_iterate j))
      (dependsOn_comp_shift_iterate (dependsOn_seqBlockProd V q) j)
  have hind : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (j + q * N)] (A.indicator F) :=
    hF.indicator hA
  have hAm : MeasurableSet A := Filtration.le _ _ _ hA
  simp_rw [seqBlockProd_shift_iterate_succ]
  calc ∫⁻ ω in A, F ω * V (initSeg N ((shift 𝓧)^[j + q * N] ω)) ∂μ
      = ∫⁻ ω, A.indicator F ω * (fun ω ↦ V (initSeg N ω)) ((shift 𝓧)^[j + q * N] ω) ∂μ := by
        rw [← lintegral_indicator hAm]
        congr 1
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω]
    _ = (∫⁻ ω, A.indicator F ω ∂μ) * ∫⁻ ω, V (initSeg N ω) ∂μ :=
        lintegral_mul_comp_shift_iterate P (hind.mono (Filtration.le _ _) le_rfl)
          hind.dependsOn_of_piLT (hV.comp (measurable_initSeg N))
    _ ≤ (∫⁻ ω, A.indicator F ω ∂μ) * 1 := by
        gcongr
        rw [(measurePreserving_initSeg P N).lintegral_comp hV]
        exact hV1
    _ = ∫⁻ ω in A, F ω ∂μ := by rw [mul_one, lintegral_indicator hAm]

/-- At a finite time `t`, the restarted product is the sum over the blocks `q` of the product over
`q + 1` blocks on the event `t = j + (q + 1) N`. -/
lemma restartBlockProd_eq_tsum (hN : N ≠ 0) (V : (Fin N → 𝓧) → ℝ≥0∞) (j t : ℕ)
    (ω : ℕ → 𝓧) :
    restartBlockProd N V j t ω = ∑' q : ℕ, if t = j + (q + 1) * N then
      seqBlockProd N V (q + 1) ((shift 𝓧)^[j] ω) else 0 := by
  by_cases h : j < t ∧ N ∣ t - j
  · -- `t` is the end of the block `q₀ = (t - j) / N - 1`
    obtain ⟨r, hr⟩ := h.2
    have hr0 : r ≠ 0 := by
      rintro rfl
      omega
    have ht : t = j + (r - 1 + 1) * N := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), Nat.mul_comm, ← hr]
      omega
    rw [tsum_eq_single (r - 1) fun q hq ↦ ite_eq_right fun hq' ↦ hq ?_, ite_eq_left ht, ht,
      restartBlockProd_add_mul hN V j (Nat.succ_ne_zero _)]
    -- the end of the block determines the block
    rw [ht] at hq'
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) (Nat.add_left_cancel hq')
    omega
  · -- `t` is the end of no block
    rw [restartBlockProd, ite_eq_right h]
    refine (tsum_eq_zero_iff.2 fun q ↦ ite_eq_right fun hq ↦ h ⟨?_, ?_⟩).symm
    · have : 0 < (q + 1) * N := Nat.mul_pos (Nat.succ_pos q) (Nat.pos_of_ne_zero hN)
      omega
    · exact ⟨q + 1, by rw [hq, Nat.mul_comm]; omega⟩

/-- **The restarted product is an e-process from time `j`** [Ram26, proof of Theorem 4.6, (4.13)].
Under the i.i.d. law of `P`, if `V` has `P ^ N`-expectation at most `1`, the value of the
restarted product at a stopping time `τ` that is finite everywhere has integral at most `P^∞ s`
over every event `s` of the first `j` observations. The products over the blocks after `j` form a
supermartingale on the block grid, and `τ` stops it at the end of a block or kills it: by
induction on `K`, the integrals over the events `{τ = j + (q + 1) N}`, `q < K`, of the products
plus the integral over `{τ > j + K N}` of the product over `K` blocks are at most `P^∞ s`. -/
lemma setLIntegral_stoppedValue_restartBlockProd_le (P : Measure 𝓧) [IsProbabilityMeasure P]
    (hV : Measurable V) (hV1 : ∫⁻ x, V x ∂Measure.pi (fun _ : Fin N ↦ P) ≤ 1) (j : ℕ)
    {τ : (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) τ)
    (hτ_top : ∀ ω, τ ω ≠ ⊤) {s : Set (ℕ → 𝓧)}
    (hs : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) j] s) :
    ∫⁻ ω in s, stoppedValue (restartBlockProd N V j) τ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      Measure.infinitePi (fun _ : ℕ ↦ P) s := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hsm : MeasurableSet s := Filtration.le _ _ _ hs
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- with blocks of no observation, the restarted product vanishes
    have h0 (ω : ℕ → 𝓧) : stoppedValue (restartBlockProd 0 V j) τ ω = 0 := by
      rw [stoppedValue, restartBlockProd, ite_eq_right]
      rintro ⟨h1, h2⟩
      rw [Nat.zero_dvd] at h2
      omega
    simp [h0]
  set F : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun q ω ↦ seqBlockProd N V q ((shift 𝓧)^[j] ω)
  -- the events on which `τ` stops at the end of the block `q`, and survives the block `q`
  set E : ℕ → Set (ℕ → 𝓧) := fun q ↦ {ω | τ ω = ((j + (q + 1) * N : ℕ) : WithTop ℕ)}
  set R : ℕ → Set (ℕ → 𝓧) := fun q ↦ s ∩ {ω | ((j + q * N : ℕ) : WithTop ℕ) < τ ω}
  have hE (q : ℕ) : MeasurableSet (E q) := hτ.measurable_enat (measurableSet_singleton _)
  have hR (q : ℕ) : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) (j + q * N)] (R q) :=
    (Filtration.mono _ (Nat.le_add_right j _) _ hs).inter (hτ.measurableSet_natCast_lt _)
  have hRm (q : ℕ) : MeasurableSet (R q) := Filtration.le _ _ _ (hR q)
  have hFm (q : ℕ) : Measurable (F q) :=
    (measurable_seqBlockProd hV q).comp (measurable_shift_iterate j)
  -- the telescoping bound along the block grid
  have key (K : ℕ) : ∑ q ∈ Finset.range K, ∫⁻ ω in E q ∩ s, F (q + 1) ω ∂μ +
      ∫⁻ ω in R K, F K ω ∂μ ≤ μ s := by
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, F, seqBlockProd_zero,
        setLIntegral_one]
      exact measure_mono inter_subset_left
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc]
      refine le_trans (add_le_add le_rfl ?_) ih
      have hdisj : Disjoint (E K ∩ s) (R (K + 1)) := by
        refine disjoint_left.2 fun ω hω hω' ↦ ?_
        have h1 := hω.1
        have h2 := hω'.2
        simp only [mem_ofPred_eq, E] at h1 h2
        rw [h1] at h2
        exact lt_irrefl _ h2
      have hsub : E K ∩ s ∪ R (K + 1) ⊆ R K := by
        rintro ω (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨h2, ?_⟩
          simp only [mem_ofPred_eq, E] at h1 ⊢
          rw [h1]
          exact WithTop.coe_lt_coe.2 (by nlinarith)
        · refine ⟨h1, ?_⟩
          have h2' : ((j + (K + 1) * N : ℕ) : WithTop ℕ) < τ ω := h2
          exact lt_of_le_of_lt (WithTop.coe_le_coe.2 (by nlinarith)) h2'
      calc ∫⁻ ω in E K ∩ s, F (K + 1) ω ∂μ + ∫⁻ ω in R (K + 1), F (K + 1) ω ∂μ
          = ∫⁻ ω in E K ∩ s ∪ R (K + 1), F (K + 1) ω ∂μ :=
            (lintegral_union (hRm (K + 1)) hdisj).symm
        _ ≤ ∫⁻ ω in R K, F (K + 1) ω ∂μ := lintegral_mono_set hsub
        _ ≤ ∫⁻ ω in R K, F K ω ∂μ :=
            setLIntegral_seqBlockProd_shift_iterate_succ_le P hV hV1 j K (hR K)
  -- the value at `τ` is the sum over the blocks of the products on the events `E q`
  have hval (ω : ℕ → 𝓧) : stoppedValue (restartBlockProd N V j) τ ω =
      ∑' q, (E q).indicator (F (q + 1)) ω := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hτ_top ω)
    rw [stoppedValue, ← ht, ENat.some_eq_natCast, WithTop.untopA_natCast,
      restartBlockProd_eq_tsum hN.ne' V j t ω]
    refine tsum_congr fun q ↦ ?_
    by_cases hq : t = j + (q + 1) * N
    · rw [ite_eq_left hq, indicator_of_mem]
      simp [E, ← ht, hq]
    · rw [ite_eq_right hq, indicator_of_notMem]
      simp only [E, mem_ofPred_eq, ← ht]
      exact fun h ↦ hq (WithTop.coe_injective h)
  calc ∫⁻ ω in s, stoppedValue (restartBlockProd N V j) τ ω ∂μ
      = ∑' q, ∫⁻ ω in E q ∩ s, F (q + 1) ω ∂μ := by
        simp_rw [hval]
        rw [lintegral_tsum fun q ↦ ((hFm (q + 1)).indicator (hE q)).aemeasurable]
        refine tsum_congr fun q ↦ ?_
        rw [lintegral_indicator (hE q), Measure.restrict_restrict (hE q)]
    _ ≤ μ s := ENNReal.tsum_le_of_sum_range_le fun K ↦ le_self_add.trans (key K)

/-! ### Mixtures and the e-detector -/

variable {len : ℕ → ℕ} {V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞} {w : ℕ → ℝ≥0∞}

/-- **Mixtures of restarted products are e-processes from time `j`** [Ram26, proof of
Theorem 4.6, (4.13)]. For bets `V i` that are e-variables for the null of `len i` i.i.d.
observations, and weights `w i` of sum at most `1`, the mixture `∑' i, w i * restartBlockProd
(len i) (V i) j` is an e-process from time `j` for the i.i.d. null. -/
lemma isEProcessFrom_tsum_restartBlockProd (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hV : ∀ i, IsEVar (V i) (sampleNull S₁ (len i))) (hw : ∑' i, w i ≤ 1) (j : ℕ) :
    IsEProcessFrom (fun t ω ↦ ∑' i, w i * restartBlockProd (len i) (V i) j t ω) j
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  have hadapt : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (fun t ω ↦ ∑' i, w i * restartBlockProd (len i) (V i) j t ω) := fun t ↦
    letI := Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) t
    Measurable.tsum fun i ↦ (adapted_restartBlockProd (hV i).measurable j t).const_mul _
  refine ⟨hadapt, fun τ hτ hτ_top _ ↦ ⟨measurable_stoppedValue_of_countable
    (fun _ ↦ hadapt.measurable) hτ.measurable', forall_mem_iidNull.2 fun P hP s hs ↦ ?_⟩⟩
  have := hS₁ P hP
  set μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hm (i : ℕ) : Measurable (stoppedValue (restartBlockProd (len i) (V i) j) τ) :=
    measurable_stoppedValue_of_countable
      (fun t ↦ measurable_restartBlockProd (hV i).measurable j t) hτ.measurable'
  calc ∫⁻ ω in s, stoppedValue (fun t ω ↦ ∑' i, w i * restartBlockProd (len i) (V i) j t ω)
        τ ω ∂μ
      = ∑' i, w i * ∫⁻ ω in s, stoppedValue (restartBlockProd (len i) (V i) j) τ ω ∂μ := by
        change ∫⁻ ω in s, ∑' i, w i * stoppedValue (restartBlockProd (len i) (V i) j) τ ω ∂μ = _
        rw [lintegral_tsum fun i ↦ ((hm i).const_mul (w i)).aemeasurable]
        exact tsum_congr fun i ↦ lintegral_const_mul _ (hm i)
    _ ≤ ∑' i, w i * μ s := by
        gcongr with i
        exact setLIntegral_stoppedValue_restartBlockProd_le P (hV i).measurable
          ((hV i).lintegral_le_one (pi_mem_sampleNull hP)) j hτ hτ_top hs
    _ = (∑' i, w i) * μ s := ENNReal.tsum_mul_right
    _ ≤ 1 * μ s := by gcongr
    _ = μ s := one_mul _

/-- **The restarted block-bet e-detector** [Ram26, (4.14)]: the Shiryaev–Roberts process
`t ↦ ∑ j < t, ∑' i, w i * restartBlockProd (len i) (V i) j t` of the mixtures of the restarted
products, over the change times `j` before `t`. -/
noncomputable def blockRestartDetector (len : ℕ → ℕ) (V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) : ℕ → (ℕ → 𝓧) → ℝ≥0∞ :=
  shiryaevRoberts fun j t ω ↦ ∑' i, w i * restartBlockProd (len i) (V i) j t ω

/-- The restarted block-bet e-detector vanishes at time `0`. -/
@[simp]
lemma blockRestartDetector_zero (len : ℕ → ℕ) (V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (ω : ℕ → 𝓧) : blockRestartDetector len V w 0 ω = 0 := by
  simp [blockRestartDetector]

/-- **The restarted block-bet process is an e-detector** [Ram26, proof of Theorem 4.6]: for bets
`V i` that are e-variables for the null of `len i` i.i.d. observations and weights of sum at most
`1`. -/
lemma isEDetector_blockRestartDetector (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hV : ∀ i, IsEVar (V i) (sampleNull S₁ (len i))) (hw : ∑' i, w i ≤ 1) :
    IsEDetector (blockRestartDetector len V w) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull S₁) :=
  isEDetector_shiryaevRoberts fun j ↦ isEProcessFrom_tsum_restartBlockProd hS₁ hV hw j

/-- **The e-detector dominates each bet after each change time** [Ram26, proof of Theorem 4.6]:
at the end `j + q (len i)` of the block `q ≥ 1` after the change time `j`, the restarted block-bet
e-detector is at least `w i` times the product of `V i` over the first `q` blocks of `len i`
observations after the first `j`. -/
lemma le_blockRestartDetector (i j : ℕ) {q : ℕ} (hq : q ≠ 0) (hlen : len i ≠ 0)
    (ω : ℕ → 𝓧) :
    w i * seqBlockProd (len i) (V i) q ((shift 𝓧)^[j] ω) ≤
      blockRestartDetector len V w (j + q * len i) ω := by
  have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hlen)
  have hj : j ∈ Finset.range (j + q * len i) := Finset.mem_range.2 (by omega)
  rw [← restartBlockProd_add_mul hlen (V i) j hq ω, blockRestartDetector,
    shiryaevRoberts_apply]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j' ↦ ∑' i', w i' *
    restartBlockProd (len i') (V i') j' (j + q * len i) ω) (fun _ _ ↦ zero_le) hj)
  exact le_tsum (fun i' ↦ w i' * restartBlockProd (len i') (V i') j (j + q * len i) ω) i

end ProbabilityTheory
