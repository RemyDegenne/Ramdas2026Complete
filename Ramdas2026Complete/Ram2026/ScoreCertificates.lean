/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import LMLExplore.Probability.Moments.SubGaussian.Bounded
public import LMLExplore.Probability.ProductMeasure.Blocks

/-!
# Finite-block certificates from bounded scores

A bounded score `h` of `n` observations with `𝔼_{P^n} h ≤ 0` for every `P ∈ 𝒫` amplifies, by
repetition on `k` independent blocks and Hoeffding's inequality, into an event of `k n + 1`
observations (the last one unused) whose worst-case null probability is at most `1/4`, while every
probability measure `Q` with `𝔼_{Q^n} h ≥ δ` gives it probability at least `3/4`. Countably many
admissible scores that separate every alternative therefore give finite-block certificates: this
is the implication (vi) ⇒ (iv) of Theorem 3.1 of [Ram26], proved here directly, without the
e-processes of the paper's proof.

## Main statements

* `Ramdas2026Complete.exists_certificate_of_score`: [Ram26, Remark 3.13], the amplification of
  one score at a fixed margin `δ`.
* `Ramdas2026Complete.hasFiniteBlockCertificates_of_scores`: [Ram26, Theorem 3.1], the
  implication (vi) ⇒ (iv), for a family of scores indexed by any countable type.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The index of the `i`-th observation of the `j`-th block of `n` observations is below `k n + 1`
when `j < k`. -/
private lemma block_index_lt {k n : ℕ} (j : Fin k) (i : Fin n) :
    (j : ℕ) * n + i < k * n + 1 := by
  have h1 : (j : ℕ) * n + i < (j + 1) * n := by rw [Nat.succ_mul]; omega
  have h2 : ((j : ℕ) + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
  omega

/-- **Hoeffding's inequality for a score on independent blocks.** Under the i.i.d. law of a
probability measure `R`, the sum over `k ≥ 1` blocks of `n` observations of a score with values in
`[-L, L]` deviates from its mean by `k δ / 2` with probability at most `1/4`, once
`k > 32 L² / δ²`. -/
lemma measureReal_abs_sum_seqBlock_sub_le {n : ℕ} {h : (Fin n → 𝓧) → ℝ} (hm : Measurable h)
    {L : ℝ} (hL : 0 < L) (hhL : ∀ x, h x ∈ Icc (-L) L) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : 32 * L ^ 2 / δ ^ 2 < k) (R : Measure 𝓧) [IsProbabilityMeasure R] :
    (Measure.infinitePi fun _ : ℕ ↦ R).real {ω | (k : ℝ) * δ / 2 ≤
      |∑ j ∈ Finset.range k, (h (seqBlock n j ω) - ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ R))|}
      ≤ 1 / 4 := by
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hH := LMLExplore.measureReal_le_abs_sum_sub_integral_le
    (μ := Measure.infinitePi fun _ : ℕ ↦ R) (X := fun j ω ↦ h (seqBlock n j ω))
    ((iIndepFun_seqBlock (fun _ ↦ R) n).comp _ fun _ ↦ hm) (s := Finset.range k)
    (fun j _ ↦ (hm.comp (measurable_seqBlock n j)).aemeasurable) (l := fun _ ↦ -L)
    (u := fun _ ↦ L) (fun j _ ↦ ae_of_all _ fun ω ↦ hhL _) (t := (k : ℝ) * δ / 2) (by positivity)
  have hint (j : ℕ) : ∫ ω, h (seqBlock n j ω) ∂(Measure.infinitePi fun _ : ℕ ↦ R) =
      ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ R) :=
    integral_comp_seqBlock (fun _ ↦ R) n j hm.aestronglyMeasurable
  simp only [hint] at hH
  refine hH.trans ?_
  -- `2 exp (-k δ² / (8 L²)) ≤ 2 exp (-4) ≤ 1/4`
  have hsum : ∑ _j ∈ Finset.range k, (L - -L) ^ 2 = k * (4 * L ^ 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hsum]
  have hexp : 2 * k ^ 2 * δ ^ 2 / 4 / (k * (4 * L ^ 2)) = k * δ ^ 2 / (8 * L ^ 2) := by
    field_simp; ring
  have h4 : 4 ≤ k * δ ^ 2 / (8 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h9 : (9 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
  calc 2 * Real.exp (-(2 * ((k : ℝ) * δ / 2) ^ 2 / (k * (4 * L ^ 2))))
      = 2 * Real.exp (-(k * δ ^ 2 / (8 * L ^ 2))) := by rw [← hexp]; ring_nf
    _ ≤ 2 * Real.exp (-4) := by gcongr
    _ ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have : (Real.exp 4)⁻¹ ≤ 1 / 9 := by
        rw [inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]; linarith
      linarith

/-- **Amplification of a bounded score** [Ram26, Remark 3.13]: if a bounded score `h` of `n`
observations has `𝔼_{P^n} h ≤ 0` for every `P ∈ 𝒫`, then for every margin `δ > 0` some event `B`
of `N ≥ 1` observations has `π_N(B) < Q^N(B)` for every probability measure `Q` with
`𝔼_{Q^n} h ≥ δ`. The event is that the sum of `h` over `k` consecutive blocks exceeds `k δ / 2`;
its null probability is at most `1/4` and its probability under such `Q` at least `3/4`. -/
lemma exists_certificate_of_score {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {n : ℕ} {h : (Fin n → 𝓧) → ℝ} (hm : Measurable h)
    {C : ℝ} (hC : ∀ x, |h x| ≤ C)
    (hnull : ∀ P ∈ Pcal, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, 1 ≤ N ∧ ∃ B : Set (Fin N → 𝓧), MeasurableSet B ∧
      ∀ Q : Measure 𝓧, IsProbabilityMeasure Q → δ ≤ ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q) →
        nullSize Pcal N B < Measure.pi (fun _ : Fin N ↦ Q) B := by
  set L := max C 1 with hLdef
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhL : ∀ x, h x ∈ Icc (-L) L := fun x ↦ abs_le.1 ((hC x).trans (le_max_left _ _))
  obtain ⟨k, hk⟩ := exists_nat_gt (32 * L ^ 2 / δ ^ 2)
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  -- the event: the sum of the score over the `k` blocks exceeds `k δ / 2`
  set B : Set (Fin (k * n + 1) → 𝓧) := {x | (k : ℝ) * δ / 2 <
    ∑ j : Fin k, h (fun i ↦ x ⟨j * n + i, block_index_lt j i⟩)} with hBdef
  have hBm : MeasurableSet B := by
    refine measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ ↦ hm.comp ?_)
    exact Measurable.of_eval fun i ↦ measurable_pi_apply _
  -- its probability under `R^(k n + 1)` is that of the sum over the blocks under `R^∞`
  have hpre (R : Measure 𝓧) [IsProbabilityMeasure R] : Measure.pi (fun _ : Fin (k * n + 1) ↦ R) B =
      (Measure.infinitePi fun _ : ℕ ↦ R) {ω | (k : ℝ) * δ / 2 <
        ∑ j ∈ Finset.range k, h (seqBlock n j ω)} := by
    rw [← (measurePreserving_initSeg R (k * n + 1)).measure_preimage hBm.nullMeasurableSet]
    congr 1
    ext ω
    simp only [hBdef, mem_preimage, mem_ofPred_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ h (seqBlock n j ω))]
    congr! 3 with j
    funext i
    rw [initSeg_apply, seqBlock_apply]
  refine ⟨k * n + 1, Nat.le_add_left _ _, B, hBm, fun Q hQ hQδ ↦ ?_⟩
  -- under the null, the event is a deviation of at least `k δ / 2` above the mean
  have hnullB : nullSize Pcal (k * n + 1) B ≤ ENNReal.ofReal (1 / 4) := by
    refine iSup₂_le fun P hP' ↦ ?_
    have := hP P hP'
    rw [hpre P, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_abs_sum_seqBlock_sub_le hm hL hhL hδ hk P))
    simp only [mem_ofPred_eq] at hω ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := hnull P hP'
    refine le_abs.2 (Or.inl ?_)
    nlinarith
  -- under `Q`, the complement is a deviation of at least `k δ / 2` below the mean
  have hQB : ENNReal.ofReal (3 / 4) ≤ Measure.pi (fun _ : Fin (k * n + 1) ↦ Q) B := by
    rw [hpre Q, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc := measureReal_abs_sum_seqBlock_sub_le hm hL hhL hδ hk Q
    have hcompl : {ω | (k : ℝ) * δ / 2 < ∑ j ∈ Finset.range k, h (seqBlock n j ω)}ᶜ ⊆
        {ω | (k : ℝ) * δ / 2 ≤ |∑ j ∈ Finset.range k,
          (h (seqBlock n j ω) - ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q))|} := by
      intro ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hω ⊢
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine le_abs.2 (Or.inr ?_)
      nlinarith
    have hmeas : MeasurableSet {ω : ℕ → 𝓧 | (k : ℝ) * δ / 2 <
        ∑ j ∈ Finset.range k, h (seqBlock n j ω)} :=
      measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun j _ ↦ hm.comp (measurable_seqBlock n j))
    have := (measureReal_mono hcompl).trans hc
    rw [probReal_compl_eq_one_sub hmeas] at this
    linarith
  calc nullSize Pcal (k * n + 1) B ≤ ENNReal.ofReal (1 / 4) := hnullB
    _ < ENNReal.ofReal (3 / 4) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
    _ ≤ _ := hQB

/-- **Countably many scores give finite-block certificates** [Ram26, Theorem 3.1], the implication
(vi) ⇒ (iv): if bounded scores `h i` of `n i` observations, indexed by a countable type, have
`𝔼_{P^{n i}} h i ≤ 0` for every `P ∈ 𝒫`, and every `Q ∈ 𝒬` has `𝔼_{Q^{n i}} h i > 0` for some `i`,
then finite-block certificates exist. -/
lemma hasFiniteBlockCertificates_of_scores {ι : Type*} [Countable ι]
    {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {n : ι → ℕ} {h : (i : ι) → (Fin (n i) → 𝓧) → ℝ}
    (hm : ∀ i, Measurable (h i)) (hb : ∀ i, ∃ C, ∀ x, |h i x| ≤ C)
    (hnull : ∀ i, ∀ P ∈ Pcal, ∫ x, h i x ∂Measure.pi (fun _ : Fin (n i) ↦ P) ≤ 0)
    (hsep : ∀ Q ∈ Qcal, ∃ i, 0 < ∫ x, h i x ∂Measure.pi (fun _ : Fin (n i) ↦ Q)) :
    HasFiniteBlockCertificates Pcal Qcal := by
  -- one certificate for each score `i` and each margin `1 / (j + 1)`
  have hcert (p : ι × ℕ) := exists_certificate_of_score hP (hm p.1) (hb p.1).choose_spec
    (hnull p.1) (Nat.one_div_pos_of_nat (n := p.2) (α := ℝ))
  choose N hN B hB hsepB using hcert
  have key (Q : Measure 𝓧) (hQ' : Q ∈ Qcal) (p : ι × ℕ)
      (hp : (1 : ℝ) / (p.2 + 1) < ∫ x, h p.1 x ∂Measure.pi (fun _ : Fin (n p.1) ↦ Q)) :
      nullSize Pcal (N p) (B p) < Measure.pi (fun _ : Fin (N p) ↦ Q) (B p) :=
    hsepB p Q (hQ Q hQ') hp.le
  rcases isEmpty_or_nonempty (ι × ℕ) with hι | hι
  · -- no score, hence no alternative
    refine ⟨fun _ ↦ 1, fun _ ↦ ∅, fun _ ↦ le_rfl, fun _ ↦ MeasurableSet.empty, fun Q hQ' ↦ ?_⟩
    obtain ⟨i, -⟩ := hsep Q hQ'
    exact (hι.false (i, 0)).elim
  · obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun m ↦ N (e m), fun m ↦ B (e m), fun m ↦ hN _, fun m ↦ hB _, fun Q hQ' ↦ ?_⟩
    obtain ⟨i, hi⟩ := hsep Q hQ'
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hi
    obtain ⟨m, hem⟩ := he (i, j)
    refine ⟨m, key Q hQ' (e m) ?_⟩
    rw [hem]
    exact hj

end Ramdas2026Complete
