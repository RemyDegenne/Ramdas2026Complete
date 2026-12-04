/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.Probability.ProductMeasure.Blocks
public import Ramdas2026Complete.Ram2026.Defs

/-!
# A bare comparison with robust ARL can be vacuous

[Ram26, Example 4.18]: for the point masses on `[0, 1]`, the alarm at the first time two consecutive
observations differ never rings under the null, so its robust average run length is infinite, while
its robust Lorden delay is at most `2 / β_Q` under every alternative that is not a point mass.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Under the i.i.d. law of a point mass `δ_x`, the sequence is almost surely constant equal
to `x`. -/
lemma ae_forall_eq_infinitePi_dirac [MeasurableSingletonClass 𝓧] (x : 𝓧) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac x), ∀ n, ω n = x := by
  refine ae_all_iff.2 fun n ↦ ?_
  have h : ∀ᵐ y ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac x)).map (Function.eval n),
      y = x := by
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.dirac x) n).map_eq, ae_dirac_eq]
    exact rfl
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h

/-- [Ram26, Example 4.18]: a probability measure on `[0, 1]` that is not a point mass gives
positive probability `β_Q = Q²(X₁ ≠ X₂)` to two independent draws being distinct. -/
lemma pos_prod_ne_of_ne_dirac (Q : Measure unitInterval) [IsProbabilityMeasure Q]
    (hQ : ∀ x, Q ≠ Measure.dirac x) : 0 < (Q.prod Q) {p | p.1 ≠ p.2} := by
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  -- if `β_Q = 0`, then `Q s * Q sᶜ = Q² (s ×ˢ sᶜ) = 0` for every measurable `s`, so `Q` only takes
  -- the values `0` and `1`, and is a point mass on the standard Borel space `[0, 1]`
  have : IsZeroOneMeasure Q := ⟨fun s hs ↦ by
    have h : (Q.prod Q) (s ×ˢ sᶜ) = 0 :=
      measure_mono_null (show s ×ˢ sᶜ ⊆ {p | p.1 ≠ p.2} from
        fun p ⟨h1, h2⟩ (h : p.1 = p.2) ↦ h2 (h ▸ h1)) h0
    rwa [Measure.prod_prod, mul_eq_zero, prob_compl_eq_zero_iff hs] at h⟩
  obtain ⟨x, hx⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := Q)
  exact hQ x hx

omit [MeasurableSpace 𝓧] in
/-- After the `k` observations `x`, the term `k + n` of `appendSeq x y` is the term `n` of `y`. -/
lemma appendSeq_add {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) (n : ℕ) :
    appendSeq x y (k + n) = y n := by
  simp [appendSeq]

omit [MeasurableSpace 𝓧] in
/-- **Pathwise delay bound** [Ram26, proof of Example 4.18]: after the `k` pre-change
observations `x`, the alarm at the first time two consecutive observations differ rings at the
latest at the end of the first pair `(y (2q), y (2q + 1))` of distinct post-change observations,
so its delay is at most twice the number `∑_q 1{the first q pairs are constant}` of pairs
inspected. -/
lemma toENNReal_hittingAfter_appendSeq_sub_le {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) :
    ENat.toENNReal (hittingAfter (fun t ω ↦ (ω (t - 1), ω (t - 2))) {p : 𝓧 × 𝓧 | p.1 ≠ p.2} 2
        (appendSeq x y)) - k ≤
      2 * ∑' q, seqBlockProd 2 ({p : Fin 2 → 𝓧 | p 0 = p 1}.indicator 1) q y := by
  classical
  by_cases h : ∃ q, y (q * 2) ≠ y (q * 2 + 1)
  · -- the first pair of distinct observations
    have hq₀ : y (Nat.find h * 2) ≠ y (Nat.find h * 2 + 1) := Nat.find_spec h
    have hlt : ∀ j < Nat.find h, y (j * 2) = y (j * 2 + 1) := fun j hj ↦
      not_not.1 (Nat.find_min h hj)
    -- the alarm rings at the latest at time `k + 2 q₀ + 2`
    have hT := hittingAfter_le_of_mem (u := fun t (ω : ℕ → 𝓧) ↦ (ω (t - 1), ω (t - 2)))
      (s := {p : 𝓧 × 𝓧 | p.1 ≠ p.2}) (ω := appendSeq x y) (i := k + (Nat.find h * 2 + 2))
      (n := 2) (by omega) (by
        change appendSeq x y _ ≠ appendSeq x y _
        rw [show k + (Nat.find h * 2 + 2) - 1 = k + (Nat.find h * 2 + 1) by omega,
          show k + (Nat.find h * 2 + 2) - 2 = k + Nat.find h * 2 by omega, appendSeq_add,
          appendSeq_add]
        exact hq₀.symm)
    -- the first `q₀ + 1` pairs are inspected
    have hone : ∀ q ∈ Finset.range (Nat.find h + 1),
        seqBlockProd 2 ({p : Fin 2 → 𝓧 | p 0 = p 1}.indicator 1) q y = (1 : ℝ≥0∞) := fun q hq ↦
      (seqBlockProd_def _ _ _ _).trans <| Finset.prod_eq_one fun j hj ↦ indicator_of_mem (by
        rw [Finset.mem_range] at hq hj
        simpa [seqBlock_apply] using hlt j (by omega)) _
    have hsum : ((Nat.find h + 1 : ℕ) : ℝ≥0∞) ≤
        ∑' q, seqBlockProd 2 ({p : Fin 2 → 𝓧 | p 0 = p 1}.indicator 1) q y := by
      calc ((Nat.find h + 1 : ℕ) : ℝ≥0∞) = ∑ q ∈ Finset.range (Nat.find h + 1), (1 : ℝ≥0∞) := by
            simp
        _ = ∑ q ∈ Finset.range (Nat.find h + 1),
            seqBlockProd 2 ({p : Fin 2 → 𝓧 | p 0 = p 1}.indicator 1) q y :=
          Finset.sum_congr rfl fun q hq ↦ (hone q hq).symm
        _ ≤ _ := sum_le_tsum _
    calc ENat.toENNReal (hittingAfter (fun t ω ↦ (ω (t - 1), ω (t - 2)))
          {p : 𝓧 × 𝓧 | p.1 ≠ p.2} 2 (appendSeq x y)) - k
        ≤ ((k + (Nat.find h * 2 + 2) : ℕ) : ℝ≥0∞) - k := by
          gcongr
          rw [← ENat.toENNReal_coe]
          exact ENat.toENNReal_le.2 hT
      _ = 2 * ((Nat.find h + 1 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_add, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top k)]
          push_cast
          ring
      _ ≤ _ := by gcongr
  · -- if all pairs are constant, the bound is infinite
    have h1 : ∀ q, seqBlockProd 2 ({p : Fin 2 → 𝓧 | p 0 = p 1}.indicator 1) q y = (1 : ℝ≥0∞) :=
      fun q ↦ (seqBlockProd_def _ _ _ _).trans <| Finset.prod_eq_one fun j _ ↦
        indicator_of_mem (by simpa using not_not.1 (not_exists.1 h j)) _
    have htop : ∑' q, seqBlockProd 2 ({p : Fin 2 → 𝓧 | p 0 = p 1}.indicator 1) q y = ∞ := by
      rw [tsum_congr h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    calc _ ≤ ∞ := le_top
      _ = _ := by rw [htop, ENNReal.mul_top two_ne_zero]

/-- **Expected number of pairs inspected** [Ram26, proof of Example 4.18]: under the i.i.d. law
of `Q`, the number `∑_q 1{the first q pairs are constant}` of pairs of observations inspected
until the first pair of distinct observations has expectation `1 / β_Q`, with
`β_Q = Q²(X₁ ≠ X₂)`: the pairs are i.i.d., each constant with probability `1 - β_Q`. -/
lemma lintegral_tsum_seqBlockProd_eq (Q : Measure unitInterval) [IsProbabilityMeasure Q] :
    ∫⁻ y, ∑' q, seqBlockProd 2 ({p : Fin 2 → unitInterval | p 0 = p 1}.indicator 1) q y
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = ((Q.prod Q) {p | p.1 ≠ p.2})⁻¹ := by
  have hD : MeasurableSet {p : Fin 2 → unitInterval | p 0 = p 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hV : Measurable
      ({p : Fin 2 → unitInterval | p 0 = p 1}.indicator (1 : (Fin 2 → unitInterval) → ℝ≥0∞)) :=
    measurable_const.indicator hD
  have hne : MeasurableSet {p : unitInterval × unitInterval | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  -- a pair is constant with probability `1 - β_Q`
  have hpair : ∫⁻ p, {p : Fin 2 → unitInterval | p 0 = p 1}.indicator 1 p
      ∂Measure.pi (fun _ ↦ Q) = 1 - (Q.prod Q) {p | p.1 ≠ p.2} := by
    rw [lintegral_indicator_one hD, ← prob_compl_eq_one_sub hne,
      ← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ Q).measure_preimage
        hne.compl.nullMeasurableSet]
    congr 1
    ext p
    simp
  -- the pairs are i.i.d., so the first `q` pairs are constant with probability `(1 - β_Q) ^ q`
  rw [lintegral_tsum fun q ↦ (measurable_seqBlockProd hV q).aemeasurable]
  simp_rw [lintegral_seqBlockProd_const Q hV, hpair]
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- **A bare comparison with robust ARL can be vacuous** [Ram26, Example 4.18]: for the null of the
point masses on `[0, 1]` and `T = inf {t ≥ 2 | X_t ≠ X_{t-1}}`, the robust average run length is
infinite, and every probability measure `Q` that is not a point mass has
`β_Q = Q²(X_1 ≠ X_2) > 0` and `J_Q(T) ≤ 2 / β_Q`. -/
theorem example_4_18 :
    let Pcal : Set (Measure unitInterval) := Set.range fun x ↦ Measure.dirac x
    let T : (ℕ → unitInterval) → WithTop ℕ :=
      hittingAfter (fun t ω ↦ (ω (t - 1), ω (t - 2))) {p | p.1 ≠ p.2} 2
    robustARL Pcal T = ⊤ ∧
    ∀ (Q : Measure unitInterval) [IsProbabilityMeasure Q], (∀ x, Q ≠ Measure.dirac x) →
      0 < (Q.prod Q) {p | p.1 ≠ p.2} ∧
        lordenDelay Pcal Q T ≤ 2 / (Q.prod Q) {p | p.1 ≠ p.2} := by
  intro Pcal T
  refine ⟨eq_top_iff.2 (le_iInf₂ fun P hP ↦ ?_),
    fun Q _ hQ ↦ ⟨pos_prod_ne_of_ne_dirac Q hQ, ?_⟩⟩
  · -- under `δ_x^∞`, the sequence is almost surely constant and the alarm never rings
    obtain ⟨x, rfl⟩ := hP
    have hT : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac x),
        ENat.toENNReal (T ω) = ∞ :=
      (ae_forall_eq_infinitePi_dirac x).mono fun ω hω ↦ by
        rw [show T ω = ⊤ from hittingAfter_eq_top_iff.2 fun j _ ↦ by simp [hω]]
        rfl
    rw [lintegral_congr_ae hT]
    simp
  · -- the delay after every changepoint is at most twice the number of pairs inspected
    refine iSup₂_le fun P _ ↦ iSup_le fun k ↦ essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
    calc ∫⁻ y, (ENat.toENNReal (T (appendSeq x y)) - k) ∂Measure.infinitePi (fun _ ↦ Q)
        ≤ ∫⁻ y, 2 * ∑' q, seqBlockProd 2
            ({p : Fin 2 → unitInterval | p 0 = p 1}.indicator 1) q y
          ∂Measure.infinitePi (fun _ ↦ Q) :=
          lintegral_mono fun y ↦ toENNReal_hittingAfter_appendSeq_sub_le x y
      _ = 2 / (Q.prod Q) {p | p.1 ≠ p.2} := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum_seqBlockProd_eq,
          div_eq_mul_inv]

end Ramdas2026Complete
