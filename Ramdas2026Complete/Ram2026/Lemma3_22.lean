/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.BoundedBet
public import Ramdas2026Complete.ForLMLExplore.EValues.BipolarRate.OffsetBlockBet
public import LMLExplore.EValues.BipolarRate.EProcess

/-!
# Bounded block factors and ordinary-time growth

[Ram26, Lemma 3.22]: from countably many bounded block bets, one cash-hedged e-process, finite
everywhere, whose growth rate under every law is the largest normalized expected log payoff of the
bets, almost surely and in expectation, and whose threshold tests have an explicit expected sample
size.

The e-process is the cash-hedged mixture `ProbabilityTheory.expBlockMixture` of the offset block
bets of the `g j`, with the weights `ProbabilityTheory.blockMixtureWeight`, built in
`Ramdas2026Complete.ForLMLExplore.EValues.BipolarRate.OffsetBlockBet`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Bounded block factors and ordinary-time growth** [Ram26, Lemma 3.22]: for bets
`g j ∈ 𝒢_{m j}` and `r(Q) = max(0, sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j))`, there are an e-process
`E` for `𝒫`, finite everywhere with `E_n ≥ 1/2`, and weights `w j > 0`, such that for every
probability measure `Q`: `(1/n) log E_n → r(Q)` almost surely under `Q^∞` [Ram26, (3.10)],
`liminf (1/n) 𝔼 log E_n ≥ r(Q)`, with limit `Γ(Q)` when `r(Q) = Γ(Q)`; and for every
`α ∈ (0, 1)` and every `j` with `μ_j(Q) = 𝔼_{Q^{m j}} log (g j) > 0`, the threshold test
`τ_α = inf {n ≥ 1 | E_n ≥ 1/α}` has
`𝔼_{Q^∞} τ_α ≤ (m j / μ_j(Q)) (log (2 m j / (α w j)) + max(0, sup log (g j)))` [Ram26, (3.11)]. -/
theorem lemma_3_22 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {m : ℕ → ℕ}
    {g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} (hm : ∀ j, 1 ≤ m j)
    (hg : ∀ j, IsBoundedBet Pcal (m j) (g j)) :
    ∃ (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (w : ℕ → ℝ), IsCashHedged Pcal E ∧ (∀ n ω, E n ω ≠ ⊤) ∧
      (∀ j, 0 < w j) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) /
            (n : EReal)) atTop
          (nhds (max 0 (⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin
              (m j) ↦ Q)) / m j : ℝ) : EReal))))) ∧
        max 0 (⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin
            (m j) ↦ Q)) / m j : ℝ) : EReal)) ≤
          growthRate E Q ∧
        (max 0 (⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin
            (m j) ↦ Q)) / m j : ℝ) : EReal)) =
            bipolarRate Q Pcal →
          Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi
              (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
            (nhds (bipolarRate Q Pcal))) ∧
        ∀ α : ℝ, 0 < α → α < 1 → ∀ j, 0 < ∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin
            (m j) ↦ Q) →
          ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
              (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
            ENNReal.ofReal (m j / (∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) *
              (Real.log (2 * m j / (α * w j)) + max 0 (⨆ x, Real.log (g j x)))) := by
  have hm0 (j : ℕ) : m j ≠ 0 := Nat.one_le_iff_ne_zero.1 (hm j)
  -- the bets are `exp (v j)`, with `v j = log (g j)` and `|v j| ≤ B j`, `B j ≥ 1`
  choose B hB1 hvB using fun j ↦ (hg j).exists_abs_log_le
  set v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ := fun j x ↦ Real.log (g j x)
  have hB0 (j : ℕ) : 0 ≤ B j := zero_le_one.trans (hB1 j)
  have hvm (j : ℕ) : Measurable (v j) := (hg j).measurable_log
  have hvE (j : ℕ) := (hg j).isEVar_exp_log hP
  have hE := isEProcess_expBlockMixture hP hm0 hvE hB0
  refine ⟨expBlockMixture m v B, blockMixtureWeight B, ⟨hE, fun n ω ↦ ?_⟩,
    expBlockMixture_ne_top hm0 (fun j x ↦ (le_abs_self _).trans (hvB j x)) hB1,
    blockMixtureWeight_pos B, fun Q _ ↦ ⟨ae_tendsto_log_expBlockMixture Q hm0 hvm hvB hB1,
      le_liminf_eintegral_log_expBlockMixture_of_forall Q hm0 hvm hvB, fun hr ↦ ?_,
      fun α hα0 hα1 j hμ ↦ ?_⟩⟩
  · rw [Nat.cast_ofNat]
    exact inv_two_le_cashBlockMixture n ω
  · exact tendsto_of_le_liminf_of_limsup_le
      (hr ▸ le_liminf_eintegral_log_expBlockMixture_of_forall Q hm0 hvm hvB)
      (hE.limsup_eintegral_log_div_le_bipolarRate Q hP)
  · have hbdd : BddAbove (Set.range (v j)) :=
      ⟨B j, Set.forall_mem_range.2 fun x ↦ (le_abs_self _).trans (hvB j x)⟩
    exact lintegral_hittingAfter_expBlockMixture_le Q hB0 (hm0 j) (hvm j) hbdd hμ hα0 hα1

end Ramdas2026Complete
