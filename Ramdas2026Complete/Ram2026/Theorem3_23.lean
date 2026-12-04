/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Simultaneous attainment of the intrinsic growth rate

[Ram26, Theorem 3.23]: one e-process attains the intrinsic growth rate `Γ(Q)` at every alternative,
almost surely and in expectation, exactly when countably many finite-block events, or bounded block
bets, recover these rates.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Simultaneous attainment of the intrinsic growth rate** [Ram26, Theorem 3.23]: the following
are equivalent.
* (i) Countably many events `A j` of `m j` observations recover the rates through the one-sided
  binary divergence: `Γ(Q) = sup_j kl₊(Q^{m j}(A j), π_{m j}(A j)) / m j` for every `Q ∈ 𝒬`
  [Ram26, (3.14)].
* (ii) Countably many bounded block bets recover them [Ram26, (3.15)].
* (iii) One e-process, finite everywhere with `E_n ≥ 1/2`, has `(1/n) log E_n → Γ(Q)` almost
  surely and `(1/n) 𝔼 log E_n → Γ(Q)` under every `Q ∈ 𝒬` [Ram26, (3.16)].
* (iv) One e-process has `liminf (1/n) 𝔼 log E_n ≥ Γ(Q)` for every `Q ∈ 𝒬`. -/
theorem theorem_3_23 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    List.TFAE [
      ∃ (m : ℕ → ℕ) (A : (j : ℕ) → Set (Fin (m j) → 𝓧)), (∀ j, 1 ≤ m j) ∧
        (∀ j, MeasurableSet (A j)) ∧ ∀ Q ∈ Qcal, bipolarRate Q Pcal =
          ⨆ j, ((klPlus (Measure.pi (fun _ : Fin (m j) ↦ Q) (A j)).toReal
            (nullSize Pcal (m j) (A j)).toReal : EReal) / (m j : EReal)),
      HasRateRecovery Pcal Qcal,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsCashHedged Pcal E ∧ (∀ n ω, E n ω ≠ ⊤) ∧
        ∀ Q ∈ Qcal,
          (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦ ENNReal.log
              (E n ω) / (n : EReal)) atTop
            (nhds (bipolarRate Q Pcal))) ∧
          Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi
              (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
            (nhds (bipolarRate Q Pcal)),
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
        ∀ Q ∈ Qcal, bipolarRate Q Pcal ≤ growthRate E Q] := by
  sorry

end Ramdas2026Complete
