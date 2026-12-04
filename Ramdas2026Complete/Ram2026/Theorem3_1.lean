/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Finite-block characterizations of power-one testing

[Ram26, Theorem 3.1]: for a null `𝒫` and alternatives `𝒬` of i.i.d. observations, the existence of
level-`α` sequential tests with power one against every alternative (for some, or every, `α`), of
an e-process diverging under every alternative, of countably many finite-block events, randomized
tests, bounded scores or bounded estimable functionals separating every alternative from the
null, and of a test supermartingale on a reduced filtration diverging under every alternative, are
equivalent.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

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
  sorry

end Ramdas2026Complete
