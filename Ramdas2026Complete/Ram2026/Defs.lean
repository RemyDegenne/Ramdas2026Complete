/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.BipolarRate.AttainsRate
public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.EDetector
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable

/-!
# The objects of the paper

Observations take values in a measurable space `𝓧`; the null `Pcal` and the alternatives `Qcal`
are sets of probability measures on `𝓧`. The i.i.d. law of `R` is
`Measure.infinitePi (fun _ : ℕ ↦ R)` on `ℕ → 𝓧`, its `n`-sample law `Measure.pi (fun _ ↦ R)` on
`Fin n → 𝓧`, and the filtration of the first `n` observations is LMLExplore's
`Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)`. Sequential tests are LMLExplore's level stopping times,
e-processes its `IsEProcess` for the i.i.d. null `iidNull Pcal`, e-detectors its `IsEDetector`, the
intrinsic growth rate `Γ(Q)` [Ram26, (3.5)] its `bipolarRate Q Pcal` (defined with all
e-variables, which give the same value as the bounded factors of the paper), and the KL projection
`Φ(Q)` its `klInf Q Pcal`.

This file defines what the paper adds: the worst-case null size `π_n` and the size of a randomized
test [Ram26, §2], power-one tests and finite-block certificates [Ram26, Definition 2.1,
Theorem 3.1], bounded estimable functionals [Ram26, §2], the bounded block bets `𝒢_m` and the
one-sided binary divergence `kl₊` [Ram26, §3.5, (3.7)], the weak-* closed convex hulls of block
laws and their total-variation distance [Ram26, (3.1)], and the robust average run length, the two
validity notions and the robust Lorden delay of change detection [Ram26, Definitions 4.1, 4.3,
4.4, (4.6)].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### Sequential tests and finite-block certificates -/

/-- **The worst-case null probability** of an event of `n` observations [Ram26, §2]:
`π_n(B) = sup_{P ∈ 𝒫} P^n(B)`. -/
noncomputable def nullSize (Pcal : Set (Measure 𝓧)) (n : ℕ) (B : Set (Fin n → 𝓧)) : ℝ≥0∞ :=
  ⨆ P ∈ Pcal, Measure.pi (fun _ : Fin n ↦ P) B

/-- **The size of a randomized test** `φ` of `n` observations [Ram26, §2]:
`sup_{P ∈ 𝒫} 𝔼_{P^n} φ`, in `EReal` so that the empty null has size `⊥`. -/
noncomputable def testSize (Pcal : Set (Measure 𝓧)) (n : ℕ) (φ : (Fin n → 𝓧) → ℝ) : EReal :=
  ⨆ P ∈ Pcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) : ℝ) : EReal)

/-- **A level-`α` sequential test with power one** [Ram26, Definition 2.1]: a stopping time
`τ ≥ 1` of the observations with `P^∞(τ < ∞) ≤ α` for every `P ∈ 𝒫` and `Q^∞(τ = ∞) = 0` for
every `Q ∈ 𝒬`. -/
def HasPowerOneTest (Pcal Qcal : Set (Measure 𝓧)) (α : ℝ≥0∞) : Prop :=
  ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
    IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) α ∧
      (∀ ω, 1 ≤ τ ω) ∧ ∀ Q ∈ Qcal, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | τ ω = ⊤} = 0

/-- **Finite-block certificates** [Ram26, Theorem 3.1 (iv)]: a countable family of events
`B m` of `n m ≥ 1` observations such that every `Q ∈ 𝒬` has `Q^{n m}(B m) > π_{n m}(B m)` for some
`m`. By [Ram26, Theorem 3.1], this is equivalent to the existence of power-one sequential tests. -/
def HasFiniteBlockCertificates (Pcal Qcal : Set (Measure 𝓧)) : Prop :=
  ∃ (n : ℕ → ℕ) (B : (m : ℕ) → Set (Fin (n m) → 𝓧)), (∀ m, 1 ≤ n m) ∧
    (∀ m, MeasurableSet (B m)) ∧
      ∀ Q ∈ Qcal, ∃ m, nullSize Pcal (n m) (B m) < Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)

/-- **A bounded estimable law functional** of finite degree [Ram26, §2]: `F R = 𝔼_{R^n} h` for
every probability measure `R`, for some `n` and some bounded measurable symmetric kernel `h`. -/
def IsBoundedEstimable (F : Measure 𝓧 → ℝ) : Prop :=
  ∃ (n : ℕ) (h : (Fin n → 𝓧) → ℝ), Measurable h ∧ (∃ C, ∀ x, |h x| ≤ C) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → 𝓧), h (x ∘ σ) = h x) ∧
      ∀ R : Measure 𝓧, IsProbabilityMeasure R → F R = ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ R)

/-! ### Growth rates -/

/-- **The bounded block bets** `𝒢_m` [Ram26, §3.5]: measurable `g` on `m` observations with
`0 < c ≤ g ≤ C < ∞` and `𝔼_{P^m} g ≤ 1` for every `P ∈ 𝒫`. -/
def IsBoundedBet (Pcal : Set (Measure 𝓧)) (m : ℕ) (g : (Fin m → 𝓧) → ℝ) : Prop :=
  Measurable g ∧ (∃ c C : ℝ, 0 < c ∧ ∀ x, c ≤ g x ∧ g x ≤ C) ∧
    ∀ P ∈ Pcal, ∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ P) ≤ 1

/-- **The one-sided binary divergence** [Ram26, (3.7)]: `kl₊(q, a)` is the binary relative entropy
`q log (q/a) + (1-q) log ((1-q)/(1-a))` when `q > a`, `∞` when `q > a = 0`, and `0` when
`q ≤ a`. -/
noncomputable def klPlus (q a : ℝ) : ℝ≥0∞ :=
  if q ≤ a then 0 else if a = 0 then ∞ else
    ENNReal.ofReal (q * Real.log (q / a) + (1 - q) * Real.log ((1 - q) / (1 - a)))

/-! ### Kernel certificates -/

/-- **The kernel centered at `Q`** [Ram26, Lemma 3.16]:
`k_Q(x, y) = k(x, y) - 𝔼_Q k(x, Z) - 𝔼_Q k(Z, y) + 𝔼_{Q²} k(Z, Z')`. -/
noncomputable def centeredKernel (k : 𝓧 → 𝓧 → ℝ) (Q : Measure 𝓧) (x y : 𝓧) : ℝ :=
  k x y - ∫ z, k x z ∂Q - ∫ z, k z y ∂Q + ∫ p, k p.1 p.2 ∂(Q.prod Q)

/-- **The squared maximum mean discrepancy** [Ram26, Lemma 3.16]: `MMD_k²(P, Q) = 𝔼_{P²} k_Q`. -/
noncomputable def mmdSq (k : 𝓧 → 𝓧 → ℝ) (P Q : Measure 𝓧) : ℝ :=
  ∫ p, centeredKernel k Q p.1 p.2 ∂(P.prod P)

/-! ### Rate profiles -/

/-- **The lower expected growth rate** of a process under the i.i.d. law of `Q` [Ram26, §3.6]:
`g_E(Q) = liminf_n (1/n) 𝔼_{Q^∞} log E_n`. -/
noncomputable def growthRate (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) (Q : Measure 𝓧) : EReal :=
  liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
    (n : EReal)) atTop

/-- **A cash-hedged e-process** [Ram26, §3.6]: an e-process for the i.i.d. null of `𝒫` with a
fixed cash reserve, `E_n ≥ 1/2`. -/
def IsCashHedged (Pcal : Set (Measure 𝓧)) (E : ℕ → (ℕ → 𝓧) → ℝ≥0∞) : Prop :=
  IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
    ∀ n ω, ((2 : ℕ) : ℝ≥0∞)⁻¹ ≤ E n ω

/-- **An attainable lower rate profile** [Ram26, §3.6]: some cash-hedged e-process has
`g_E(Q) ≥ r(Q)` for every `Q ∈ 𝒬`. -/
def IsAttainableProfile (Pcal Qcal : Set (Measure 𝓧)) (r : Measure 𝓧 → EReal) : Prop :=
  ∃ E, IsCashHedged Pcal E ∧ ∀ Q ∈ Qcal, r Q ≤ growthRate E Q

/-- **Countable rate recovery** by bounded block bets [Ram26, (3.15)]: countably many bets
`g j ∈ 𝒢_{m j}` with `Γ(Q) = sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j)` for every `Q ∈ 𝒬`. -/
def HasRateRecovery (Pcal Qcal : Set (Measure 𝓧)) : Prop :=
  ∃ (m : ℕ → ℕ) (g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
    (∀ j, IsBoundedBet Pcal (m j) (g j)) ∧
      ∀ Q ∈ Qcal, bipolarRate Q Pcal =
        ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal)

/-! ### Weak-* closed convex hulls of block laws -/

/-- The finite convex combinations of the block laws `P^n`, `P ∈ S`, as functionals
`f ↦ ∑ i, w i * 𝔼_{(P i)^n} f`. -/
def IsBlockMixture (S : Set (Measure 𝓧)) (n : ℕ) (L : ((Fin n → 𝓧) → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (P : Fin k → Measure 𝓧), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i, P i ∈ S) ∧ ∀ f, L f = ∑ i, w i * ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P i)

/-- **The weak-* closed convex hull of the block laws** [Ram26, (3.1)]: the functionals that are
weak-* limits of finite convex combinations of the laws `P^n`, `P ∈ S`, in the dual of the bounded
measurable functions of `n` observations, that is, that are approximated by such combinations on
every finite family of bounded measurable functions. Its members are the finitely additive
probability charges of the closure, through their values on bounded measurable functions; their
values on other functions are unconstrained. -/
def blockHull (S : Set (Measure 𝓧)) (n : ℕ) : Set (((Fin n → 𝓧) → ℝ) → ℝ) :=
  {L | ∀ F : Finset ((Fin n → 𝓧) → ℝ), (∀ f ∈ F, Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C) →
    ∀ ε : ℝ, 0 < ε → ∃ M, IsBlockMixture S n M ∧ ∀ f ∈ F, |L f - M f| < ε}

/-- **The total-variation distance between two sets of charges** [Ram26, §3.1]:
`inf_{μ ∈ C, ν ∈ D} sup_{0 ≤ f ≤ 1} (μ f - ν f)`, over measurable `f`. -/
noncomputable def hullTVDist {n : ℕ} (C D : Set (((Fin n → 𝓧) → ℝ) → ℝ)) : EReal :=
  ⨅ μ ∈ C, ⨅ ν ∈ D, ⨆ f : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1),
    ((μ f - ν f : ℝ) : EReal)

/-! ### Change detection -/

/-- The sequence that starts with the `k` observations `x` and continues with `y`. -/
def appendSeq {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) : ℕ → 𝓧 :=
  fun n ↦ if h : n < k then x ⟨n, h⟩ else y (n - k)

/-- **The robust average run length** [Ram26, Definition 4.1]: `inf_{P ∈ 𝒫} 𝔼_{P^∞} T`. -/
noncomputable def robustARL (Pcal : Set (Measure 𝓧)) (T : (ℕ → 𝓧) → WithTop ℕ) : ℝ≥0∞ :=
  ⨅ P ∈ Pcal, ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P)

/-- **An alarm time** [Ram26, Definition 4.3]: a stopping time of the observations with values in
`{1, 2, …} ∪ {∞}`. -/
def IsAlarmTime (T : (ℕ → 𝓧) → WithTop ℕ) : Prop :=
  IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) T ∧ ∀ ω, 1 ≤ T ω

/-- **Optional-horizon ARL validity at scale `γ`** [Ram26, Definition 4.3]: for every `P ∈ 𝒫` and
every stopping time `σ`, `P^∞(T ≤ σ, T < ∞) ≤ 𝔼_{P^∞} σ / γ`. -/
def IsOptionallyARLValid (Pcal : Set (Measure 𝓧)) (γ : ℝ≥0∞) (T : (ℕ → 𝓧) → WithTop ℕ) :
    Prop :=
  IsAlarmTime T ∧ ∀ P ∈ Pcal, ∀ σ : (ℕ → 𝓧) → WithTop ℕ,
    IsStoppingTime (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) σ →
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ σ ω ∧ T ω < ⊤} ≤
        (∫⁻ ω, ENat.toENNReal (σ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P)) / γ

/-- **Fixed-horizon ARL validity at scale `γ`** [Ram26, Definition 4.4]: robust average run length
at least `γ` and `P^∞(T ≤ n) ≤ n / γ` for every `P ∈ 𝒫` and every `n ≥ 1`. -/
def IsFixedHorizonARLValid (Pcal : Set (Measure 𝓧)) (γ : ℝ≥0∞)
    (T : (ℕ → 𝓧) → WithTop ℕ) : Prop :=
  IsAlarmTime T ∧ γ ≤ robustARL Pcal T ∧
    ∀ n : ℕ, 1 ≤ n → ∀ P ∈ Pcal, Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / γ

/-- **The robust Lorden delay** [Ram26, (4.6)]:
`J_Q(T) = sup_{P ∈ 𝒫} sup_{ν ≥ 1} ess sup 𝔼_ν^{P,Q}[(T - ν + 1)⁺ ∣ 𝓕_{ν-1}]`. With `k = ν - 1`
pre-change observations `x` drawn from `P^k`, the conditional expectation is the integral of
`(T - k)⁺` over the post-change observations `y ∼ Q^∞`, by Fubini, and the essential supremum is
over `x` under `P^k`. -/
noncomputable def lordenDelay (Pcal : Set (Measure 𝓧)) (Q : Measure 𝓧)
    (T : (ℕ → 𝓧) → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ P ∈ Pcal, ⨆ k : ℕ,
    essSup (fun x : Fin k → 𝓧 ↦
      ∫⁻ y, (ENat.toENNReal (T (appendSeq x y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q))
      (Measure.pi fun _ : Fin k ↦ P)

/-- **Calibrated average run lengths** [Ram26, (4.7)]: for every scale `γ ≥ 1`,
`γ ≤ inf_P 𝔼_{P^∞} T_γ ≤ sup_P 𝔼_{P^∞} T_γ ≤ (1 + η) γ + 1`. Families of alarms are indexed by
real scales, so that `γ → ∞` is `atTop` on `ℝ`. -/
def IsCalibratedARL (Pcal : Set (Measure 𝓧)) (η : ℝ) (T : ℝ → (ℕ → 𝓧) → WithTop ℕ) : Prop :=
  ∀ γ : ℝ, 1 ≤ γ → ENNReal.ofReal γ ≤ robustARL Pcal (T γ) ∧
    ⨆ P ∈ Pcal, ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      ENNReal.ofReal ((1 + η) * γ + 1)

end Ramdas2026Complete
