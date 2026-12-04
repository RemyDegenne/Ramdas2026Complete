/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Topology.Sion
public import Ramdas2026Complete.Ram2026.Defs

/-!
# The fixed-block minimax identity

[Ram26, Proposition 3.8]: the best uniform power-size gap of a randomized test of `n` observations
against a subfamily `𝒜` of alternatives is the total-variation distance between the weak-* closed
convex hulls of the block laws of the null and of `𝒜`, and that distance is attained.

## Main statements

* `Ramdas2026Complete.testGap_le_of_mem_blockHull`: weak duality, the gap of every test is at most
  the distance `sup_f (μ f - ν f)` of every pair of members of the two hulls.
* `Ramdas2026Complete.exists_mem_blockHull_forall_le`: a pair of members of the two hulls whose
  distance is at most the best gap.
* `Ramdas2026Complete.proposition_3_8`: [Ram26, Proposition 3.8].

## Implementation notes

The paper applies Fan's minimax theorem on the product of the two weak-* compact hulls. Here the
hulls are closures of convex hulls in the product space `ℬ → ℝ`, where `ℬ` is the type of bounded
measurable functions of `n` observations; they are compact by Tychonoff's theorem. A pair at
distance at most the best gap is found by the finite intersection property: for finitely many
tests, Sion's minimax theorem (`Sion.exists_isSaddlePointOn`) on the product of the hulls and the
simplex of convex weights of the tests gives a pair that is good for all of them at once.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### Real values of the extrema of the gap -/

private lemma exists_biSup_coe_eq {α : Type*} {s : Set α} (hs : s.Nonempty) {y : α → ℝ} {B : ℝ}
    (hB : ∀ a ∈ s, y a ≤ B) :
    ∃ t : ℝ, (⨆ a ∈ s, (y a : EReal)) = t ∧ (∀ a ∈ s, y a ≤ t) ∧
      ∀ c : ℝ, (∀ a ∈ s, y a ≤ c) → t ≤ c := by
  obtain ⟨a₀, ha₀⟩ := hs
  set T := ⨆ a ∈ s, (y a : EReal) with hT
  have hle : T ≤ B := iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.2 (hB a ha)
  have hge : (y a₀ : EReal) ≤ T := le_iSup₂ (f := fun a _ ↦ (y a : EReal)) a₀ ha₀
  have hT_top : T ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top B) hle
  have hT_bot : T ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  refine ⟨T.toReal, (EReal.coe_toReal hT_top hT_bot).symm, fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hT_top hT_bot]
    exact le_iSup₂ (f := fun a _ ↦ (y a : EReal)) a ha
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hT_top hT_bot]
    exact iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.2 (hc a ha)

private lemma exists_biInf_coe_eq {α : Type*} {s : Set α} (hs : s.Nonempty) {y : α → ℝ} {B : ℝ}
    (hB : ∀ a ∈ s, B ≤ y a) :
    ∃ t : ℝ, (⨅ a ∈ s, (y a : EReal)) = t ∧ (∀ a ∈ s, t ≤ y a) ∧
      ∀ c : ℝ, (∀ a ∈ s, c ≤ y a) → c ≤ t := by
  obtain ⟨a₀, ha₀⟩ := hs
  set T := ⨅ a ∈ s, (y a : EReal) with hT
  have hge : (B : EReal) ≤ T := le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.2 (hB a ha)
  have hle : T ≤ y a₀ := iInf₂_le (f := fun a _ ↦ (y a : EReal)) a₀ ha₀
  have hT_top : T ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hT_bot : T ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot B) hge
  refine ⟨T.toReal, (EReal.coe_toReal hT_top hT_bot).symm, fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hT_top hT_bot]
    exact iInf₂_le (f := fun a _ ↦ (y a : EReal)) a ha
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hT_top hT_bot]
    exact le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.2 (hc a ha)

private lemma integral_mem_Icc_of_mem_Icc {R : Measure 𝓧} [IsProbabilityMeasure R] {n : ℕ}
    {φ : (Fin n → 𝓧) → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun x ↦ (hφ x).1,
    (integral_mono_of_nonneg (Eventually.of_forall fun x ↦ (hφ x).1) (integrable_const 1)
      (Eventually.of_forall fun x ↦ (hφ x).2)).trans (by simp)⟩

/-- The gap `inf_{Q ∈ 𝒜} 𝔼_{Q^n} φ - sup_{P ∈ 𝒫} 𝔼_{P^n} φ` of a randomized test, for a nonempty
null and nonempty alternatives, is the difference of two reals: the infimum `i` and the supremum
`t`, the size. -/
lemma exists_testGap_eq {Pcal A : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hA : ∀ Q ∈ A, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hAne : A.Nonempty) {n : ℕ}
    {φ : (Fin n → 𝓧) → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∃ i t : ℝ, (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) = i ∧
      testSize Pcal n φ = t ∧
      (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
        testSize Pcal n φ = ((i - t : ℝ) : EReal) ∧
      (∀ Q ∈ A, i ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q)) ∧
      (∀ c : ℝ, (∀ Q ∈ A, c ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q)) → c ≤ i) ∧
      (∀ P ∈ Pcal, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ t) ∧
      (∀ c : ℝ, (∀ P ∈ Pcal, ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ c) → t ≤ c) := by
  obtain ⟨i, hi, hi_le, hi_ge⟩ := exists_biInf_coe_eq hAne (B := 0)
    (y := fun Q ↦ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q))
    fun Q hQ ↦ have := hA Q hQ; (integral_mem_Icc_of_mem_Icc hφ).1
  obtain ⟨t, ht, ht_le, ht_ge⟩ := exists_biSup_coe_eq hPne (B := 1)
    (y := fun P ↦ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P))
    fun P hP' ↦ have := hP P hP'; (integral_mem_Icc_of_mem_Icc hφ).2
  refine ⟨i, t, hi, ht, ?_, hi_le, hi_ge, ht_le, ht_ge⟩
  rw [testSize, hi, ht, EReal.coe_sub]

/-! ### Values of the members of a block hull -/

private lemma integrable_of_bounded {R : Measure 𝓧} [IsProbabilityMeasure R] {n : ℕ}
    {f : (Fin n → 𝓧) → ℝ} (hf : Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C) :
    Integrable f (Measure.pi fun _ : Fin n ↦ R) :=
  Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose
    (Eventually.of_forall fun x ↦ hf.2.choose_spec x)

/-- A member of the block hull of `S` is at most every upper bound of the expectations of a
bounded measurable function under the block laws of `S`. -/
lemma apply_le_of_mem_blockHull {S : Set (Measure 𝓧)} {n : ℕ} {L : ((Fin n → 𝓧) → ℝ) → ℝ}
    (hL : L ∈ blockHull S n) {f : (Fin n → 𝓧) → ℝ} (hf : Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C)
    {c : ℝ} (hc : ∀ P ∈ S, ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ c) : L f ≤ c := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨M, ⟨k, w, P, hw, hw1, hPS, hM⟩, hLM⟩ := hL {f} (by simpa using hf) ε hε
  have h1 := abs_lt.1 (hLM f (Finset.mem_singleton_self f))
  have h2 : M f ≤ c := by
    rw [hM]
    calc ∑ i, w i * ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P i) ≤ ∑ i, w i * c :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc _ (hPS i)) (hw i)
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  linarith

/-- A member of the block hull of `S` is at least every lower bound of the expectations of a
bounded measurable function under the block laws of `S`. -/
lemma le_apply_of_mem_blockHull {S : Set (Measure 𝓧)} {n : ℕ} {L : ((Fin n → 𝓧) → ℝ) → ℝ}
    (hL : L ∈ blockHull S n) {f : (Fin n → 𝓧) → ℝ} (hf : Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C)
    {c : ℝ} (hc : ∀ P ∈ S, c ≤ ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P)) : c ≤ L f := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨M, ⟨k, w, P, hw, hw1, hPS, hM⟩, hLM⟩ := hL {f} (by simpa using hf) ε hε
  have h1 := abs_lt.1 (hLM f (Finset.mem_singleton_self f))
  have h2 : c ≤ M f := by
    rw [hM]
    calc c = ∑ i, w i * c := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc _ (hPS i)) (hw i)
  linarith

private lemma measurable_one_sub_and_mem_Icc {n : ℕ} {φ : (Fin n → 𝓧) → ℝ}
    (hφ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    Measurable (fun x ↦ 1 - φ x) ∧ ∀ x, 1 - φ x ∈ Icc (0 : ℝ) 1 :=
  ⟨measurable_const.sub hφ.1, fun x ↦ ⟨by linarith [(hφ.2 x).2], by linarith [(hφ.2 x).1]⟩⟩

lemma measurable_abs_le_of_mem_Icc {n : ℕ} {φ : (Fin n → 𝓧) → ℝ}
    (hφ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    Measurable φ ∧ ∃ C, ∀ x, |φ x| ≤ C :=
  ⟨hφ.1, 1, fun x ↦ abs_le.2 ⟨by linarith [(hφ.2 x).1], (hφ.2 x).2⟩⟩

private lemma integral_one_sub {R : Measure 𝓧} [IsProbabilityMeasure R] {n : ℕ}
    {φ : (Fin n → 𝓧) → ℝ} (hφ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∫ x, (1 - φ x) ∂Measure.pi (fun _ : Fin n ↦ R) =
      1 - ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ R) := by
  rw [integral_sub (integrable_const 1) (integrable_of_bounded (measurable_abs_le_of_mem_Icc hφ))]
  simp

/-! ### Weak duality -/

/-- **Weak duality** in [Ram26, Proposition 3.8]: the gap
`inf_{Q ∈ 𝒜} 𝔼_{Q^n} φ - sup_{P ∈ 𝒫} 𝔼_{P^n} φ` of a randomized test is at most
`sup_{0 ≤ f ≤ 1} (μ f - ν f)` for every `μ` in the hull of the null and `ν` in the hull of `𝒜`. -/
lemma testGap_le_of_mem_blockHull {Pcal A : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hA : ∀ Q ∈ A, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hAne : A.Nonempty) {n : ℕ} {φ : (Fin n → 𝓧) → ℝ}
    (hφ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) {μ ν : ((Fin n → 𝓧) → ℝ) → ℝ}
    (hμ : μ ∈ blockHull Pcal n) (hν : ν ∈ blockHull A n) :
    (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) - testSize Pcal n φ ≤
      ⨆ f : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1),
        ((μ f - ν f : ℝ) : EReal) := by
  obtain ⟨i, t, -, -, hgap, hi_le, -, ht_le, -⟩ := exists_testGap_eq hP hA hPne hAne hφ.2
  rw [hgap]
  have hg := measurable_one_sub_and_mem_Icc hφ
  refine le_trans ?_ (le_iSup₂ (f := fun f (_ : Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1) ↦
    ((μ f - ν f : ℝ) : EReal)) (fun x ↦ 1 - φ x) hg)
  rw [EReal.coe_le_coe_iff]
  have hμ' : 1 - t ≤ μ (fun x ↦ 1 - φ x) :=
    le_apply_of_mem_blockHull hμ (measurable_abs_le_of_mem_Icc hg) fun P hP' ↦ by
      have := hP P hP'
      rw [integral_one_sub hφ]
      linarith [ht_le P hP']
  have hν' : ν (fun x ↦ 1 - φ x) ≤ 1 - i :=
    apply_le_of_mem_blockHull hν (measurable_abs_le_of_mem_Icc hg) fun Q hQ ↦ by
      have := hA Q hQ
      rw [integral_one_sub hφ]
      linarith [hi_le Q hQ]
  linarith

/-- A randomized test whose power exceeds its size by at least `c` against every pair of a null law
and an alternative has gap at least `c`. -/
lemma coe_le_testGap {Pcal A : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hA : ∀ Q ∈ A, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hAne : A.Nonempty) {n : ℕ}
    {φ : (Fin n → 𝓧) → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hc : ∀ P ∈ Pcal, ∀ Q ∈ A, c ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) -
      ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ P)) :
    (c : EReal) ≤
      (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) - testSize Pcal n φ := by
  obtain ⟨i, t, -, -, hgap, -, hi_ge, -, ht_ge⟩ := exists_testGap_eq hP hA hPne hAne hφ
  rw [hgap, EReal.coe_le_coe_iff]
  have : c + t ≤ i := hi_ge _ fun Q hQ ↦ by
    have : t ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) - c :=
      ht_ge _ fun P hP' ↦ by linarith [hc P hP' Q hQ]
    linarith
  linarith

/-! ### The hulls as compact subsets of a product space -/

/-- The values of the block law `R^n` on the bounded measurable functions of `n` observations. -/
noncomputable def blockLawValues (n : ℕ) (R : Measure 𝓧) :
    {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ :=
  fun f ↦ ∫ x, f.val x ∂Measure.pi (fun _ : Fin n ↦ R)

/-- The functional that extends `a`, defined on the bounded measurable functions, by `0`. -/
noncomputable def extendBounded {n : ℕ}
    (a : {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ) :
    ((Fin n → 𝓧) → ℝ) → ℝ :=
  fun f ↦ open Classical in if h : Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C then a ⟨f, h⟩ else 0

lemma extendBounded_of_bounded {n : ℕ}
    (a : {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ)
    {f : (Fin n → 𝓧) → ℝ} (hf : Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C) :
    extendBounded a f = a ⟨f, hf⟩ := by
  simp [extendBounded, hf]

lemma isCompact_closure_convexHull_blockLawValues {S : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (n : ℕ) :
    IsCompact (closure (convexHull ℝ (blockLawValues n '' S))) := by
  set box : Set ({f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ) :=
    Set.univ.pi fun f ↦ Icc (-f.property.2.choose) f.property.2.choose with hbox
  have hsub : blockLawValues n '' S ⊆ box := by
    rintro _ ⟨P, hPS, rfl⟩ f -
    have := hS P hPS
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n ↦ P) (f := f.val)
      (C := f.property.2.choose) (Eventually.of_forall fun x ↦ f.property.2.choose_spec x)
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact abs_le.1 h
  have hconv : Convex ℝ box := convex_pi fun _ _ ↦ convex_Icc _ _
  have hclosed : IsClosed box := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min hsub hconv) hclosed)

lemma extendBounded_mem_blockHull {S : Set (Measure 𝓧)} {n : ℕ}
    {a : {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ}
    (ha : a ∈ closure (convexHull ℝ (blockLawValues n '' S))) :
    extendBounded a ∈ blockHull S n := by
  intro F hF ε hε
  classical
  set U : Set ({f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ) :=
    ⋂ f ∈ F.subtype (fun f ↦ Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C), {b | |b f - a f| < ε} with hU
  have hUo : IsOpen U := isOpen_biInter_finset fun f _ ↦
    isOpen_lt ((continuous_apply f).sub continuous_const).abs continuous_const
  have haU : a ∈ U := by simp [hU, hε]
  obtain ⟨b, hbU, hb⟩ := (mem_closure_iff.1 ha) U hUo haU
  obtain ⟨ι, _, w, z, hw, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hb
  choose P hPS hPz using hz
  let e := Fintype.equivFin ι
  refine ⟨fun f ↦ ∑ i, w i * ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P i),
    ⟨Fintype.card ι, w ∘ e.symm, P ∘ e.symm, fun i ↦ hw _, ?_, fun i ↦ hPS _, fun f ↦ ?_⟩,
    fun f hfF ↦ ?_⟩
  · rw [← hw1]
    exact e.symm.sum_comp w
  · exact (e.symm.sum_comp fun i ↦ w i * ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P i)).symm
  · have hf := hF f hfF
    have hfU := mem_iInter₂.1 hbU ⟨f, hf⟩ (Finset.mem_subtype.2 hfF)
    rw [extendBounded_of_bounded a hf, abs_sub_comm]
    have hsum : (∑ i, w i • z i) ⟨f, hf⟩ =
        ∑ i, w i * ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ P i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hPz]
      rfl
    simpa only [mem_ofPred_eq, hsum] using hfU

/-! ### A pair at distance at most the best gap -/

/-- The finite step of the existence part of [Ram26, Proposition 3.8]: for finitely many tests,
a pair of the two compact hulls whose differences on these tests are at most the best gap. It is
the saddle point of Sion's minimax theorem for the payoff `∑ i, λ i * (a gᵢ - b gᵢ)`, on the
product of the hulls and the simplex of convex weights `λ` of the tests. -/
lemma exists_mem_prod_forall_finset_le {Pcal A : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hA : ∀ Q ∈ A, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hAne : A.Nonempty) {n : ℕ}
    (u : Finset {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1}) :
    ∃ x ∈ closure (convexHull ℝ (blockLawValues n '' Pcal)) ×ˢ
        closure (convexHull ℝ (blockLawValues n '' A)),
      ∀ g ∈ u, ((x.1 ⟨g.val, measurable_abs_le_of_mem_Icc g.property⟩ -
        x.2 ⟨g.val, measurable_abs_le_of_mem_Icc g.property⟩ : ℝ) :
        EReal) ≤ ⨆ φ : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1),
          (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
            testSize Pcal n φ := by
  classical
  set X := closure (convexHull ℝ (blockLawValues n '' Pcal)) ×ˢ
    closure (convexHull ℝ (blockLawValues n '' A)) with hX
  have hmemX : ∀ P ∈ Pcal, ∀ Q ∈ A, (blockLawValues n P, blockLawValues n Q) ∈ X :=
    fun P hP' Q hQ ↦ ⟨subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hP')),
      subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hQ))⟩
  obtain ⟨P₀, hP₀⟩ := hPne
  obtain ⟨Q₀, hQ₀⟩ := hAne
  rcases u.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · exact ⟨_, hmemX P₀ hP₀ Q₀ hQ₀, by simp⟩
  -- the tests of `u` as bounded measurable functions
  let b : u → {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} :=
    fun i ↦ ⟨i.val.val, measurable_abs_le_of_mem_Icc i.val.property⟩
  set Y : Set (u → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1} with hY
  let Φ : (({f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ) ×
      ({f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ)) → (u → ℝ) → ℝ :=
    fun x l ↦ ∑ i, l i * (x.1 (b i) - x.2 (b i))
  have hXc : Convex ℝ X :=
    ((convex_convexHull ℝ _).closure).prod ((convex_convexHull ℝ _).closure)
  have hXk : IsCompact X := (isCompact_closure_convexHull_blockLawValues hP n).prod
    (isCompact_closure_convexHull_blockLawValues hA n)
  have hYc : Convex ℝ Y := by
    intro l hl m hm s t hs ht hst
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hl.1 i)) (mul_nonneg ht (hm.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hl.2, hm.2, mul_one, hst]
  have hYk : IsCompact Y := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun l hl i _ ↦ ⟨hl.1 i, ?_⟩
    · have hYeq : Y = (⋂ i, {l : u → ℝ | 0 ≤ l i}) ∩ {l | ∑ i, l i = 1} := by
        ext; simp [hY]
      rw [hYeq]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    · rw [← hl.2]
      exact Finset.single_le_sum (fun j _ ↦ hl.1 j) (Finset.mem_univ i)
  have hsingle : ∀ i : u, Pi.single i 1 ∈ Y := fun i ↦
    ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
  have hYne : Y.Nonempty := ⟨_, hsingle ⟨g₀, hg₀⟩⟩
  have hΦx : ∀ l, Continuous fun x ↦ Φ x l := fun l ↦ by
    simp only [Φ]
    fun_prop
  have hΦl : ∀ x, Continuous fun l ↦ Φ x l := fun x ↦ by
    simp only [Φ]
    fun_prop
  have hlinx : ∀ l, ∃ ℓ : (({f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ) ×
      ({f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C} → ℝ)) →ₗ[ℝ] ℝ,
      ⇑ℓ = fun x ↦ Φ x l := fun l ↦
    ⟨∑ i, l i • ((LinearMap.proj (b i)).comp (LinearMap.fst ℝ _ _) -
      (LinearMap.proj (b i)).comp (LinearMap.snd ℝ _ _)), by ext x; simp [Φ]⟩
  have hlinl : ∀ x, ∃ ℓ : (u → ℝ) →ₗ[ℝ] ℝ, ⇑ℓ = fun l ↦ Φ x l := fun x ↦
    ⟨∑ i, (x.1 (b i) - x.2 (b i)) • LinearMap.proj i, by ext l; simp [Φ, mul_comm]⟩
  obtain ⟨x, hx, l, hl, hsad⟩ := Sion.exists_isSaddlePointOn (f := Φ) ⟨_, hmemX P₀ hP₀ Q₀ hQ₀⟩
    hXc hXk (fun l _ ↦ (hΦx l).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun l _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hlinx l
      rw [← hℓ]
      exact (ℓ.convexOn hXc).quasiconvexOn)
    hYc hYne hYk (fun x _ ↦ (hΦl x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hlinl x
      rw [← hℓ]
      exact (ℓ.concaveOn hYc).quasiconcaveOn)
  refine ⟨x, hx, fun g hg ↦ ?_⟩
  -- the test `1 - ∑ i, l i * gᵢ`
  set ψ : (Fin n → 𝓧) → ℝ := fun y ↦ ∑ i : u, l i * i.val.val y with hψ
  have hψ01 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1 := fun y ↦
    ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hl.1 i) (i.val.property.2 y).1,
      (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hl.1 i) (i.val.property.2 y).2).trans
        hl.2.le⟩
  have hψm : Measurable ψ := Finset.measurable_sum _ fun i _ ↦ measurable_const.mul i.val.property.1
  have hφ := measurable_one_sub_and_mem_Icc ⟨hψm, hψ01⟩
  have hint : ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      ∫ y, ψ y ∂Measure.pi (fun _ : Fin n ↦ R) =
        ∑ i : u, l i * ∫ y, i.val.val y ∂Measure.pi (fun _ : Fin n ↦ R) := fun R _ ↦ by
    rw [hψ, integral_finsetSum _ fun i _ ↦
      (integrable_of_bounded (measurable_abs_le_of_mem_Icc i.val.property)).const_mul _]
    simp_rw [integral_const_mul]
  have hval : x.1 (b ⟨g, hg⟩) - x.2 (b ⟨g, hg⟩) = Φ x (Pi.single ⟨g, hg⟩ 1) := by
    simp [Φ, Pi.single_apply]
  refine le_trans ?_ (le_iSup₂ (f := fun φ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) ↦
    (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
      testSize Pcal n φ) (fun y ↦ 1 - ψ y) hφ)
  refine coe_le_testGap hP hA ⟨P₀, hP₀⟩ ⟨Q₀, hQ₀⟩ hφ.2 fun P hP' Q hQ ↦ ?_
  have hPp := hP P hP'
  have hQp := hA Q hQ
  have hle := hsad _ (hmemX P hP' Q hQ) _ (hsingle ⟨g, hg⟩)
  rw [← hval] at hle
  change x.1 ⟨g.val, _⟩ - x.2 ⟨g.val, _⟩ ≤ _
  refine hle.trans (le_of_eq ?_)
  rw [integral_one_sub ⟨hψm, hψ01⟩, integral_one_sub ⟨hψm, hψ01⟩, hint P hPp, hint Q hQp]
  simp only [Φ, blockLawValues, b, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The existence part** of [Ram26, Proposition 3.8]: a member `μ` of the hull of the null and
a member `ν` of the hull of `𝒜` with `μ f - ν f` at most the best gap of a randomized test, for
every measurable `f` with values in `[0, 1]`. The hulls are compact and the finite step is
`exists_mem_prod_forall_finset_le`. -/
lemma exists_mem_blockHull_forall_le {Pcal A : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hA : ∀ Q ∈ A, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hAne : A.Nonempty) (n : ℕ) :
    ∃ μ ∈ blockHull Pcal n, ∃ ν ∈ blockHull A n, ∀ f : (Fin n → 𝓧) → ℝ,
      Measurable f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) → ((μ f - ν f : ℝ) : EReal) ≤
        ⨆ φ : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1),
          (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
            testSize Pcal n φ := by
  set s := ⨆ φ : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1),
    (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) - testSize Pcal n φ
  have hXk := (isCompact_closure_convexHull_blockLawValues hP n).prod
    (isCompact_closure_convexHull_blockLawValues hA n)
  obtain ⟨x, hx, hxt⟩ := hXk.inter_iInter_nonempty
    (fun g : {f : (Fin n → 𝓧) → ℝ // Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1} ↦
      {x | ((x.1 ⟨g.val, measurable_abs_le_of_mem_Icc g.property⟩ -
        x.2 ⟨g.val, measurable_abs_le_of_mem_Icc g.property⟩ : ℝ) :
        EReal) ≤ s})
    (fun g ↦ isClosed_le (continuous_coe_real_ereal.comp
      (((continuous_apply _).comp continuous_fst).sub ((continuous_apply _).comp continuous_snd)))
      continuous_const)
    fun u ↦ by
      obtain ⟨x, hx, hxu⟩ := exists_mem_prod_forall_finset_le hP hA hPne hAne u
      exact ⟨x, hx, mem_iInter₂.2 hxu⟩
  refine ⟨extendBounded x.1, extendBounded_mem_blockHull hx.1, extendBounded x.2,
    extendBounded_mem_blockHull hx.2, fun f hf ↦ ?_⟩
  rw [extendBounded_of_bounded _ (measurable_abs_le_of_mem_Icc hf),
    extendBounded_of_bounded _ (measurable_abs_le_of_mem_Icc hf)]
  exact mem_iInter.1 hxt ⟨f, hf⟩

/-! ### The minimax identity -/

/-- **The fixed-block minimax identity** [Ram26, Proposition 3.8]: for a nonempty null and a
nonempty `𝒜 ⊆ 𝒬`,
`sup_{0 ≤ φ ≤ 1} (inf_{Q ∈ 𝒜} 𝔼_{Q^n} φ - sup_{P ∈ 𝒫} 𝔼_{P^n} φ) = d_TV(𝒞_n, 𝒟_n(𝒜))`, and the
infimum defining the distance is attained by a pair of the two hulls. -/
theorem proposition_3_8 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) {A : Set (Measure 𝓧)}
    (hA : A ⊆ Qcal) (hAne : A.Nonempty) (n : ℕ) :
    (⨆ φ : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1),
      (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
        testSize Pcal n φ) = hullTVDist (blockHull Pcal n) (blockHull A n) ∧
    ∃ μ ∈ blockHull Pcal n, ∃ ν ∈ blockHull A n,
      hullTVDist (blockHull Pcal n) (blockHull A n) =
        ⨆ f : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1),
          ((μ f - ν f : ℝ) : EReal) := by
  have hA' : ∀ Q ∈ A, IsProbabilityMeasure Q := fun Q hQA ↦ hQ Q (hA hQA)
  have hweak : (⨆ φ : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1),
      (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
        testSize Pcal n φ) ≤ hullTVDist (blockHull Pcal n) (blockHull A n) :=
    iSup₂_le fun φ hφ ↦ le_iInf₂ fun μ hμ ↦ le_iInf₂ fun ν hν ↦
      testGap_le_of_mem_blockHull hP hA' hPne hAne hφ hμ hν
  obtain ⟨μ, hμ, ν, hν, hle⟩ := exists_mem_blockHull_forall_le hP hA' hPne hAne n
  have hdist : hullTVDist (blockHull Pcal n) (blockHull A n) ≤
      ⨆ f : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1),
        ((μ f - ν f : ℝ) : EReal) :=
    (iInf₂_le μ hμ).trans (iInf₂_le ν hν)
  have hsup := iSup₂_le fun f hf ↦ hle f hf
  exact ⟨le_antisymm hweak (hdist.trans hsup), μ, hμ, ν, hν,
    le_antisymm hdist (hsup.trans hweak)⟩

end Ramdas2026Complete
