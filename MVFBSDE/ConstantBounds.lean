/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Generator
import MVFBSDE.Coupling
import MVFBSDE.SpectralNorm

/-!
# Bounds on the constants of Assumption (H.1)

Monotonicity and Lipschitz continuity in (H.1) constrain the constants: comparing the
deterministic triples `(x, 0, 0)` and `(0, 0, 0)` gives `β₂ ‖G‖ ≤ 2L`, and comparing `(0, y, 0)`
and `(0, 0, 0)` gives `β₁ ‖Gᵀ‖ ≤ 2L`, with `‖·‖` the spectral norm.

* `MVFBSDE.beta₂_mul_norm_le` and `MVFBSDE.beta₂_mul_specNorm_le` are `β₂ |Gx| ≤ 2L |x|` and
  `β₂ ‖G‖ ≤ 2L`.
* `MVFBSDE.beta₁_mul_norm_le` and `MVFBSDE.beta₁_mul_specNorm_le` are `β₁ |Gᵀy| ≤ 2L |y|` and
  `β₁ ‖Gᵀ‖ ≤ 2L`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

/-- A Lipschitz coefficient evaluated at two deterministic states and their laws (Dirac masses)
moves by at most `2L` times the distance of the states. -/
lemma norm_sub_le_of_isLipschitzW2_const [IsProbabilityMeasure P]
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] {L : ℝ} (hL : 0 ≤ L)
    {φ : E → Measure E → F} (hφ : IsLipschitzW2 L φ) (θ₁ θ₂ : E) :
    ‖φ θ₁ (law P fun _ => θ₁) - φ θ₂ (law P fun _ => θ₂)‖ ≤ 2 * L * ‖θ₁ - θ₂‖ := by
  have h₁ : MemLp (fun _ : Ω => θ₁) 2 P := memLp_const θ₁
  have h₂ : MemLp (fun _ : Ω => θ₂) 2 P := memLp_const θ₂
  have hW := toReal_wasserstein2_law_le h₁ h₂
  rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq (norm_nonneg _)] at hW
  calc _ ≤ L * (‖θ₁ - θ₂‖ + (wasserstein2 (law P fun _ => θ₁) (law P fun _ => θ₂)).toReal) :=
        hφ θ₁ θ₂ _ (law_mem_P2 h₁) _ (law_mem_P2 h₂)
    _ ≤ L * (‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖) := by gcongr
    _ = 2 * L * ‖θ₁ - θ₂‖ := by ring

/-- Under a probability measure, a function bounded almost everywhere by `C ≥ 0` has integral at
most `C`. -/
lemma integral_le_of_ae_le_of_nonneg [IsProbabilityMeasure P] {g : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ᵐ ω ∂P, g ω ≤ C) : ∫ ω, g ω ∂P ≤ C := by
  by_cases hi : Integrable g P
  · calc ∫ ω, g ω ∂P ≤ ∫ _, C ∂P := integral_mono_ae hi (integrable_const C) hg
      _ = C := by simp
  · rw [integral_undef hi]; exact hC

variable {T t : ℝ} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}

/-- Under (H.1)(1) and (H.1)(2) at a time `t ∈ [0, T]`, `β₂ |Gx| ≤ 2L |x|` for every `x ∈ ℝ^n`. -/
lemma beta₂_mul_norm_le [IsProbabilityMeasure P] (ht : t ∈ Set.Icc 0 T)
    (hmon : MonotonicityH1 P T gen G α β₁ β₂) (hlip : LipschitzH1 P T gen L) (x : Vec n) :
    β₂ * ‖Matrix.toEuclideanLin G x‖ ≤ 2 * L * ‖x‖ := by
  set θ₁ : Triple n m d := Triple.mk x 0 0
  have hθ : θ₁ - Triple.mk 0 0 0 = Triple.mk x 0 0 := by
    rw [Triple.mk_sub]; simp
  have hnorm : ‖θ₁‖ = ‖x‖ := by
    have h := Triple.norm_sq_mk x (0 : Vec m) (0 : Mat m d)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hL0 : Mat.leftMul G.transpose (0 : Mat m d) = 0 := by
    have h0 : Mat.toMatrix (0 : Mat m d) = 0 := by ext i j; rfl
    ext q; simp [Mat.leftMul, Mat.ofMatrix, h0]
  have hmono := hmon.coeff t ht (fun _ => x) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (memLp_const _) (memLp_const _) (memLp_const _) (memLp_const _)
    (memLp_const _) (memLp_const _)
  simp only [sub_self, map_zero, inner_zero_right, integral_zero, zero_add, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    integral_const, probReal_univ, one_smul, hL0] at hmono
  set u := Matrix.toEuclideanLin G x
  have hbound : ∫ ω, ⟪gen.f ω t θ₁ (law P fun _ => θ₁)
      - gen.f ω t (Triple.mk 0 0 0) (law P fun _ => Triple.mk 0 0 0), u⟫_ℝ ∂P
      ≤ 2 * L * ‖x‖ * ‖u‖ := by
    refine integral_le_of_ae_le_of_nonneg (by have := hlip.nonneg; positivity) ?_
    filter_upwards [hlip.ae] with ω hω
    refine (real_inner_le_norm _ _).trans ?_
    gcongr
    have h := norm_sub_le_of_isLipschitzW2_const (P := P) hlip.nonneg ((hω.1 t ht).2.2)
      θ₁ (Triple.mk 0 0 0)
    rwa [hθ, hnorm] at h
  have hneg : ∫ ω, ⟪-gen.f ω t θ₁ (law P fun _ => θ₁)
      + gen.f ω t (Triple.mk 0 0 0) (law P fun _ => Triple.mk 0 0 0), u⟫_ℝ ∂P
      = -∫ ω, ⟪gen.f ω t θ₁ (law P fun _ => θ₁)
      - gen.f ω t (Triple.mk 0 0 0) (law P fun _ => Triple.mk 0 0 0), u⟫_ℝ ∂P := by
    rw [← integral_neg]
    congr 1 with ω
    rw [← inner_neg_left, neg_sub, neg_add_eq_sub]
  rw [hneg] at hmono
  have hβ := hmon.constants.beta₂_nonneg
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu, mul_zero]; have := hlip.nonneg; positivity
  · have : β₂ * ‖u‖ * ‖u‖ ≤ 2 * L * ‖x‖ * ‖u‖ := by nlinarith
    exact le_of_mul_le_mul_right this hu

/-- Under (H.1)(1) and (H.1)(2) at a time `t ∈ [0, T]`, `β₁ |Gᵀy| ≤ 2L |y|` for every `y ∈ ℝ^m`. -/
lemma beta₁_mul_norm_le [IsProbabilityMeasure P] (ht : t ∈ Set.Icc 0 T)
    (hmon : MonotonicityH1 P T gen G α β₁ β₂) (hlip : LipschitzH1 P T gen L) (y : Vec m) :
    β₁ * ‖Matrix.toEuclideanLin G.transpose y‖ ≤ 2 * L * ‖y‖ := by
  set θ₁ : Triple n m d := Triple.mk 0 y 0
  have hθ : θ₁ - Triple.mk 0 0 0 = Triple.mk 0 y 0 := by
    rw [Triple.mk_sub]; simp
  have hnorm : ‖θ₁‖ = ‖y‖ := by
    have h := Triple.norm_sq_mk (0 : Vec n) y (0 : Mat m d)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, add_zero] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hL0 : Mat.leftMul G.transpose (0 : Mat m d) = 0 := by
    have h0 : Mat.toMatrix (0 : Mat m d) = 0 := by ext i j; rfl
    ext q; simp [Mat.leftMul, Mat.ofMatrix, h0]
  have hmono := hmon.coeff t ht (fun _ => 0) (fun _ => 0) (fun _ => y) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (memLp_const _) (memLp_const _) (memLp_const _) (memLp_const _)
    (memLp_const _) (memLp_const _)
  simp only [sub_self, map_zero, inner_zero_right, integral_zero, add_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    integral_const, probReal_univ, one_smul, hL0, mul_zero] at hmono
  set v := Matrix.toEuclideanLin G.transpose y
  have hbound : -∫ ω, ⟪gen.b ω t θ₁ (law P fun _ => θ₁)
      - gen.b ω t (Triple.mk 0 0 0) (law P fun _ => Triple.mk 0 0 0), v⟫_ℝ ∂P
      ≤ 2 * L * ‖y‖ * ‖v‖ := by
    rw [← integral_neg]
    refine integral_le_of_ae_le_of_nonneg (by have := hlip.nonneg; positivity) ?_
    filter_upwards [hlip.ae] with ω hω
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    gcongr
    have h := norm_sub_le_of_isLipschitzW2_const (P := P) hlip.nonneg ((hω.1 t ht).1)
      θ₁ (Triple.mk 0 0 0)
    rwa [hθ, hnorm] at h
  have hβ := hmon.constants.beta₁_nonneg
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]; have := hlip.nonneg; positivity
  · have : β₁ * ‖v‖ * ‖v‖ ≤ 2 * L * ‖y‖ * ‖v‖ := by nlinarith
    exact le_of_mul_le_mul_right this hv

/-- A bound `β |A w| ≤ C |w|` for all `w`, with `β, C ≥ 0`, gives `β ‖A‖ ≤ C` for the spectral
norm. -/
lemma mul_specNorm_le_of_forall {k l : ℕ} {A : Matrix (Fin k) (Fin l) ℝ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (h : ∀ w, β * ‖Matrix.toEuclideanLin A w‖ ≤ C * ‖w‖) :
    β * specNorm A ≤ C := by
  rcases hβ.eq_or_lt with hβ0 | hβ0
  · rw [← hβ0, zero_mul]; exact hC
  · have hle : specNorm A ≤ C / β := by
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC hβ) fun w => ?_
      rw [LinearMap.coe_toContinuousLinearMap', div_mul_eq_mul_div, le_div_iff₀ hβ0, mul_comm]
      exact h w
    calc β * specNorm A ≤ β * (C / β) := by gcongr
      _ = C := by field_simp

/-- Under (H.1)(1) and (H.1)(2) on `[0, T]` with `0 ≤ T`, the constants satisfy
`β₂ ‖G‖ ≤ 2L` for the spectral norm of `G`. -/
theorem beta₂_mul_specNorm_le [IsProbabilityMeasure P] (hT : 0 ≤ T)
    (hmon : MonotonicityH1 P T gen G α β₁ β₂) (hlip : LipschitzH1 P T gen L) :
    β₂ * specNorm G ≤ 2 * L :=
  mul_specNorm_le_of_forall hmon.constants.beta₂_nonneg (by have := hlip.nonneg; positivity)
    (beta₂_mul_norm_le (d := d) ⟨le_rfl, hT⟩ hmon hlip)

/-- Under (H.1)(1) and (H.1)(2) on `[0, T]` with `0 ≤ T`, the constants satisfy
`β₁ ‖Gᵀ‖ ≤ 2L` for the spectral norm of `Gᵀ`. -/
theorem beta₁_mul_specNorm_le [IsProbabilityMeasure P] (hT : 0 ≤ T)
    (hmon : MonotonicityH1 P T gen G α β₁ β₂) (hlip : LipschitzH1 P T gen L) :
    β₁ * specNorm G.transpose ≤ 2 * L :=
  mul_specNorm_le_of_forall hmon.constants.beta₁_nonneg (by have := hlip.nonneg; positivity)
    (beta₁_mul_norm_le (d := d) ⟨le_rfl, hT⟩ hmon hlip)

end MVFBSDE
