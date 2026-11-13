/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Introduction
import MVFBSDE.Examples.LinearGenerator
import MVFBSDE.Examples.TwoCoins

/-!
# The Introduction's claim that the scheme need not have a solution triple

`intro_no_triple_solution`, on two coins (`twoCoins`, `twoCoinsFiltration`, `T = N = 1`) with
the walk `W_1 = (ε₁, ε₂)` in `ℝ²`, which lacks the representation property
(`twoCoins_not_representable`), `n = m = 1`, `ξ₀ = 0`, and the generator `b = -y`, `σ = -z`,
`f = x`, `g(ω, x) = x + ε₁ ε₂`. A solution triple would have `X_0, Y_0, Z_0` constant (the
σ-algebra at time `0` is trivial), and the three equations of (2.1) at the four outcomes force
`ε₁ ε₂ = 2(Y_0 - X_0) + 2 Z_0 (ε₁, ε₂)`, an affine function of the signs; it is not one.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {k d : ℕ}

/-- The generator in dimensions `n = m = k` with `b(ω, t, x, y, z, μ) = -y`,
`σ(ω, t, x, y, z, μ) = -z`, `f(ω, t, x, y, z, μ) = x` and `g(ω, x, ν) = x + h(ω)`. -/
def shiftGenerator (h : Ω → Vec k) : Generator Ω k k d where
  b _ _ θ _ := -θ.y
  σ _ _ θ _ := -θ.z
  f _ _ θ _ := θ.x
  g ω x _ := x + h ω

variable {h : Ω → Vec k}

lemma shiftGenerator_isMeasurable (hh : Measurable h) (T : ℝ) :
    (shiftGenerator (d := d) h).IsMeasurable (m0 := m0) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ _ _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd.add (hh.comp measurable_fst)

lemma shiftGenerator_isAdapted (𝓕 : Filtration ℝ m0) (T : ℝ)
    (hh : StronglyMeasurable[𝓕 T] h) : (shiftGenerator (d := d) h).IsAdapted 𝓕 T where
  b t _ _ _ := (Triple.continuous_y.measurable.comp
    (@measurable_snd _ _ (𝓕 t) _)).neg
  σ t _ _ _ := (Triple.continuous_z.measurable.comp
    (@measurable_snd _ _ (𝓕 t) _)).neg
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := (@measurable_snd _ _ (𝓕 T) _).add (hh.measurable.comp (@measurable_fst _ _ (𝓕 T) _))

lemma shiftGenerator_monotone (P : Measure Ω) (T : ℝ) :
    MonotonicityH1 P T (shiftGenerator (d := d) h) 1 1 1 1 where
  constants := monotonicityConstants_one
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [shiftGenerator, Triple.x_mk, Triple.y_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one]
    have hY : ∀ ω, ⟪-Y₁ ω - -Y₂ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hZ : ∀ ω, ⟪-Z₁ ω - -Z₂ ω, Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [neg_sub_neg, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hY, hZ, hX, integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [shiftGenerator, add_sub_add_right_eq_sub, toEuclideanLin_one_apply,
      real_inner_self_eq_norm_sq, one_mul, le_refl]

lemma shiftGenerator_lipschitz (P : Measure Ω) (T : ℝ) :
    LipschitzH1 P T (shiftGenerator (d := d) h) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [shiftGenerator, neg_sub_neg, norm_sub_rev (θ₂.y), Triple.y_sub] at *
      linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [shiftGenerator, neg_sub_neg, norm_sub_rev (θ₂.z), Triple.z_sub] at *
      linarith
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [shiftGenerator, Triple.x_sub] at *
      linarith
    · have := hW ν₁ ν₂
      simp only [shiftGenerator, add_sub_add_right_eq_sub]
      linarith

lemma shiftGenerator_integrable (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    {ξ₀ : Ω → Vec k} (hξ₀ : MemL2At P (𝓕 0) ξ₀) (hh : MemL2At P (𝓕 T) h) :
    IntegrabilityH1 P 𝓕 T ξ₀ (shiftGenerator (d := d) h) where
  init := hξ₀
  coeff :=
    { b := fun _ _ => by
        simpa [shiftGenerator] using (memL2At_zero (P := P) (m := 𝓕 _))
      σ := fun _ _ => by
        simpa [shiftGenerator] using (memL2At_zero (P := P) (m := 𝓕 _))
      f := fun _ _ => by
        simpa [shiftGenerator] using (memL2At_zero (P := P) (m := 𝓕 _))
      g := by simpa [shiftGenerator] using hh }

/-- `shiftGenerator h` satisfies (H.1) with `G = I_k` and `α = β₁ = β₂ = L = 1`. -/
theorem shiftGenerator_assumptionH1 (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    {ξ₀ : Ω → Vec k} (hξ₀ : MemL2At P (𝓕 0) ξ₀) (hh : MemL2At P (𝓕 T) h)
    (hhm : Measurable h) :
    AssumptionH1 P 𝓕 T ξ₀ (shiftGenerator (d := d) h) 1 1 1 1 1 where
  measurable := shiftGenerator_isMeasurable hhm T
  monotone := shiftGenerator_monotone P T
  lipschitz := shiftGenerator_lipschitz P T
  integrable := shiftGenerator_integrable P 𝓕 T hξ₀ hh

/-- The product `ε₁ ε₂` of the signs of two coins, in `ℝ¹`. -/
def twoCoinsSignProd (x : TwoCoins) : Vec 1 :=
  EuclideanSpace.single 0 (boolSign x.1 * boolSign x.2)

end MVFBSDE

namespace MVFBSDE.Acceptance

/-- The Introduction (arXiv v3, l. 700–703), `intro_no_triple_solution`. -/
theorem intro_no_triple_solution : PaperSpec.intro_no_triple_solution := by
  have hT1 : twoCoinsFiltration 1 = ⊤ := by simp [twoCoinsFiltration_apply]
  refine ⟨1, 1, 2, one_pos, one_pos, two_pos, 1, one_pos, 1, le_rfl, TwoCoins, inferInstance,
    twoCoins, inferInstance, inferInstance, twoCoinsFiltration, inferInstance,
    fun t _ hA => twoCoinsFiltration_null t hA, twoCoinsWalk,
    isDrivingMartingale_twoCoinsWalk,
    ⟨twoCoinsProd, twoCoinsProd_adaptedL2, isGridMartingale_twoCoinsProd,
      twoCoins_not_representable⟩,
    0, shiftGenerator twoCoinsSignProd, 1, 1, 1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact shiftGenerator_assumptionH1 _ _ _ memL2At_zero
      ⟨hT1 ▸ stronglyMeasurable_top_twoCoins _, memLp_twoCoins _ 2⟩ (measurable_of_finite _)
  · exact shiftGenerator_isAdapted _ _ (hT1 ▸ stronglyMeasurable_top_twoCoins _)
  · exact (Triple.continuous_y.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).neg
  · exact (Triple.continuous_z.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).neg
  · exact Triple.continuous_x.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact (measurable_fst.comp measurable_snd).add
      ((measurable_of_finite twoCoinsSignProd).comp measurable_fst)
  rintro ⟨X, Y, Z, hin, hsol⟩
  have hb : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] {V : TwoCoins → E},
      StronglyMeasurable[twoCoinsFiltration (gridTime 1 1 ((0 : Fin 2) : ℕ))] V →
      ∃ c, V = fun _ => c := by
    intro E _ _ _ _ V hV
    rw [Fin.val_zero, twoCoinsFiltration_gridTime_zero] at hV
    exact stronglyMeasurable_bot_iff.1 hV
  obtain ⟨cx, hcx⟩ := hb (V := X 0) (hin.X 0).1
  obtain ⟨cy, hcy⟩ := hb (V := Y 0) (hin.Y 0).1
  obtain ⟨cz, hcz⟩ := hb (V := Z 0) (hin.Z 0).1
  have hf := twoCoins_ae_iff.1 (hsol.forward 0)
  have hbk := twoCoins_ae_iff.1 (hsol.backward 0)
  have ht := twoCoins_ae_iff.1 hsol.terminal
  have key : ∀ x : TwoCoins, boolSign x.1 * boolSign x.2
      = 2 * (cy 0 - cx 0) + 2 * (cz (0, 0) * boolSign x.1 + cz (0, 1) * boolSign x.2) := by
    intro x
    have e1 := congrArg (fun v : Vec 1 => v 0) (hf x)
    have e2 := congrArg (fun v : Vec 1 => v 0) (hbk x)
    have e3 := congrArg (fun v : Vec 1 => v 0) (ht x)
    simp [increment, Tuple.ofTriple, Tuple.Θ, shiftGenerator, twoCoinsSignProd, hcx, hcy, hcz,
      Mat.mulVec_apply, Fin.sum_univ_two, stepSize] at e1 e2 e3
    linarith
  have k1 := key (true, true)
  have k2 := key (true, false)
  have k3 := key (false, true)
  have k4 := key (false, false)
  simp only [boolSign_true, boolSign_false] at k1 k2 k3 k4
  linarith

end MVFBSDE.Acceptance
