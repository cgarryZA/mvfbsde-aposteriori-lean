/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ItoIntegralOn

/-!
# The Itô integral on `[0, T]` is closed under `L²` limits

For a finite-horizon setting `S`, the Itô integral of `IsMatItoIntegralAt` is a contraction from
`ℳ²(0, T)` to `L²(P)`: `𝔼|J₁ - J₂|² ≤ 𝔼 ∫_0^T |H₁ - H₂|² ds` when `J_i = ∫_0^t H_i dW`
(`lintegral_sq_sub_le_of_isMatItoIntegralAt`). Hence if `H_j → H` in `L²(dt ⊗ dP)` on `[0, T]`,
`J_j = ∫_0^t H_j dW` and `J_j → J` in `L²(P)` with `J` almost everywhere strongly measurable,
then `J = ∫_0^t H dW` (`isMatItoIntegralAt_of_tendsto`).

* `ofReal_integral_le_lintegral_ofReal`: `ofReal (∫ f) ≤ ∫⁻ ofReal f` for `f ≥ 0`.
* `ae_eq_of_lintegral_sq_tendsto`: two `L²` limits of one sequence agree almost everywhere.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MVFBSDE

set_option linter.unusedSectionVars false

/-- `ofReal (∫ f) ≤ ∫⁻ ofReal f` for a nonnegative real function. -/
lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  calc ENNReal.ofReal (∫ a, f a ∂μ) ≤ ‖∫ a, f a ∂μ‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ a, ‖f a‖ₑ ∂μ := enorm_integral_le_lintegral_enorm f
    _ = ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
        refine lintegral_congr fun a => ?_
        rw [Real.enorm_eq_ofReal (hf a)]

/-- Two `L²` limits of one sequence agree almost everywhere. -/
lemma ae_eq_of_lintegral_sq_tendsto {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {u : ℕ → Ω → E} {f g : Ω → E}
    (hu : ∀ n, AEStronglyMeasurable (u n) P) (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P)
    (hfl : Tendsto (fun n => ∫⁻ ω, ‖u n ω - f ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (hgl : Tendsto (fun n => ∫⁻ ω, ‖u n ω - g ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) : f =ᵐ[P] g := by
  have hle : ∀ n, ∫⁻ ω, ‖f ω - g ω‖ₑ ^ 2 ∂P ≤
      2 * (∫⁻ ω, ‖u n ω - f ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖u n ω - g ω‖ₑ ^ 2 ∂P) := by
    intro n
    have hm : AEMeasurable (fun ω => ‖u n ω - f ω‖ₑ ^ 2) P :=
      ((hu n).sub hf).enorm.pow_const 2
    rw [← lintegral_add_left' hm, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun ω => ?_
    calc ‖f ω - g ω‖ₑ ^ 2 ≤ (‖u n ω - f ω‖ₑ + ‖u n ω - g ω‖ₑ) ^ 2 := by
          gcongr
          calc ‖f ω - g ω‖ₑ = ‖(u n ω - g ω) - (u n ω - f ω)‖ₑ := by congr 1; abel
            _ ≤ ‖u n ω - g ω‖ₑ + ‖u n ω - f ω‖ₑ := enorm_sub_le
            _ = _ := add_comm _ _
      _ ≤ 2 * (‖u n ω - f ω‖ₑ ^ 2 + ‖u n ω - g ω‖ₑ ^ 2) := ennreal_add_sq_le _ _
  have hlim : Tendsto (fun n => 2 * (∫⁻ ω, ‖u n ω - f ω‖ₑ ^ 2 ∂P +
      ∫⁻ ω, ‖u n ω - g ω‖ₑ ^ 2 ∂P)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (hfl.add hgl) (Or.inr ENNReal.ofNat_ne_top)
      (a := (2 : ℝ≥0∞))
    simpa using this
  have h0 : ∫⁻ ω, ‖f ω - g ω‖ₑ ^ 2 ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) bot_le
  have hm : AEMeasurable (fun ω => ‖f ω - g ω‖ₑ ^ 2) P := (hf.sub hg).enorm.pow_const 2
  rw [lintegral_eq_zero_iff' hm] at h0
  filter_upwards [h0] with ω hω
  simpa [sub_eq_zero] using hω

namespace Bridges

namespace BrownianSettingOn

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d)

/-- **The Itô integral on `[0, T]` is a contraction.** For `H₁, H₂ ∈ ℳ²(0, T)` and
`J_i = ∫_0^t H_i dW` at `t ∈ [0, T]`, `𝔼|J₁ - J₂|² ≤ 𝔼 ∫_0^T |H₁ - H₂|² ds`. -/
theorem lintegral_sq_sub_le_of_isMatItoIntegralAt (hT : 0 < T) {k : ℕ}
    {H₁ H₂ : ℝ → Ω → Mat k d} (hH₁ : InM2 P S.filtration T H₁) (hH₂ : InM2 P S.filtration T H₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {J₁ J₂ : Ω → Vec k}
    (hJ₁ : IsMatItoIntegralAt P S.filtration T S.W H₁ t J₁)
    (hJ₂ : IsMatItoIntegralAt P S.filtration T S.W H₂ t J₂) :
    ∫⁻ ω, ‖J₁ ω - J₂ ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖H₁ s ω - H₂ s ω‖ₑ ^ 2 ∂volume ∂P := by
  obtain ⟨K₁, -, hK₁⟩ := S.exists_inM2_isMatItoIntegralAt hT hH₁
  obtain ⟨K₂, -, hK₂⟩ := S.exists_inM2_isMatItoIntegralAt hT hH₂
  have e₁ := S.isMatItoIntegralAt_unique hT hH₁ ht hJ₁ (hK₁ t ht)
  have e₂ := S.isMatItoIntegralAt_unique hT hH₂ ht hJ₂ (hK₂ t ht)
  have hiso := (S.hasPolarisedIsometryOn_sub hT (1 : Matrix (Fin k) (Fin k) ℝ) hH₁ hH₂ hH₁ hH₂
    hK₁ hK₂ hK₁ hK₂).isometry t ht.1 ht.2
  simp only [toEuclideanLin_one_apply, Mat.leftMul_one, real_inner_self_eq_norm_sq] at hiso
  have hM : MemLp (fun ω => K₁ t ω - K₂ t ω) 2 P :=
    (S.memLp_of_isMatItoIntegralAt hT hH₁ ht (hK₁ t ht)).sub
      (S.memLp_of_isMatItoIntegralAt hT hH₂ ht (hK₂ t ht))
  have hint : Integrable (fun ω => ‖K₁ t ω - K₂ t ω‖ ^ 2) P := hM.integrable_norm_pow two_ne_zero
  have hL : ∫⁻ ω, ‖J₁ ω - J₂ ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖K₁ t ω - K₂ t ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [e₁, e₂] with ω h1 h2
    rw [h1, h2, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hL, hiso]
  refine (ofReal_integral_le_lintegral_ofReal fun ω =>
    setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity).trans ?_
  refine lintegral_mono fun ω => ?_
  refine (ofReal_integral_le_lintegral_ofReal fun _ => by positivity).trans ?_
  refine (lintegral_mono_set (Set.Icc_subset_Icc_right ht.2)).trans_eq' ?_
  refine lintegral_congr fun s => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Closedness of the Itô integral on `[0, T]` under `L²` limits.** If `H_j → H` in
`L²(dt ⊗ dP)` on `[0, T]`, `J_j = ∫_0^t H_j dW` and `J_j → J` in `L²(P)` with `J` almost
everywhere strongly measurable, then `J = ∫_0^t H dW`. -/
theorem isMatItoIntegralAt_of_tendsto (hT : 0 < T) {k : ℕ} {H : ℕ → ℝ → Ω → Mat k d}
    {H' : ℝ → Ω → Mat k d} {J : ℕ → Ω → Vec k} {J' : Ω → Vec k} {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hH : ∀ j, InM2 P S.filtration T (H j))
    (hH' : InM2 P S.filtration T H')
    (hJ : ∀ j, IsMatItoIntegralAt P S.filtration T S.W (H j) t (J j))
    (hHl : Tendsto (fun j => ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖H j s ω - H' s ω‖ₑ ^ 2 ∂volume ∂P)
      atTop (𝓝 0))
    (hJl : Tendsto (fun j => ∫⁻ ω, ‖J j ω - J' ω‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (hJ'm : AEStronglyMeasurable J' P) :
    IsMatItoIntegralAt P S.filtration T S.W H' t J' := by
  obtain ⟨J'', hJ''⟩ := S.exists_isMatItoIntegralAt hT hH' ht
  have hl'' : Tendsto (fun j => ∫⁻ ω, ‖J j ω - J'' ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHl (fun _ => bot_le)
      fun j => S.lintegral_sq_sub_le_of_isMatItoIntegralAt hT (hH j) hH' ht (hJ j) hJ''
  exact isMatItoIntegralAt_congr_ae hJ'' (ae_eq_of_lintegral_sq_tendsto
    (fun j => aestronglyMeasurable_of_isMatItoIntegralAt (hJ j)) hJ'm
    (aestronglyMeasurable_of_isMatItoIntegralAt hJ'') hJl hl'')

end BrownianSettingOn

end Bridges

end MVFBSDE
