/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.BrownianTerminal

/-!
# A deterministic solution of (1.1) for the linear generator

A concrete instance of (1.1) for witnesses; no statement of the paper is proved here. For the
linear generator in dimension one (`b = -y`, `σ = -z`, `f = x`, `g = x`) and the initial value
`ξ₀ = e₁`, the triple `X_t = Y_t = e^{-t} e₁`, `Z = 0` solves (1.1) on every Brownian setting
(`decaySolution_solves`). It has the decoupling fields `𝒰(t, x, μ) = x` and `𝒱 = 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The process `t ↦ e^{-t} e₁`, the same for every sample point. -/
def decay (t : ℝ) (_ : Ω) : Vec 1 := Real.exp (-t) • unitVec

/-- The constant initial value `e₁`. -/
def decayInit : Ω → Vec 1 := fun _ => unitVec

lemma integral_exp_neg_Icc {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Set.Icc a b, Real.exp (-s) = Real.exp (-a) - Real.exp (-b) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]

omit [MeasurableSpace Ω] in
lemma integral_decay_Icc {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    ∫ s in Set.Icc a b, decay s ω = (Real.exp (-a) - Real.exp (-b)) • unitVec := by
  simp only [decay]
  rw [integral_smul_const, integral_exp_neg_Icc hab]

omit [MeasurableSpace Ω] in
lemma continuous_decay (ω : Ω) : Continuous fun t => decay (Ω := Ω) t ω :=
  (Real.continuous_exp.comp continuous_neg).smul continuous_const

variable (S : BrownianSetting P 1) (T : ℝ)

lemma inM2_decay : InM2 P S.filtration T (decay (Ω := Ω)) where
  adapted _ _ := stronglyMeasurable_const
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_snd).smul_const
      _).indicator (measurableSet_snd_Icc T)
  sq_integrable := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖decay (Ω := Ω) s ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ _ : Ω, ∫⁻ _ in Set.Icc 0 T, 1 ∂volume ∂P := by
          refine lintegral_mono fun ω => setLIntegral_mono measurable_const fun s hs => ?_
          rw [decay, enorm_smul_unitVec, Real.enorm_eq_ofReal (Real.exp_pos _).le]
          refine pow_le_one₀ zero_le ?_
          exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hs.1))
      _ < ∞ := by
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul,
            measure_univ, mul_one]
          exact ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure P] in
lemma sigma_decaySolution :
    (fun s ω => (linearGenerator Ω 1).σ ω s
      (tripleProcess (decay (Ω := Ω)) decay (fun _ _ => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (decay (Ω := Ω)) decay (fun _ _ => (0 : Mat 1 1)) s))) =
      fun _ _ => 0 := by
  funext s ω
  simp [linearGenerator, tripleProcess]

/-- The triple `X_t = Y_t = e^{-t} e₁`, `Z = 0` solves (1.1) for the linear generator with
`ξ₀ = e₁`. -/
theorem decaySolution_solves :
    SolvesMVFBSDE S T decayInit (linearGenerator Ω 1) decay decay fun _ _ => 0 := by
  have hσmem : IsItoIntegrand P S.filtration T fun s ω => (linearGenerator Ω 1).σ ω s
      (tripleProcess (decay (Ω := Ω)) decay (fun _ _ => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (decay (Ω := Ω)) decay (fun _ _ => (0 : Mat 1 1)) s)) := by
    rw [sigma_decaySolution]; exact Acceptance.isItoIntegrand_zero _ _
  have hZ : IsItoIntegrand P S.filtration T fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1) :=
    Acceptance.isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_decay S T
      Y_mem := inM2_decay S T
      Z_mem := hZ
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by
        simp only [linearGenerator, tripleProcess, Triple.y_mk]
        exact (continuous_decay ω).neg.integrableOn_Icc
      f_integrable := ae_of_all _ fun ω => by
        simp only [linearGenerator, tripleProcess, Triple.x_mk]
        exact (continuous_decay ω).integrableOn_Icc
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · filter_upwards [Acceptance.itoIntegral_ae_zero S hσmem
      (fun s ω => congrFun (congrFun (sigma_decaySolution (P := P)) s) ω) t] with ω hω
    rw [hω]
    simp only [linearGenerator, tripleProcess, Triple.y_mk, integral_neg]
    rw [integral_decay_Icc ht.1]
    simp only [decayInit, decay, Real.exp_zero, neg_zero, Pi.zero_apply, add_zero]
    module
  · filter_upwards [Acceptance.itoIntegral_ae_zero S hZ (fun _ _ => rfl) t,
      Acceptance.itoIntegral_ae_zero S hZ (fun _ _ => rfl) T] with ω ht' hT'
    rw [ht', hT']
    simp only [linearGenerator, tripleProcess, Triple.x_mk]
    rw [integral_decay_Icc ht.2]
    simp only [decay, Pi.zero_apply, sub_zero]
    module

omit [IsProbabilityMeasure P] in
/-- The decoupling fields of the solution `decay`: `Y_t = 𝒰(t, X_t, ℙ_{X_t})` with
`𝒰(t, x, μ) = x`, and `Z_t = 𝒱(t, X_t, ℙ_{X_t})` with `𝒱 = 0`. -/
lemma decay_decoupling :
    (∀ t ∈ Set.Icc 0 T, decay t =ᵐ[P] fun ω =>
      (fun (_ : ℝ) (x : Vec 1) (_ : Measure (Vec 1)) => x) t (decay t ω) (law P (decay t))) ∧
    (∀ t ∈ Set.Icc 0 T, (fun (_ : Ω) => (0 : Mat 1 1)) =ᵐ[P] fun ω =>
      (fun (_ : ℝ) (_ : Vec 1) (_ : Measure (Vec 1)) => (0 : Mat 1 1)) t (decay t ω)
        (law P (decay t))) :=
  ⟨fun _ _ => ae_of_all _ fun _ => rfl, fun _ _ => ae_of_all _ fun _ => rfl⟩

end MVFBSDE
