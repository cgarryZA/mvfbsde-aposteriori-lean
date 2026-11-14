/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5
import MVFBSDEContinuous.Examples5.LQGeneralControl
import MVFBSDEContinuous.Examples5.CuckerSmaleConverse
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDEContinuous.Acceptance.Section4Witnesses

/-!
# The explicit solution of (5.1) for `c_g ≥ 0`, and the reduction of (5.8)

Proofs of `lq_decouple_nonneg_cg`, `lq_mean_Y_nonneg_cg` and `lq_Z_nonneg_cg` of
`MVFBSDEContinuous.PaperSpec.Section5` (lines 3310–3338 of arXiv v3, with `c_g ≥ 0`, under which
the denominators of `η` and `η̄` do not vanish on `[0, T]`).

The proof of `cs_reduction` (lines 4006–4013): for `β = 0`, `(V, Y², Z²)` of every solution of
(5.8) solves `csReduced` (`cs_reduction_solves`).
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.Acceptance

/-- The affine decoupling field (5.2) (lines 3310–3322), for `c_g ≥ 0`: every solution of (5.1)
satisfies `Y_t = η_t X_t + ξ_t` almost surely, for every `t ∈ [0, T]`. -/
theorem lq_decouple_nonneg_cg : PaperSpec.lq_decouple_nonneg_cg := by
  intro x0 T cα s cx h cg _ _ hcα _ hcx _ hcg Ω _ P _ S X Y Z hsol t ht
  exact lq_decouple_of_nonneg hsol hcα hcx hcg ht

/-- The mean of `Y` (lines 3323–3334), for `c_g ≥ 0`: every solution of (5.1) satisfies
`𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α) ∫_0^t η̄}` for every `t ∈ [0, T]`. -/
theorem lq_mean_Y_nonneg_cg : PaperSpec.lq_mean_Y_nonneg_cg := by
  intro x0 T cα s cx h cg _ _ hcα _ hcx _ hcg Ω _ P _ S X Y Z hsol t ht
  exact lq_mean_Y_of_nonneg hsol hcα hcx hcg ht

/-- The control of (5.1) (lines 3335–3338), for `c_g ≥ 0`: every solution of (5.1) has
`Z_t = σ η_t`, `dt ⊗ dP`-almost everywhere on `[0, T] × Ω`. -/
theorem lq_Z_nonneg_cg : PaperSpec.lq_Z_nonneg_cg := by
  intro x0 T cα s cx h cg _ hT hcα _ hcx _ hcg Ω _ P _ S X Y Z hsol
  exact lq_Z_of_nonneg hsol hT hcα hcx hcg

theorem cs_reduction : PaperSpec.cs_reduction := by
  intro n _ T _ γ _ σ Ω _ P _ S x0 v0 _ _ X Y Z hsol
  exact cs_reduction_solves hsol

/-- The first half of the solution formulas (5.11) (lines 3994–4004): for `β = 0` and a solution
`a` of the Riccati problem of (5.11), every solution of (5.8) has `Y²_t = a_t (V_t - 𝔼[V_t])`
almost surely, for every `t ∈ [0, T]`. -/
theorem cs_3d_Y2 :
    ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ a : ℝ → ℝ, IsCsRiccati γ T a →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ (X Y : ℝ → Ω → Vec (n + n)) (Z : ℝ → Ω → Mat (n + n) n),
      SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
          sndHalf (Y t ω) = a t • (sndHalf (X t ω) - ∫ ω', sndHalf (X t ω') ∂P) := by
  intro n _ T _ γ _ σ a ha Ω _ P _ S x0 v0 _ hv0 X Y Z hsol t ht
  exact csReduced_decouple (cs_reduction_solves hsol) hv0 ha ht

theorem cs_3d : PaperSpec.cs_3d := by
  intro n hn T hT γ hγ σ a ha Ω _ P _ S x0 v0 hx0 hv0 X Y Z hsol
  refine ⟨cs_3d_Y2 n hn T hT γ hγ σ a ha Ω P S x0 v0 hx0 hv0 X Y Z hsol, ?_⟩
  filter_upwards [csReduced_Z (cs_reduction_solves hsol) hv0 hT ha] with p hp i k
  exact hp i k

/-! ### Witnesses -/

section Witnesses

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `σ = 0` and `x_0 = v_0 = 0`, the zero triple solves (5.8) with `β = 0`. -/
lemma cs_solves_zero (S : BrownianSetting P 1) (T γ : ℝ) :
    SolvesMVFBSDE S T (csInit (fun _ => (0 : Vec 1)) fun _ => 0) (csGenerator Ω 1 0 γ 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have hσ : (fun s ω => (csGenerator Ω 1 0 γ 0).σ ω s
      (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s ω)
      (law P (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s))) = fun _ _ => 0 := by
    funext s ω
    ext ⟨r, c⟩
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      simp [csGenerator, csDiffusion, Mat.ofMatrix, -Fin.natAdd_eq_addNat]
  have hσmem : IsItoIntegrand P S.filtration T fun s ω => (csGenerator Ω 1 0 γ 0).σ ω s
      (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s ω)
      (law P (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s)) := by
    rw [hσ]; exact isItoIntegrand_zero _ _
  have hlaw : ∀ s, law P (tripleProcess (fun _ _ => (0 : Vec (1 + 1)))
      (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Mat (1 + 1) 1)) s)
      = Measure.dirac (Triple.mk 0 0 0) := fun s => law_const _
  have hb : ∀ s ω, (csGenerator Ω 1 0 γ 0).b ω s
      (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s ω)
      (law P (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s)) = 0 := fun s ω => by
    rw [hlaw]; simp [csGenerator, tripleProcess, csKernel_zero, integral_dirac]
  have hf : ∀ s ω, (csGenerator Ω 1 0 γ 0).f ω s
      (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s ω)
      (law P (tripleProcess (fun _ _ => (0 : Vec (1 + 1))) (fun _ _ => (0 : Vec (1 + 1)))
        (fun _ _ => (0 : Mat (1 + 1) 1)) s)) = 0 := fun s ω => by
    rw [hlaw]
    exact csGenerator_f_dirac 0 γ 0 ω s 0 0
  refine
    { X_mem := inM2_zero _ _
      Y_mem := inM2_zero _ _
      Z_mem := isItoIntegrand_zero _ _
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by simp only [hb]; exact integrableOn_zero
      f_integrable := ae_of_all _ fun ω => by simp only [hf]; exact integrableOn_zero
      forward := fun t _ => ?_
      backward := fun t _ => ?_ }
  · filter_upwards [itoIntegral_ae_zero S hσmem (fun s ω => congrFun (congrFun hσ s) ω) t]
      with ω hω
    rw [hω]
    simp only [hb, integral_zero, Pi.zero_apply, add_zero, csInit, pairVec_zero]
  · filter_upwards [itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T)
        (fun _ _ => rfl) t,
      itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T) (fun _ _ => rfl) T]
      with ω hω hωT
    rw [hω, hωT]
    simp only [hf, integral_zero, Pi.zero_apply, sub_zero, add_zero]
    simp [csGenerator, law_const, integral_dirac]

/-- The Riccati problem of (5.11) for `γ = 1/3`, `T = 1` has the solution
`a_t = (2/3 + 2q_t)/(1 - q_t)`, `q_t = e^{-4(1-t)}/3`. -/
lemma isCsRiccati_third : IsCsRiccati (1 / 3) 1
    fun t => (2 / 3 + 2 * (Real.exp (-4 * (1 - t)) / 3)) / (1 - Real.exp (-4 * (1 - t)) / 3) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have hE : HasDerivAt (fun t => Real.exp (-4 * (1 - t)))
        (Real.exp (-4 * (1 - t)) * 4) t := by
      have := ((hasDerivAt_id t).const_sub 1).const_mul (-4)
      simpa using this.exp
    set E := Real.exp (-4 * (1 - t))
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.2])
    have hd : 1 - E / 3 ≠ 0 := by linarith [Real.exp_pos (-4 * (1 - t))]
    have h := ((hE.div_const 3).const_mul 2 |>.const_add (2 / 3)).div
      ((hE.div_const 3).const_sub 1) hd
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have hEe : Real.exp (-4 * (1 - t)) = E := rfl
    simp only [hEe]
    have hd' : 3 - E ≠ 0 := by intro h0; apply hd; linarith
    field_simp
    ring
  · simp
    norm_num

/-- The hypotheses of `cs_reduction` hold together: `n = 1`, `T = γ = 1`, `σ = 0`,
`x_0 = v_0 = 0` and the zero solution of (5.8). -/
theorem cs_reduction_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => (0 : Vec 1)) ∧
      ∃ (X Y : ℝ → Ω → Vec (1 + 1)) (Z : ℝ → Ω → Mat (1 + 1) 1),
        SolvesMVFBSDE S 1 (csInit (fun _ => (0 : Vec 1)) fun _ => 0)
          (csGenerator Ω 1 0 1 0) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, memL2At_zero, _, _, _, cs_solves_zero S 1 1⟩

/-- The hypotheses of `cs_Y1_zero` hold together: `n = 1`, `T = γ = 1`, `σ = 0`,
`x_0 = v_0 = 0` and the zero solution of (5.8). -/
theorem cs_Y1_zero_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => (0 : Vec 1)) ∧
      ∃ (X Y : ℝ → Ω → Vec (1 + 1)) (Z : ℝ → Ω → Mat (1 + 1) 1),
        SolvesMVFBSDE S 1 (csInit (fun _ => (0 : Vec 1)) fun _ => 0)
          (csGenerator Ω 1 0 1 0) X Y Z :=
  cs_reduction_hypotheses

/-- The hypotheses of `cs_3d` hold together: `n = 1`, `T = 1`, `γ = 1/3`, `σ = 0`, the solution
`a` of `isCsRiccati_third`, `x_0 = v_0 = 0` and the zero solution of (5.8). -/
theorem cs_3d_hypotheses :
    ∃ a : ℝ → ℝ, IsCsRiccati (1 / 3) 1 a ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => (0 : Vec 1)) ∧
      ∃ (X Y : ℝ → Ω → Vec (1 + 1)) (Z : ℝ → Ω → Mat (1 + 1) 1),
        SolvesMVFBSDE S 1 (csInit (fun _ => (0 : Vec 1)) fun _ => 0)
          (csGenerator Ω 1 0 (1 / 3) 0) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨_, isCsRiccati_third, Ω, _, P, _, S, hc, memL2At_zero, _, _, _,
    cs_solves_zero S 1 (1 / 3)⟩

end Witnesses

end MVFBSDE.Acceptance
