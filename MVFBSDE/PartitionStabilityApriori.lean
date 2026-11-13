/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PartitionStabilityBackward

/-!
# Lemma A.2 on a partition in real numbers

The inequality of Lemma A.2 between two solutions of the family (2.3) on a partition whose steps
are all at most `δ`, in the setting `StabOn.Setting` where every term is finite, as an inequality
between real numbers with the sums split into their parts. Each sum is weighted by the steps
`Δ_i`; the factors `τ_N` that multiply sums in the uniform statement become `δ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace StabOn

open Stab hiding Setting db dσ df coef_sm coef_diff

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}
variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {π : Partition T N} {W : Fin (N + 1) → Ω → Vec d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

namespace Setting

variable (S : Setting P 𝓕 π G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v)
include S

/-- The square-integrability and the Lipschitz bound of the difference of a coefficient of `gen`
along `u` and `v`, with the bound written as one integral. -/
lemma coef_diff' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hφ : ∀ r ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 r).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 r p.2 μ)
    (hL : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω (π.t j.castSucc))) (j : Fin N) :
    MemL2At P (𝓕 (π.t j.castSucc)) (fun ω => φ ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j))
        - φ ω (π.t j.castSucc) (v.Θ j ω) (law P (v.Θ j))) ∧
      ∫ ω, ‖φ ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j))
          - φ ω (π.t j.castSucc) (v.Θ j ω) (law P (v.Θ j))‖ ^ 2 ∂P
        ≤ 4 * L ^ 2 * ∫ ω, (‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2
          + ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 + ‖u.Z j ω - v.Z j ω‖ ^ 2) ∂P := by
  obtain ⟨h1, h2⟩ := coef_diff φ hφ hL S.u_mem S.v_mem j
  refine ⟨h1, h2.trans_eq ?_⟩
  have ix := (S.dX_mem j.castSucc).2.norm.integrable_sq
  have iy := (S.dY_mem j.castSucc).2.norm.integrable_sq
  have iz := (S.dZ_mem j).2.norm.integrable_sq
  have e1 := integral_add (ix.add iy) iz
  have e2 := integral_add ix iy
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2]

set_option maxHeartbeats 1600000 in
-- One long chain of estimates over many local definitions.
/-- **Lemma A.2 on a partition in real numbers**, for steps at most `δ`, the sums split into
their parts. -/
theorem apriori_real {δ : ℝ} (hδ : ∀ i, π.step i ≤ δ) {ε₁ ε₂ ε₃ : ℝ} (h₁ : 0 < ε₁)
    (h₂ : 0 < ε₂) (h₃ : 0 < ε₃) :
    min 1 α * ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
      + β₂ * ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G
          (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P) * π.step i
      + β₁ * (∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G.transpose
          (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P) * π.step i
        + ∑ i : Fin N, (∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P)
          * π.step i)
    ≤ ε₁ * ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)‖ ^ 2 ∂P
      + 1 / (4 * ε₁) * ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
      + ε₂ * ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
      + 1 / (4 * ε₂) * ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
      + ε₂ * ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G
          (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P) * π.step i
      + ε₃ * (∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G.transpose
          (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P) * π.step i
        + ∑ i : Fin N, (∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P)
          * π.step i)
      + (1 / (4 * ε₂) + δ)
        * ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
      + (1 / (4 * ε₃) + δ
          * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2)
        * ∑ i : Fin N, (∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
      + 1 / (4 * ε₃)
        * ∑ i : Fin N, (∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i
      + aprioriConstant G β₁ β₂ L * δ
        * (∑ i : Fin N, (∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P) * π.step i
          + ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * π.step i) := by
  have hcst := S.H1.monotone.constants
  have hα := hcst.alpha_nonneg
  have hβ₁ := hcst.beta₁_nonneg
  have hβ₂ := hcst.beta₂_nonneg
  obtain ⟨hl0, hl1⟩ := S.lam_mem
  have hΔ0 : ∀ i : Fin N, 0 ≤ π.step i := fun i => (π.step_pos i).le
  have hδ0 : 0 ≤ δ := (hΔ0 ⟨0, S.N_pos⟩).trans (hδ _)
  set normG := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ with hnormG
  set normGt := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖
  have hn : 0 ≤ normG := norm_nonneg _
  have hGx : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ normG * ‖v‖ := fun v =>
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).le_opNorm v
  have hGt : ∀ v, ‖Matrix.toEuclideanLin G.transpose v‖ ≤ normGt * ‖v‖ := fun v =>
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)).le_opNorm v
  set C₀ := normG ^ 2 * (2 * β₁ ^ 2 * normGt ^ 2 + 8 * L ^ 2) + 2 * β₂ ^ 2 * normG ^ 2
    + 8 * L ^ 2 with hC₀
  have hC : aprioriConstant G β₁ β₂ L = C₀ + 1 := rfl
  have hC₀0 : 0 ≤ C₀ := by positivity
  have ht : ∀ i : Fin N, π.t i.castSucc ∈ Set.Icc 0 T := fun i => π.t_mem_Icc _
  -- the differences of the coefficients of `gen`
  have hΔb := S.coef_diff' gen.b S.adapted.b S.lip_b
  have hΔσ := S.coef_diff' gen.σ S.adapted.σ S.lip_σ
  have hΔf := S.coef_diff' gen.f S.adapted.f S.lip_f
  -- integrability
  have mGx : ∀ j, MemLp (fun ω => Matrix.toEuclideanLin G (u.X j ω - v.X j ω)) 2 P := fun j =>
    ((S.dX_mem j).clm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G))).2
  have mGy : ∀ j, MemLp (fun ω => Matrix.toEuclideanLin G.transpose (u.Y j ω - v.Y j ω)) 2 P :=
    fun j => ((S.dY_mem j).clm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose))).2
  have mGz : ∀ i, MemLp (fun ω => Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)) 2 P := fun i =>
    ((S.dZ_mem i).clm (Mat.leftMulL G.transpose)).2
  have iGx : ∀ j, Integrable (fun ω => ‖Matrix.toEuclideanLin G (u.X j ω - v.X j ω)‖ ^ 2) P :=
    fun j => (mGx j).norm.integrable_sq
  have iGy : ∀ j, Integrable
      (fun ω => ‖Matrix.toEuclideanLin G.transpose (u.Y j ω - v.Y j ω)‖ ^ 2) P :=
    fun j => (mGy j).norm.integrable_sq
  have iGz : ∀ i, Integrable (fun ω => ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2) P :=
    fun i => (mGz i).norm.integrable_sq
  have iX : ∀ j, Integrable (fun ω => ‖u.X j ω - v.X j ω‖ ^ 2) P := fun j =>
    (S.dX_mem j).2.norm.integrable_sq
  have iY : ∀ j, Integrable (fun ω => ‖u.Y j ω - v.Y j ω‖ ^ 2) P := fun j =>
    (S.dY_mem j).2.norm.integrable_sq
  have iZ : ∀ i, Integrable (fun ω => ‖u.Z i ω - v.Z i ω‖ ^ 2) P := fun i =>
    (S.dZ_mem i).2.norm.integrable_sq
  have idb : ∀ i, Integrable (fun ω => ‖db P π lam gen gen' s s' v i ω‖ ^ 2) P := fun i =>
    (S.db_L2 i).norm.integrable_sq
  have idσ : ∀ i, Integrable (fun ω => ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2) P := fun i =>
    (S.dσ_L2 i).norm.integrable_sq
  have idf : ∀ i, Integrable (fun ω => ‖df P π lam gen gen' s s' v i ω‖ ^ 2) P := fun i =>
    (S.df_L2 i).norm.integrable_sq
  -- the per-index integrals
  set GX : Fin N → ℝ := fun i =>
    ∫ ω, ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P
  set GY : Fin N → ℝ := fun i =>
    ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P
  set GZ : Fin N → ℝ := fun i => ∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P
  set xs : Fin N → ℝ := fun i => ∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P
  set ys : Fin N → ℝ := fun i => ∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P
  set zs : Fin N → ℝ := fun i => ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P
  set bs : Fin N → ℝ := fun i => ∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set σs : Fin N → ℝ := fun i => ∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set fs : Fin N → ℝ := fun i => ∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  have nn : ∀ {E : Type _} [NormedAddCommGroup E] (U : Ω → E), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun _ => by positivity
  -- one step
  set I : Fin (N + 1) → ℝ := fun j =>
    ∫ ω, ⟪Matrix.toEuclideanLin G (u.X j ω - v.X j ω), u.Y j ω - v.Y j ω⟫_ℝ ∂P with hI_def
  have hstep : ∀ i : Fin N, I i.succ - I i.castSucc
      ≤ π.step i * (-(β₂ * GX i + β₁ * (GY i + GZ i))
        + (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + δ) * fs i
          + (1 / (4 * ε₃) + δ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i)
        + δ * (C₀ * (xs i + ys i + zs i))) := by
    intro i
    have hmono := integral_lambda_monotone S.H1.monotone (ht i) hl0 (S.u_mem.X i.castSucc).2
      (S.v_mem.X i.castSucc).2 (S.u_mem.Y i.castSucc).2 (S.v_mem.Y i.castSucc).2
      (S.u_mem.Z i).2 (S.v_mem.Z i).2 (hΔb i).1.2 (hΔσ i).1.2 (hΔf i).1.2
    have hdrift := integral_drift_sq_le G (β₁ := β₁) (β₂ := β₂) hGx hGt ⟨hl0, hl1⟩
      (S.dX_mem i.castSucc).2 (S.dY_mem i.castSucc).2 (S.dZ_mem i).2 (hΔb i).1.2 (hΔf i).1.2
      (hΔb i).2 (hΔf i).2
    have hdML2 : GridAdaptedL2On P 𝓕 π fun k ω => u.M k ω - v.M k ω := fun k => S.dM_mem k
    have hμ : MemLp (increment (fun k ω => u.M k ω - v.M k ω) i) 2 P :=
      (S.dM_mem i.succ).2.sub (S.dM_mem i.castSucc).2
    have h := step_bound_on S.drv i G hn hGx h₂ h₃ (S.dX_mem i.castSucc) (S.dY_mem i.castSucc)
      (S.dZ_mem i) (hΔb i).1 (hΔσ i).1 (hΔf i).1 (S.db_mem i) (S.dσ_mem i) (S.df_mem i) hμ
      (S.dM_mart.condExp_increment i)
      (condExp_outer_increment_eq_zero_on S.drv hdML2 S.dM_mart S.dM_orth i) (S.forward i)
      (S.backward i) hmono hdrift
    -- split the integrals
    have el : ∫ ω, (β₂ * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2
        + β₁ * (‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2
          + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2)) ∂P
        = β₂ * GX i + β₁ * (GY i + GZ i) := by
      have e1 := integral_add ((iGx i.castSucc).const_mul β₂)
        (((iGy i.castSucc).add (iGz i)).const_mul β₁)
      have e2 := integral_add (iGy i.castSucc) (iGz i)
      simp only [Pi.add_apply] at e1 e2
      rw [e1, integral_const_mul, integral_const_mul, e2]
    have er : ∫ ω, (ε₂ * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2
        + ε₃ * (‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2
          + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2)
        + (1 / (4 * ε₂) + π.step i) * ‖df P π lam gen gen' s s' v i ω‖ ^ 2
        + (1 / (4 * ε₃) + π.step i * normG ^ 2) * ‖db P π lam gen gen' s s' v i ω‖ ^ 2
        + 1 / (4 * ε₃) * ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2) ∂P
        = ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + π.step i) * fs i
          + (1 / (4 * ε₃) + π.step i * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i := by
      have Ia := (iGx i.castSucc).const_mul ε₂
      have Ib := ((iGy i.castSucc).add (iGz i)).const_mul ε₃
      have Ic := (idf i).const_mul (1 / (4 * ε₂) + π.step i)
      have Id := (idb i).const_mul (1 / (4 * ε₃) + π.step i * normG ^ 2)
      have Ie := (idσ i).const_mul (1 / (4 * ε₃))
      have e1 := integral_add (((Ia.add Ib).add Ic).add Id) Ie
      have e2 := integral_add ((Ia.add Ib).add Ic) Id
      have e3 := integral_add (Ia.add Ib) Ic
      have e4 := integral_add Ia Ib
      have e5 := integral_add (iGy i.castSucc) (iGz i)
      simp only [Pi.add_apply] at e1 e2 e3 e4 e5
      rw [e1, e2, e3, e4, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, e5]
    have eD : ∫ ω, (‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2
        + ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 + ‖u.Z i ω - v.Z i ω‖ ^ 2) ∂P
        = xs i + ys i + zs i := by
      have e1 := integral_add ((iX i.castSucc).add (iY i.castSucc)) (iZ i)
      have e2 := integral_add (iX i.castSucc) (iY i.castSucc)
      simp only [Pi.add_apply] at e1 e2
      rw [e1, e2]
    rw [el, er, eD] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (hΔ0 i))
    have hfs := nn (fun ω => df P π lam gen gen' s s' v i ω)
    have hbs := nn (fun ω => db P π lam gen gen' s s' v i ω)
    have hD := add_nonneg (add_nonneg (nn (fun ω => u.X i.castSucc ω - v.X i.castSucc ω))
      (nn (fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω))) (nn (fun ω => u.Z i ω - v.Z i ω))
    have k1 : (1 / (4 * ε₂) + π.step i) * fs i ≤ (1 / (4 * ε₂) + δ) * fs i :=
      mul_le_mul_of_nonneg_right (by linarith [hδ i]) hfs
    have k2 : (1 / (4 * ε₃) + π.step i * normG ^ 2) * bs i
        ≤ (1 / (4 * ε₃) + δ * normG ^ 2) * bs i :=
      mul_le_mul_of_nonneg_right (by nlinarith [hδ i, sq_nonneg normG]) hbs
    have k3 : π.step i * (C₀ * (xs i + ys i + zs i)) ≤ δ * (C₀ * (xs i + ys i + zs i)) :=
      mul_le_mul_of_nonneg_right (hδ i) (mul_nonneg hC₀0 hD)
    linarith
  -- the sum over the partition
  have hsum : I (Fin.last N) - I 0
      ≤ -(β₂ * ∑ i : Fin N, GX i * π.step i
          + β₁ * (∑ i : Fin N, GY i * π.step i + ∑ i : Fin N, GZ i * π.step i))
        + (ε₂ * ∑ i : Fin N, GX i * π.step i
          + ε₃ * (∑ i : Fin N, GY i * π.step i + ∑ i : Fin N, GZ i * π.step i)
          + (1 / (4 * ε₂) + δ) * ∑ i : Fin N, fs i * π.step i
          + (1 / (4 * ε₃) + δ * normG ^ 2) * ∑ i : Fin N, bs i * π.step i
          + 1 / (4 * ε₃) * ∑ i : Fin N, σs i * π.step i)
        + C₀ * δ * (∑ i : Fin N, xs i * π.step i + ∑ i : Fin N, ys i * π.step i
          + ∑ i : Fin N, zs i * π.step i) := by
    rw [← Fin.sum_succ_sub_castSucc N I]
    refine (sum_le_sum fun i _ => hstep i).trans_eq ?_
    simp only [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  -- the terminal term
  have hXNu := (S.u_mem.X (Fin.last N)).2
  have hXNv := (S.v_mem.X (Fin.last N)).2
  have hgx := mGx (Fin.last N)
  have hΔg := lipschitz_diff_bound (φ := gen.g) (S.H1.lipschitz.ae.mono fun ω h => h.2) hXNu hXNv
    (((measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P (u.X (Fin.last N))))
      (S.H1.measurable.g _ (law_mem_P2 hXNu)) ((S.u_mem.X _).1.mono (𝓕.le _)).measurable).sub
      (measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P (v.X (Fin.last N))))
      (S.H1.measurable.g _ (law_mem_P2 hXNv)) ((S.v_mem.X _).1.mono (𝓕.le _)).measurable)
      ).aemeasurable |>.aestronglyMeasurable)
  have hdg := S.dg_L2
  have hterm : ∀ᵐ ω ∂P,
      ⟪Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω),
        u.Y (Fin.last N) ω - v.Y (Fin.last N) ω⟫_ℝ
      = (1 - lam) * ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2
        + lam * ⟪gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))
            - gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N))),
          Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)⟫_ℝ
        - ⟪-Stab.dg P N lam gen gen' s s' v ω,
          Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)⟫_ℝ := by
    filter_upwards [S.terminal] with ω e
    rw [e]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_neg_left]
    rw [real_inner_comm (Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)),
      real_inner_comm (Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω))
        (Stab.dg P N lam gen gen' s s' v ω)]
    ring
  set XNu := u.X (Fin.last N) with hXNu_def
  set XNv := v.X (Fin.last N) with hXNv_def
  set dgv := Stab.dg P N lam gen gen' s s' v with hdgv_def
  have hmonoT := S.H1.monotone.terminal XNu XNv hXNu hXNv
  have iN : Integrable (fun ω => ‖Matrix.toEuclideanLin G (XNu ω - XNv ω)‖ ^ 2) P :=
    hgx.norm.integrable_sq
  have iNg : Integrable (fun ω => ⟪gen.g ω (XNu ω) (law P XNu) - gen.g ω (XNv ω) (law P XNv),
      Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ) P := integrable_inner_of_memLp hΔg.1 hgx
  have iNd : Integrable (fun ω => ⟪-dgv ω,
      Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ) P := integrable_inner_of_memLp hdg.neg hgx
  have idg : Integrable (fun ω => ‖dgv ω‖ ^ 2) P :=
    hdg.norm.integrable_sq
  have hyoungN : ∫ ω, ⟪-dgv ω, Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ ∂P
      ≤ ε₂ * ∫ ω, ‖Matrix.toEuclideanLin G (XNu ω - XNv ω)‖ ^ 2 ∂P
        + 1 / (4 * ε₂) * ∫ ω, ‖dgv ω‖ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iN.const_mul _)
      (idg.const_mul _)]
    refine integral_mono iNd ((iN.const_mul _).add (idg.const_mul _)) fun ω => ?_
    have := inner_le_young (-dgv ω) (Matrix.toEuclideanLin G (XNu ω - XNv ω)) h₂
    rw [norm_neg] at this
    exact this
  have hIN : I (Fin.last N) = (1 - lam) * ∫ ω, ‖Matrix.toEuclideanLin G (XNu ω - XNv ω)‖ ^ 2 ∂P
      + lam * ∫ ω, ⟪gen.g ω (XNu ω) (law P XNu) - gen.g ω (XNv ω) (law P XNv),
          Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ ∂P
      - ∫ ω, ⟪-dgv ω, Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ ∂P := by
    have iA : Integrable (fun ω => (1 - lam) * ‖Matrix.toEuclideanLin G (XNu ω - XNv ω)‖ ^ 2
        + lam * ⟪gen.g ω (XNu ω) (law P XNu) - gen.g ω (XNv ω) (law P XNv),
          Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ) P := (iN.const_mul _).add (iNg.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iN.const_mul _)
      (iNg.const_mul _), ← integral_sub iA iNd]
    exact integral_congr_ae hterm
  -- the initial term
  have hY0 := mGy 0
  have hξd : MemLp (fun ω => ξ₀ ω - ξ₀' ω) 2 P := S.init.2.sub S.init'.2
  have hI0 : I 0 ≤ ε₁ * ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)‖ ^ 2 ∂P
      + 1 / (4 * ε₁) * ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P := by
    have i1 := hY0.norm.integrable_sq
    have i2 := hξd.norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
      (i2.const_mul _)]
    refine integral_mono_ae (integrable_inner_of_memLp (mGx 0) (S.dY_mem 0).2)
      ((i1.const_mul _).add (i2.const_mul _)) ?_
    filter_upwards [S.initial] with ω hω
    have := inner_le_young (u.X 0 ω - v.X 0 ω)
      (Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)) h₁
    rw [hω] at this
    rw [inner_toEuclideanLin_left, hω]
    exact this
  -- the real inequality
  set J := ∫ ω, ‖Matrix.toEuclideanLin G (XNu ω - XNv ω)‖ ^ 2 ∂P with hJ_def
  have hJ0 : 0 ≤ J := integral_nonneg fun ω => by positivity
  have hmonoT' : α * J ≤ ∫ ω, ⟪gen.g ω (XNu ω) (law P XNu) - gen.g ω (XNv ω) (law P XNv),
      Matrix.toEuclideanLin G (XNu ω - XNv ω)⟫_ℝ ∂P := hmonoT
  have f1 : min 1 α * J ≤ 1 * J := mul_le_mul_of_nonneg_right (min_le_left _ _) hJ0
  have f2 : min 1 α * J ≤ α * J := mul_le_mul_of_nonneg_right (min_le_right _ _) hJ0
  have f3 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 1 - lam by linarith)
  have f4 := mul_le_mul_of_nonneg_left f2 hl0
  have f5 := mul_le_mul_of_nonneg_left hmonoT' hl0
  have hsD : 0 ≤ ∑ i : Fin N, xs i * π.step i + ∑ i : Fin N, ys i * π.step i
      + ∑ i : Fin N, zs i * π.step i := by
    have a1 : 0 ≤ ∑ i : Fin N, xs i * π.step i :=
      sum_nonneg fun i _ => mul_nonneg (nn _) (hΔ0 i)
    have a2 : 0 ≤ ∑ i : Fin N, ys i * π.step i :=
      sum_nonneg fun i _ => mul_nonneg (nn _) (hΔ0 i)
    have a3 : 0 ≤ ∑ i : Fin N, zs i * π.step i :=
      sum_nonneg fun i _ => mul_nonneg (nn _) (hΔ0 i)
    linarith
  have hδD := mul_nonneg hδ0 hsD
  rw [hC]
  have e : (C₀ + 1) * δ * (∑ i : Fin N, xs i * π.step i + ∑ i : Fin N, ys i * π.step i
      + ∑ i : Fin N, zs i * π.step i) = C₀ * δ * (∑ i : Fin N, xs i * π.step i
      + ∑ i : Fin N, ys i * π.step i + ∑ i : Fin N, zs i * π.step i)
      + δ * (∑ i : Fin N, xs i * π.step i + ∑ i : Fin N, ys i * π.step i
      + ∑ i : Fin N, zs i * π.step i) := by ring
  rw [e]
  linarith [hIN, hyoungN, hI0, hsum]

end Setting

end StabOn

end MVFBSDE
