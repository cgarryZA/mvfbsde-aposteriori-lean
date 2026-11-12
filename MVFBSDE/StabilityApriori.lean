/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.StabilityBackward

/-!
# Lemma A.2 in real numbers

In the setting of the proof of Proposition 2.1 (arXiv v3; Proposition 2.4 of the journal
version), where every term is finite, the inequality of Lemma A.2 (`StabAprioriEstimate`, proved
by `stabAprioriEstimate_of_adapted`) is an inequality between real numbers. This module states it
with the sums split into their parts, the form in which `stab_case_one` and `stab_case_two` use
it.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace Stab

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}
variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

namespace Setting

variable (S : Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v)
include S

set_option maxHeartbeats 800000 in
-- One long chain of conversions between `[0, ∞]` and `ℝ` over many terms.
/-- **Lemma A.2 in real numbers**, the sums split into their parts. -/
theorem apriori_real {ε₁ ε₂ ε₃ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (h₃ : 0 < ε₃) :
    min 1 α * ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
      + β₂ * ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G
          (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P) * stepSize T N
      + β₁ * (∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G.transpose
          (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P)
          * stepSize T N)
    ≤ ε₁ * ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)‖ ^ 2 ∂P
      + 1 / (4 * ε₁) * ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
      + ε₂ * ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
      + 1 / (4 * ε₂) * ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
      + ε₂ * ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G
          (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P) * stepSize T N
      + ε₃ * (∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G.transpose
          (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P)
          * stepSize T N)
      + (1 / (4 * ε₂) + stepSize T N)
        * ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
      + (1 / (4 * ε₃) + stepSize T N
          * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2)
        * ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
      + 1 / (4 * ε₃)
        * ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
      + aprioriConstant G β₁ β₂ L * stepSize T N
        * (∑ i : Fin N, (∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P) * stepSize T N
          + ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N) := by
  have h := stabAprioriEstimate_of_adapted S.T_pos S.H1 S.adapted S.adapted' S.N_pos S.lam_mem
    S.src S.src' S.init S.init' S.drv S.u_mem S.u_sol S.v_mem S.v_sol h₁ h₂ h₃
  simp only [StabAprioriEstimate] at h
  set τ := stepSize T N with hτdef
  have hτ0 : 0 ≤ τ := stepSize_nonneg S.T_pos.le N
  set normG := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖
  set CA := aprioriConstant G β₁ β₂ L
  have hCA : 0 ≤ CA := (aprioriConstant_pos G β₁ β₂ L).le
  have hcst := S.H1.monotone.constants
  have hα := hcst.alpha_nonneg
  have hβ₁ := hcst.beta₁_nonneg
  have hβ₂ := hcst.beta₂_nonneg
  -- the square-integrable random variables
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
  have idb : ∀ i, Integrable (fun ω => ‖db P T N lam gen gen' s s' v i ω‖ ^ 2) P := fun i =>
    (S.db_L2 i).norm.integrable_sq
  have idσ : ∀ i, Integrable (fun ω => ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2) P := fun i =>
    (S.dσ_L2 i).norm.integrable_sq
  have idf : ∀ i, Integrable (fun ω => ‖df P T N lam gen gen' s s' v i ω‖ ^ 2) P := fun i =>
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
  set bs : Fin N → ℝ := fun i => ∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set σs : Fin N → ℝ := fun i => ∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set fs : Fin N → ℝ := fun i => ∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
  have nn : ∀ {E : Type _} [NormedAddCommGroup E] (U : Ω → E), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun _ => by positivity
  have hl : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal β₂
        * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
      + ENNReal.ofReal β₁
        * (‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
          + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2) ∂P
      = ENNReal.ofReal (β₂ * GX i + β₁ * (GY i + GZ i)) := by
    intro i
    rw [lintegral_eq_ofReal_integral (f := fun ω => β₂
        * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2
      + β₁ * (‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2
        + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2))
      (((iGx _).const_mul _).add (((iGy _).add (iGz i)).const_mul _))
      (fun ω => by positivity)
      (fun ω => by simp (disch := positivity) only [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul,
        ← ENNReal.ofReal_add])]
    congr 1
    have e1 := integral_add ((iGx i.castSucc).const_mul β₂)
      (((iGy i.castSucc).add (iGz i)).const_mul β₁)
    have e2 := integral_add (iGy i.castSucc) (iGz i)
    simp only [Pi.add_apply] at e1 e2
    rw [e1, integral_const_mul, integral_const_mul, e2]
  have hr : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal ε₂
        * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
      + ENNReal.ofReal ε₃
        * (‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
          + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2)
      + ENNReal.ofReal (1 / (4 * ε₂) + τ) * ‖df P T N lam gen gen' s s' v i ω‖ₑ ^ 2
      + ENNReal.ofReal (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db P T N lam gen gen' s s' v i ω‖ₑ ^ 2
      + ENNReal.ofReal (1 / (4 * ε₃)) * ‖dσ P T N lam gen gen' s s' v i ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
          + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) := by
    intro i
    rw [lintegral_eq_ofReal_integral (f := fun ω => ε₂
        * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2
      + ε₃ * (‖Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2
        + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2)
      + (1 / (4 * ε₂) + τ) * ‖df P T N lam gen gen' s s' v i ω‖ ^ 2
      + (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db P T N lam gen gen' s s' v i ω‖ ^ 2
      + 1 / (4 * ε₃) * ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2)
      ((((((iGx _).const_mul _).add (((iGy _).add (iGz i)).const_mul _)).add
        ((idf i).const_mul _)).add ((idb i).const_mul _)).add ((idσ i).const_mul _))
      (fun ω => by positivity)
      (fun ω => by simp (disch := positivity) only [enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul,
        ← ENNReal.ofReal_add])]
    congr 1
    have Ia := (iGx i.castSucc).const_mul ε₂
    have Ib := ((iGy i.castSucc).add (iGz i)).const_mul ε₃
    have Ic := (idf i).const_mul (1 / (4 * ε₂) + τ)
    have Id := (idb i).const_mul (1 / (4 * ε₃) + τ * normG ^ 2)
    have Ie := (idσ i).const_mul (1 / (4 * ε₃))
    have e1 := integral_add (((Ia.add Ib).add Ic).add Id) Ie
    have e2 := integral_add ((Ia.add Ib).add Ic) Id
    have e3 := integral_add (Ia.add Ib) Ic
    have e4 := integral_add Ia Ib
    have e5 := integral_add (iGy i.castSucc) (iGz i)
    simp only [Pi.add_apply] at e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, e5]
  have hD : ∀ i : Fin N, ∫⁻ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ₑ ^ 2
      + ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ₑ ^ 2 + ‖u.Z i ω - v.Z i ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (xs i + ys i + zs i) := by
    intro i
    rw [lintegral_eq_ofReal_integral (f := fun ω => ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2
      + ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 + ‖u.Z i ω - v.Z i ω‖ ^ 2)
      (((iX _).add (iY _)).add (iZ i)) (fun ω => by positivity)
      (fun ω => by simp (disch := positivity) only [enorm_sq_eq_ofReal, ← ENNReal.ofReal_add])]
    congr 1
    have e1 := integral_add ((iX i.castSucc).add (iY i.castSucc)) (iZ i)
    have e2 := integral_add (iX i.castSucc) (iY i.castSucc)
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  simp only [db, dσ, df] at hr
  have hdg : meanSq P (fun ω => dg P N lam gen gen' s s' v ω)
      = ENNReal.ofReal (∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P) :=
    meanSq_eq_ofReal_integral S.dg_L2
  set Dg := ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
  simp only [dg] at hdg
  simp only [hl, hr, hD] at h
  rw [meanSq_eq_ofReal_integral (mGx (Fin.last N)), meanSq_eq_ofReal_integral (mGy 0),
    meanSq_eq_ofReal_integral (X := fun ω => ξ₀ ω - ξ₀' ω) (S.init.2.sub S.init'.2),
    hdg] at h
  set J := ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
  set Y0 := ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)‖ ^ 2 ∂P
  set Xi := ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
  have hJ : 0 ≤ J := nn _
  have hY0 : 0 ≤ Y0 := nn _
  have hXi : 0 ≤ Xi := nn _
  have hDg : 0 ≤ Dg := nn _
  have l0 : ∀ i, 0 ≤ β₂ * GX i + β₁ * (GY i + GZ i) := fun i => by
    have := nn (fun ω => Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω))
    have := nn (fun ω => Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω))
    have := nn (fun ω => Mat.leftMul G.transpose (u.Z i ω - v.Z i ω))
    positivity
  have r0 : ∀ i, 0 ≤ ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
      + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i := fun i => by
    have := nn (fun ω => Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω))
    have := nn (fun ω => Matrix.toEuclideanLin G.transpose (u.Y i.castSucc ω - v.Y i.castSucc ω))
    have := nn (fun ω => Mat.leftMul G.transpose (u.Z i ω - v.Z i ω))
    have := nn (fun ω => df P T N lam gen gen' s s' v i ω)
    have := nn (fun ω => db P T N lam gen gen' s s' v i ω)
    have := nn (fun ω => dσ P T N lam gen gen' s s' v i ω)
    positivity
  have D0 : ∀ i, 0 ≤ xs i + ys i + zs i := fun i => by
    have := nn (fun ω => u.X i.castSucc ω - v.X i.castSucc ω)
    have := nn (fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
    have := nn (fun ω => u.Z i ω - v.Z i ω)
    positivity
  have eL : ENNReal.ofReal (min 1 α * J + ∑ i : Fin N, (β₂ * GX i + β₁ * (GY i + GZ i)) * τ)
      = ENNReal.ofReal (min 1 α) * ENNReal.ofReal J
      + ∑ i : Fin N, ENNReal.ofReal (β₂ * GX i + β₁ * (GY i + GZ i)) * ENNReal.ofReal τ := by
    have hm : 0 ≤ min 1 α := le_min zero_le_one hα
    rw [ENNReal.ofReal_add (mul_nonneg hm hJ) (sum_nonneg fun i _ => mul_nonneg (l0 i) hτ0),
      ENNReal.ofReal_mul hm,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (l0 i) hτ0]
    congr 1
    exact sum_congr rfl fun i _ => ENNReal.ofReal_mul (l0 i)
  have eR : ENNReal.ofReal (ε₁ * Y0 + 1 / (4 * ε₁) * Xi + ε₂ * J + 1 / (4 * ε₂) * Dg
    + ∑ i : Fin N, (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
      + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) * τ
    + CA * ∑ i : Fin N, (xs i + ys i + zs i) * τ ^ 2) = ENNReal.ofReal ε₁ * ENNReal.ofReal Y0
      + ENNReal.ofReal (1 / (4 * ε₁)) * ENNReal.ofReal Xi
      + ENNReal.ofReal ε₂ * ENNReal.ofReal J + ENNReal.ofReal (1 / (4 * ε₂)) * ENNReal.ofReal Dg
      + ∑ i : Fin N, ENNReal.ofReal (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
          + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) * ENNReal.ofReal τ
      + ENNReal.ofReal CA * ∑ i : Fin N, ENNReal.ofReal (xs i + ys i + zs i)
          * ENNReal.ofReal (τ ^ 2) := by
    have hsr : 0 ≤ ∑ i : Fin N, (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
        + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) * τ :=
      sum_nonneg fun i _ => mul_nonneg (r0 i) hτ0
    have hsD : 0 ≤ ∑ i : Fin N, (xs i + ys i + zs i) * τ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (D0 i) (by positivity)
    have c1 : (0 : ℝ) ≤ 1 / (4 * ε₁) := by positivity
    have c2 : (0 : ℝ) ≤ 1 / (4 * ε₂) := by positivity
    have a1 := mul_nonneg h₁.le hY0
    have a2 := mul_nonneg c1 hXi
    have a3 := mul_nonneg h₂.le hJ
    have a4 := mul_nonneg c2 hDg
    have n2 := add_nonneg a1 a2
    have n3 := add_nonneg n2 a3
    have n4 := add_nonneg n3 a4
    have n5 := add_nonneg n4 hsr
    rw [ENNReal.ofReal_add n5 (mul_nonneg hCA hsD),
      ENNReal.ofReal_add n4 hsr, ENNReal.ofReal_add n3 a4,
      ENNReal.ofReal_add n2 a3,
      ENNReal.ofReal_add a1 a2,
      ENNReal.ofReal_mul h₁.le, ENNReal.ofReal_mul c1, ENNReal.ofReal_mul h₂.le,
      ENNReal.ofReal_mul c2, ENNReal.ofReal_mul hCA,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (r0 i) hτ0,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (D0 i) (by positivity)]
    congr 2
    · exact sum_congr rfl fun i _ => ENNReal.ofReal_mul (r0 i)
    · exact sum_congr rfl fun i _ => ENNReal.ofReal_mul (D0 i)
  rw [← eL, ← eR] at h
  have hR0 : 0 ≤ ε₁ * Y0 + 1 / (4 * ε₁) * Xi + ε₂ * J + 1 / (4 * ε₂) * Dg
    + ∑ i : Fin N, (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
      + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) * τ
    + CA * ∑ i : Fin N, (xs i + ys i + zs i) * τ ^ 2 := by
    have hsr : 0 ≤ ∑ i : Fin N, (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
        + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) * τ :=
      sum_nonneg fun i _ => mul_nonneg (r0 i) hτ0
    have hsD : 0 ≤ ∑ i : Fin N, (xs i + ys i + zs i) * τ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (D0 i) (by positivity)
    have := mul_nonneg hCA hsD
    have a1 := mul_nonneg h₁.le hY0
    have a2 := mul_nonneg (show (0 : ℝ) ≤ 1 / (4 * ε₁) by positivity) hXi
    have a3 := mul_nonneg h₂.le hJ
    have a4 := mul_nonneg (show (0 : ℝ) ≤ 1 / (4 * ε₂) by positivity) hDg
    linarith
  have hreal := (ENNReal.ofReal_le_ofReal_iff hR0).1 h
  -- split the sums
  have s1 : ∑ i : Fin N, (β₂ * GX i + β₁ * (GY i + GZ i)) * τ
      = β₂ * ∑ i : Fin N, GX i * τ + β₁ * (∑ i : Fin N, GY i * τ + ∑ i : Fin N, GZ i * τ) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have s2 : ∑ i : Fin N, (ε₂ * GX i + ε₃ * (GY i + GZ i) + (1 / (4 * ε₂) + τ) * fs i
        + (1 / (4 * ε₃) + τ * normG ^ 2) * bs i + 1 / (4 * ε₃) * σs i) * τ
      = ε₂ * ∑ i : Fin N, GX i * τ + ε₃ * (∑ i : Fin N, GY i * τ + ∑ i : Fin N, GZ i * τ)
        + (1 / (4 * ε₂) + τ) * ∑ i : Fin N, fs i * τ
        + (1 / (4 * ε₃) + τ * normG ^ 2) * ∑ i : Fin N, bs i * τ
        + 1 / (4 * ε₃) * ∑ i : Fin N, σs i * τ := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have s3 : CA * ∑ i : Fin N, (xs i + ys i + zs i) * τ ^ 2
      = CA * τ * (∑ i : Fin N, xs i * τ + ∑ i : Fin N, ys i * τ + ∑ i : Fin N, zs i * τ) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [s1, s2, s3] at hreal
  linarith

end Setting

end Stab

end MVFBSDE
