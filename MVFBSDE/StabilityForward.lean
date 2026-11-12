/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.StabilitySetting

/-!
# The forward estimate in the proof of Proposition 2.1

The estimate `eq:deltaX_stab` of the proof of Proposition 2.1 (arXiv v3; Proposition 2.4 of the
journal version): for `τ_N ≤ 1` and every `k ≤ N`,
`𝔼|δX_k|² ≤ K_F (𝔼|δξ₀|² + ∑_{i<N} (𝔼|δY_i|² + 𝔼|δZ_i|² + 𝔼|db_i|² + 𝔼|dσ_i|²) τ_N)`,
with `K_F = fwdConst T β₁ G L` depending only on `T`, `β₁`, `G` and `L`.

The proof goes one step at a time: `𝔼|δX_{j+1}|² = 𝔼|δX_j + τ_N a_j|² + τ_N 𝔼|B_j|²` by the
orthogonal decomposition, Young's inequality and the Lipschitz bounds give
`𝔼|δX_{j+1}|² ≤ (1 + κτ_N) 𝔼|δX_j|² + κτ_N (…)_j`, and the forward recursion concludes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace Stab

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The constant `K₀ = 3 (β₁² (‖G^*‖² + ‖G^* ·‖²) + 4 L² + 1)` of one forward step, with the
operator norm `‖G^*‖` of `y ↦ G^* y`, which also bounds `z ↦ G^* z` on matrices. -/
def fwdK₀ (β₁ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (L : ℝ) : ℝ :=
  3 * (β₁ ^ 2 * (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ ^ 2
    + ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ ^ 2) + 4 * L ^ 2
    + 1)

/-- The constant `K_F = exp(κ T) (1 + κ)` of the forward estimate, `κ = 1 + 3 K₀`. -/
def fwdConst (T β₁ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (L : ℝ) : ℝ :=
  Real.exp ((1 + 3 * fwdK₀ β₁ G L) * T) * (1 + (1 + 3 * fwdK₀ β₁ G L))

lemma fwdK₀_nonneg (β₁ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (L : ℝ) :
    0 ≤ fwdK₀ β₁ G L := by
  unfold fwdK₀; positivity

lemma fwdConst_pos (T β₁ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (L : ℝ) :
    0 < fwdConst T β₁ G L := by
  have := fwdK₀_nonneg β₁ G L
  unfold fwdConst; positivity

variable {P : Measure Ω}

/-- `𝔼|c β (-A X)|² ≤ β² ‖A‖² 𝔼|X|²` for `|c| ≤ 1` and a continuous linear map `A`. -/
lemma integral_smul_neg_clm_sq_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {X : Ω → E} (hX : MemLp X 2 P)
    {c : ℝ} (hc : |c| ≤ 1) (β : ℝ) :
    ∫ ω, ‖c • β • -A (X ω)‖ ^ 2 ∂P ≤ β ^ 2 * (‖A‖ ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  have hAX : MemLp (fun ω => β • -A (X ω)) 2 P := ((A.comp_memLp' hX).neg).const_smul β
  refine (integral_norm_smul_sq_le hAX hc).trans ?_
  have e : ∀ ω, ‖β • -A (X ω)‖ ^ 2 = β ^ 2 * ‖A (X ω)‖ ^ 2 := by
    intro ω; rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  gcongr
  exact integral_norm_clm_sq_le A hX

/-- `𝔼|c β (-f X)|² ≤ β² K² 𝔼|X|²` for `|c| ≤ 1` and `|f x| ≤ K |x|`. -/
lemma integral_smul_neg_bound_sq_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) {K : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ K * ‖x‖) {X : Ω → E} (hX : MemLp X 2 P)
    (hfX : MemLp (fun ω => f (X ω)) 2 P) {c : ℝ} (hc : |c| ≤ 1) (β : ℝ) :
    ∫ ω, ‖c • β • -f (X ω)‖ ^ 2 ∂P ≤ β ^ 2 * (K ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  have hAX : MemLp (fun ω => β • -f (X ω)) 2 P := hfX.neg.const_smul β
  refine (integral_norm_smul_sq_le hAX hc).trans ?_
  have e : ∀ ω, ‖β • -f (X ω)‖ ^ 2 = β ^ 2 * ‖f (X ω)‖ ^ 2 := by
    intro ω; rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  gcongr
  exact integral_norm_sq_le_of_bound f hf hX hfX

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

namespace Setting

variable (S : Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v)
include S

/-- **One forward step**: `𝔼|δX_{j+1}|² ≤ (1 + κτ_N) 𝔼|δX_j|²
  + κτ_N (𝔼|δY_j|² + 𝔼|δZ_j|² + 𝔼|db_j|² + 𝔼|dσ_j|²)` with `κ = 1 + 3 K₀`, for `τ_N ≤ 1`. -/
lemma forward_step (hτ1 : stepSize T N ≤ 1) (j : Fin N) :
    ∫ ω, ‖u.X j.succ ω - v.X j.succ ω‖ ^ 2 ∂P
      ≤ (1 + (1 + 3 * fwdK₀ β₁ G L) * stepSize T N)
          * ∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
        + (1 + 3 * fwdK₀ β₁ G L) * stepSize T N
          * (∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
            + ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P
            + ∫ ω, ‖db P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P
            + ∫ ω, ‖dσ P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P) := by
  set τ := stepSize T N with hτ
  have hτ0 : 0 ≤ τ := stepSize_nonneg S.T_pos.le N
  set K₀ := fwdK₀ β₁ G L with hK₀
  set gy := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖
  set gz := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖
  obtain ⟨hl0, hl1⟩ := S.lam_mem
  have hc1 : |1 - lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set t := gridTime T N j
  -- the pieces of the step
  obtain ⟨hΔb, hΔb2⟩ := coef_diff S.T_pos.le S.N_pos gen.b S.adapted.b S.lip_b S.u_mem S.v_mem j
  obtain ⟨hΔσ, hΔσ2⟩ := coef_diff S.T_pos.le S.N_pos gen.σ S.adapted.σ S.lip_σ S.u_mem
    S.v_mem j
  set x := ∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
  set y := ∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
  set z := ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P
  set Db := ∫ ω, ‖db P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P
  set Dσ := ∫ ω, ‖dσ P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P
  have hx0 : 0 ≤ x := integral_nonneg fun _ => by positivity
  have hy0 : 0 ≤ y := integral_nonneg fun _ => by positivity
  have hz0 : 0 ≤ z := integral_nonneg fun _ => by positivity
  have hDb0 : 0 ≤ Db := integral_nonneg fun _ => by positivity
  have hDσ0 : 0 ≤ Dσ := integral_nonneg fun _ => by positivity
  have hY := S.dY_mem j.castSucc
  have hZ := S.dZ_mem j
  have hX := S.dX_mem j.castSucc
  have ha1 : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
      (u.Y j.castSucc ω - v.Y j.castSucc ω) :=
    (((hY.clm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose))).neg
      ).const_smul β₁).const_smul (1 - lam)
  have hB1 : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₁ • -Mat.leftMul G.transpose
      (u.Z j ω - v.Z j ω) :=
    (((hZ.clm (Mat.leftMulL G.transpose)).neg).const_smul β₁).const_smul (1 - lam)
  have ha : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
      (u.Y j.castSucc ω - v.Y j.castSucc ω)
      + lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j)) - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))
      + db P T N lam gen gen' s s' v j ω :=
    (ha1.add (hΔb.const_smul lam)).add (S.db_mem j)
  have hB : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₁ • -Mat.leftMul G.transpose
      (u.Z j ω - v.Z j ω)
      + lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j)) - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))
      + dσ P T N lam gen gen' s s' v j ω :=
    (hB1.add (hΔσ.const_smul lam)).add (S.dσ_mem j)
  have hp := hX.add (ha.const_smul τ)
  -- the orthogonal decomposition
  have hdec := integral_norm_add_mulVec_sq S.T_pos.le S.drv j hp hB
  have hstep : ∫ ω, ‖u.X j.succ ω - v.X j.succ ω‖ ^ 2 ∂P
      = ∫ ω, ‖(u.X j.castSucc ω - v.X j.castSucc ω) + τ • ((1 - lam) • β₁ •
          -Matrix.toEuclideanLin G.transpose (u.Y j.castSucc ω - v.Y j.castSucc ω)
          + lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j)) - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))
          + db P T N lam gen gen' s s' v j ω)‖ ^ 2 ∂P
        + τ * ∫ ω, ‖(1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)
          + lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j)) - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))
          + dσ P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P := by
    rw [← hdec]
    exact integral_congr_ae ((S.forward j).mono fun ω hω => congrArg (fun z => ‖z‖ ^ 2) hω)
  -- Young
  have hyoung := integral_norm_add_smul_sq_le hX.2 ha.2 one_pos hτ0
  rw [div_one] at hyoung
  -- the bounds on the coefficients
  have hA : ∫ ω, ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
          (u.Y j.castSucc ω - v.Y j.castSucc ω)
        + lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j)) - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))
        + db P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ K₀ * (x + y + z + Db) := by
    have h3 := integral_norm_add₃_sq_le
      (b := fun ω => lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j))
        - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))) ha1.2 (hΔb.2.const_smul lam) (S.db_L2 j)
    have h1 : ∫ ω, ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
        (u.Y j.castSucc ω - v.Y j.castSucc ω)‖ ^ 2 ∂P ≤ β₁ ^ 2 * (gy ^ 2 * y) :=
      integral_smul_neg_clm_sq_le
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)) hY.2 hc1 β₁
    have h2 : ∫ ω, ‖lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j))
        - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))‖ ^ 2 ∂P ≤ 4 * L ^ 2 * (x + y + z) :=
      (integral_norm_smul_sq_le hΔb.2 hc2).trans hΔb2
    have e : K₀ = 3 * (β₁ ^ 2 * (gy ^ 2 + gz ^ 2) + 4 * L ^ 2 + 1) := rfl
    have g1 : 0 ≤ β₁ ^ 2 * gz ^ 2 * y := by positivity
    have g2 : 0 ≤ β₁ ^ 2 * (gy ^ 2 + gz ^ 2) * (x + z + Db) := by positivity
    have g3 : 0 ≤ 4 * L ^ 2 * Db := by positivity
    have g4 : 0 ≤ x + y + z := by positivity
    refine h3.trans ?_
    rw [e]
    linarith
  have hBb : ∫ ω, ‖(1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)
        + lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j)) - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))
        + dσ P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ K₀ * (x + y + z + Dσ) := by
    have h3 := integral_norm_add₃_sq_le
      (b := fun ω => lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j))
        - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))) hB1.2 (hΔσ.2.const_smul lam) (S.dσ_L2 j)
    have h1 : ∫ ω, ‖(1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)‖ ^ 2 ∂P
        ≤ β₁ ^ 2 * (gz ^ 2 * z) :=
      integral_smul_neg_bound_sq_le (Mat.leftMul (l := d) G.transpose)
        (Mat.norm_leftMul_le G.transpose) hZ.2 ((hZ.clm (Mat.leftMulL G.transpose)).2) hc1 β₁
    have h2 : ∫ ω, ‖lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j))
        - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))‖ ^ 2 ∂P ≤ 4 * L ^ 2 * (x + y + z) :=
      (integral_norm_smul_sq_le hΔσ.2 hc2).trans hΔσ2
    have e : K₀ = 3 * (β₁ ^ 2 * (gy ^ 2 + gz ^ 2) + 4 * L ^ 2 + 1) := rfl
    have g1 : 0 ≤ β₁ ^ 2 * gy ^ 2 * z := by positivity
    have g2 : 0 ≤ β₁ ^ 2 * (gy ^ 2 + gz ^ 2) * (x + y + Dσ) := by positivity
    have g3 : 0 ≤ 4 * L ^ 2 * Dσ := by positivity
    have g4 : 0 ≤ x + y + z := by positivity
    refine h3.trans ?_
    rw [e]
    linarith
  -- combine
  have hK0 : 0 ≤ K₀ := fwdK₀_nonneg β₁ G L
  rw [hstep]
  have k1 : τ * (1 + τ) * ∫ ω, ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
          (u.Y j.castSucc ω - v.Y j.castSucc ω)
        + lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j)) - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))
        + db P T N lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ 2 * τ * (K₀ * (x + y + z + Db)) := by
    have : τ * (1 + τ) ≤ 2 * τ := by nlinarith
    calc _ ≤ τ * (1 + τ) * (K₀ * (x + y + z + Db)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ 2 * τ * (K₀ * (x + y + z + Db)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
  have k2 := mul_le_mul_of_nonneg_left hBb hτ0
  have k3 : 0 ≤ τ * (y + z + Db + Dσ) := by positivity
  have k4 : 0 ≤ τ * K₀ * Db := by positivity
  have k5 : 0 ≤ τ * K₀ * Dσ := by positivity
  beta_reduce at hyoung
  linarith

/-- **The forward estimate** (`eq:deltaX_stab`): for `τ_N ≤ 1` and every `k ≤ N`,
`𝔼|δX_k|² ≤ K_F (𝔼|δξ₀|² + ∑_{i<N} (𝔼|δY_i|² + 𝔼|δZ_i|² + 𝔼|db_i|² + 𝔼|dσ_i|²) τ_N)`. -/
theorem forward_bound (hτ1 : stepSize T N ≤ 1) (k : Fin (N + 1)) :
    ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P
      ≤ fwdConst T β₁ G L * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P
            + ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P
            + ∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
            + ∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N) := by
  set τ := stepSize T N with hτ
  have hτ0 : 0 ≤ τ := stepSize_nonneg S.T_pos.le N
  set κ := 1 + 3 * fwdK₀ β₁ G L with hκ
  have hκ0 : 0 ≤ κ := by have := fwdK₀_nonneg β₁ G L; positivity
  set c : Fin N → ℝ := fun i => ∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P
    + ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P + ∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P
    + ∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [hc]
    positivity
  set a : ℕ → ℝ := fun k => if h : k < N + 1 then
    ∫ ω, ‖u.X ⟨k, h⟩ ω - v.X ⟨k, h⟩ ω‖ ^ 2 ∂P else 0 with ha
  set b : ℕ → ℝ := fun j => if h : j < N then κ * τ * c ⟨j, h⟩ else 0 with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    simp only [hb]; split_ifs with h
    · have := hc0 ⟨j, h⟩; positivity
    · exact le_rfl
  have hrec : ∀ j < N, a (j + 1) ≤ (1 + κ * τ) * a j + b j := by
    intro j hj
    have h := S.forward_step hτ1 ⟨j, hj⟩
    simp only [ha, hb, dif_pos hj, dif_pos (show j + 1 < N + 1 by omega),
      dif_pos (show j < N + 1 by omega)]
    exact h
  have ha0 : 0 ≤ a 0 := by
    simp only [ha, dif_pos (show 0 < N + 1 by omega)]
    exact integral_nonneg fun _ => by positivity
  have hR : 1 ≤ 1 + κ * τ := by have : 0 ≤ κ * τ := by positivity
                                linarith
  have hfin := forward_recursion hR hb0 ha0 hrec k k.is_le
  have hk : a k = ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P := by
    simp only [ha, dif_pos k.is_lt]
  have h0 : a 0 = ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P := by
    simp only [ha, dif_pos (show 0 < N + 1 by omega)]
    exact integral_congr_ae (S.initial.mono fun ω hω => by
      simp only [Fin.zero_eta] at hω ⊢; rw [hω])
  have hsum : ∑ j ∈ range N, b j = κ * ∑ i : Fin N, c i * τ := by
    rw [← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hb, dif_pos i.is_lt]
    ring
  have hNτ : (N : ℝ) * τ = T := by
    simp only [hτ, stepSize]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := S.N_pos; omega)
    field_simp
  have hexp := one_add_pow_le_exp (by positivity : 0 ≤ κ * τ) hNτ
  rw [hk, h0, hsum] at hfin
  have hS0 : 0 ≤ ∑ i : Fin N, c i * τ := sum_nonneg fun i _ => mul_nonneg (hc0 i) hτ0
  have hξ0 : 0 ≤ ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  calc ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P
      ≤ (1 + κ * τ) ^ N * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + κ * ∑ i : Fin N, c i * τ) := hfin
    _ ≤ Real.exp (κ * T) * ((1 + κ) * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∑ i : Fin N, c i * τ)) := by
        have h2 : ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + κ * ∑ i : Fin N, c i * τ
            ≤ (1 + κ) * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + ∑ i : Fin N, c i * τ) := by
          have := mul_nonneg hκ0 hξ0
          linarith
        exact mul_le_mul hexp h2 (by linarith [mul_nonneg hκ0 hS0]) (Real.exp_pos _).le
    _ = fwdConst T β₁ G L * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + ∑ i : Fin N, c i * τ) := by
        simp only [fwdConst, hκ]; ring

end Setting

end Stab

end MVFBSDE
