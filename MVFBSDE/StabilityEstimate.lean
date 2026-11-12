/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.StabilityApriori
import MVFBSDE.StabilityAlgebra

/-!
# The two cases of the proof of Proposition 2.1

In the setting `Stab.Setting` (finite right-hand side), for a small step, the stability
estimate of Proposition 2.1 (arXiv v3; Proposition 2.4 of the journal version) in real numbers:
`𝔼|δX_k|² + 𝔼|δY_k|²` for every `k ≤ N` and `∑_{i<N} 𝔼|δZ_i|² τ_N + 𝔼|δM_N|²` are at most
`C D`, where `D = 𝔼|δξ₀|² + 𝔼|dg|² + ∑_{i<N} (𝔼|df_i|² + 𝔼|db_i|² + 𝔼|dσ_i|²) τ_N`. The constant
`C` and the admissible step depend only on `T`, the constants of (H.1) and a constant `c` of the
equivalence of norms, not on the dimension `d` or the probability space.

* `Stab.Setting.bound_case_one`: `β₁ > 0` and `c |·| ≤ |G^* ·|`.
* `Stab.Setting.bound_case_two`: `α, β₂ > 0` and `c |·| ≤ |G ·|`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

namespace Stab

/-- `a/(b + 1) · b ≤ a` for `a, b ≥ 0`. -/
lemma div_add_one_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (b + 1) * b ≤ a := by
  have h1 : (0 : ℝ) < b + 1 := by linarith
  have : a / (b + 1) * b ≤ a / (b + 1) * (b + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ha h1.le)
  rwa [div_mul_cancel₀ _ h1.ne'] at this

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- A lower bound `c |x| ≤ |f x|` gives `c² 𝔼|X|² ≤ 𝔼|f X|²`. -/
lemma integral_sq_lower {P : Measure Ω} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : E → F) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, c * ‖x‖ ≤ ‖f x‖)
    {X : Ω → E} (hX : MemLp X 2 P) (hfX : Integrable (fun ω => ‖f (X ω)‖ ^ 2) P) :
    c ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ ∫ ω, ‖f (X ω)‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono (hX.norm.integrable_sq.const_mul _) hfX fun ω => ?_
  have h := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (hf (X ω)) 2
  simpa only [mul_pow] using h

/-- The sum `∑ (a_i + b_i + c_i + e_i) τ` split into four sums. -/
lemma sum_add₄_mul {ι : Type*} (s : Finset ι) (a b c e : ι → ℝ) (τ : ℝ) :
    ∑ i ∈ s, (a i + b i + c i + e i) * τ
      = ∑ i ∈ s, a i * τ + ∑ i ∈ s, b i * τ + ∑ i ∈ s, c i * τ + ∑ i ∈ s, e i * τ := by
  simp only [add_mul, sum_add_distrib]

/-- `∑_{i<N} a_i τ ≤ T B` when every `a_i ≤ B`, `τ ≥ 0` and `N τ = T`. -/
lemma sum_mul_le_of_le {a : Fin N → ℝ} {B τ T : ℝ} (hτ : 0 ≤ τ) (hNτ : (N : ℝ) * τ = T)
    (h : ∀ i, a i ≤ B) : ∑ i : Fin N, a i * τ ≤ T * B := by
  calc ∑ i : Fin N, a i * τ ≤ ∑ _i : Fin N, B * τ :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) hτ
    _ = T * B := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hNτ]; ring

section Constants

variable (T α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (L c : ℝ)

/-- The constant `ε₁` of the first case. -/
def c1ε₁ : ℝ :=
  β₁ * c ^ 2 / 24 / (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ ^ 2
    * bwdConst T β₂ G L * ((1 + T) * fwdConst T β₁ G L) + 1)

/-- The constant `ε₂` of the first case. -/
def c1ε₂ : ℝ :=
  β₁ * c ^ 2 / 24 / (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2
    * ((1 + T) * fwdConst T β₁ G L) + 1)

/-- The constant `K_W` of the first case: `SY + SZ ≤ K_W D`. -/
def c1KW : ℝ :=
  1 + 8 * (c1ε₁ T β₁ β₂ G L c
      * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ ^ 2
      * bwdConst T β₂ G L
    + (1 / (4 * c1ε₁ T β₁ β₂ G L c) + 1 / (4 * c1ε₂ T β₁ G L c) + 1 + 1 / (2 * β₁)
      + ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2)) / (β₁ * c ^ 2)

/-- The constant of the first case. -/
def c1Const : ℝ :=
  fwdConst T β₁ G L * (1 + c1KW T β₁ β₂ G L c)
    + bwdConst T β₂ G L * ((1 + T) * (fwdConst T β₁ G L * (1 + c1KW T β₁ β₂ G L c)) + 1)

/-- The admissible step of the first case. -/
def c1Step : ℝ :=
  min (bwdStep β₂ G L) (β₁ * c ^ 2 / 24 / (aprioriConstant G β₁ β₂ L
    * ((1 + T) * fwdConst T β₁ G L) + aprioriConstant G β₁ β₂ L + 1))

/-- The constant `m₀ = min(1, α, β₂)` of the second case. -/
def c2m₀ : ℝ := min (min 1 α) β₂

/-- The constant `ε₁` of the second case. -/
def c2ε₁ : ℝ :=
  c2m₀ α β₂ * c ^ 2 / 12 / (‖LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose)‖ ^ 2 * bwdConst T β₂ G L + 1)

/-- The constant `ε₃` of the second case. -/
def c2ε₃ : ℝ :=
  c2m₀ α β₂ * c ^ 2 / 12 / ((‖LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose)‖ ^ 2 + ‖LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin G.transpose)‖ ^ 2)
    * ((1 + T) * bwdConst T β₂ G L) + 1)

/-- The constant `K_Q` of the second case: `𝔼|δX_N|² + ∑ 𝔼|δX_i|² τ_N ≤ K_Q D`. -/
def c2KQ : ℝ :=
  1 + 4 * (1 / (4 * c2ε₁ T α β₂ G L c) + 1 / c2m₀ α β₂ + 1 + 1 / (2 * c2ε₃ T α β₂ G L c)
    + ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2) / (c2m₀ α β₂ * c ^ 2)

/-- The constant of the second case. -/
def c2Const : ℝ :=
  fwdConst T β₁ G L * (1 + (1 + T) * (bwdConst T β₂ G L * (c2KQ T α β₂ G L c + 1)))
    + bwdConst T β₂ G L * (c2KQ T α β₂ G L c + 1)

/-- The admissible step of the second case. -/
def c2Step : ℝ :=
  min (bwdStep β₂ G L) (c2m₀ α β₂ * c ^ 2 / 12 / (aprioriConstant G β₁ β₂ L
    * ((1 + T) * bwdConst T β₂ G L + 1) + 1))

end Constants

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L lam : ℝ} {gen gen' : Generator Ω n m d}
  {s s' : Sources Ω n m d N} {ξ₀ ξ₀' : Ω → Vec n} {u v : Tuple Ω n m d N}

namespace Setting

variable (S : Setting P 𝓕 T N G α β₁ β₂ L lam gen gen' s s' ξ₀ ξ₀' W u v)
include S

set_option maxHeartbeats 1600000 in
-- The case assembles many estimates over many local definitions.
/-- **The first case** (`β₁ > 0`, `|G^* ·|` a norm). -/
theorem bound_case_one (hβ₁ : 0 < β₁) {c : ℝ} (hc : 0 < c)
    (hcy : ∀ y, c * ‖y‖ ≤ ‖Matrix.toEuclideanLin G.transpose y‖)
    (hcz : ∀ z : Mat m d, c * ‖z‖ ≤ ‖Mat.leftMul G.transpose z‖)
    (hτ : stepSize T N ≤ c1Step T β₁ β₂ G L c) :
    (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
      ≤ c1Const T β₁ β₂ G L c * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
    ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
        + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
      ≤ c1Const T β₁ β₂ G L c * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N) := by
  set τ := stepSize T N with hτdef
  have hτ0 : 0 ≤ τ := stepSize_nonneg S.T_pos.le N
  have hτB : τ ≤ bwdStep β₂ G L := hτ.trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := hτB.trans (min_le_left _ _)
  have hτA := hτ.trans (min_le_right _ _)
  have hNτ : (N : ℝ) * τ = T := by
    simp only [hτdef, stepSize]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := S.N_pos; omega)
    field_simp
  have hT0 : 0 ≤ T := S.T_pos.le
  have hcst := S.H1.monotone.constants
  -- the constants
  set KF := fwdConst T β₁ G L with hKF
  set KB := bwdConst T β₂ G L with hKB
  set CA := aprioriConstant G β₁ β₂ L with hCA
  set gx := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ with hgx
  set gy := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ with hgy
  have hKF0 : 0 ≤ KF := (fwdConst_pos T β₁ G L).le
  have hKB0 : 0 ≤ KB := (bwdConst_pos T β₂ G L).le
  have hCA0 : 0 ≤ CA := (aprioriConstant_pos G β₁ β₂ L).le
  have hc2 : 0 < c ^ 2 := by positivity
  have ha : 0 ≤ β₁ * c ^ 2 / 24 := by positivity
  set ε₁ := c1ε₁ T β₁ β₂ G L c with hε₁
  set ε₂ := c1ε₂ T β₁ G L c with hε₂
  have hε₁0 : 0 < ε₁ := by simp only [hε₁, c1ε₁]; positivity
  have hε₂0 : 0 < ε₂ := by simp only [hε₂, c1ε₂]; positivity
  -- the estimates, before the quantities are named
  have hA := fun (e₁ e₂ e₃ : ℝ) (h1 : 0 < e₁) (h2 : 0 < e₂) (h3 : 0 < e₃) =>
    S.apriori_real (ε₁ := e₁) (ε₂ := e₂) (ε₃ := e₃) h1 h2 h3
  have hF0 := fun k => S.forward_bound hτ1 k
  simp only [sum_add₄_mul] at hF0
  obtain ⟨hBy, hBz⟩ := S.backward_bound hτB
  -- the quantities
  set ξ := ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
  set Dg := ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
  set Sf := ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * τ
  set Sb := ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * τ
  set Sσ := ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * τ
  set SX := ∑ i : Fin N, (∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P) * τ
  set SY := ∑ i : Fin N, (∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P) * τ
  set SZ := ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * τ
  set xN := ∫ ω, ‖u.X (Fin.last N) ω - v.X (Fin.last N) ω‖ ^ 2 ∂P
  set y0 := ∫ ω, ‖u.Y 0 ω - v.Y 0 ω‖ ^ 2 ∂P
  set GXN := ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
  set SGX := ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G
    (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P) * τ
  set SGY := ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G.transpose
    (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P) * τ
  set SGZ := ∑ i : Fin N, (∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P) * τ
  set GY0 := ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)‖ ^ 2 ∂P
  have nn : ∀ {E : Type _} [NormedAddCommGroup E] (U : Ω → E), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun _ => by positivity
  have nns : ∀ {E : Type _} [NormedAddCommGroup E] (U : Fin N → Ω → E),
      0 ≤ ∑ i : Fin N, (∫ ω, ‖U i ω‖ ^ 2 ∂P) * τ :=
    fun U => sum_nonneg fun i _ => mul_nonneg (nn _) hτ0
  have hξ : 0 ≤ ξ := nn _
  have hDg : 0 ≤ Dg := nn _
  have hSf : 0 ≤ Sf := nns (fun i ω => df P T N lam gen gen' s s' v i ω)
  have hSb : 0 ≤ Sb := nns (fun i ω => db P T N lam gen gen' s s' v i ω)
  have hSσ : 0 ≤ Sσ := nns (fun i ω => dσ P T N lam gen gen' s s' v i ω)
  have hSX : 0 ≤ SX := nns (fun i ω => u.X i.castSucc ω - v.X i.castSucc ω)
  have hSY : 0 ≤ SY := nns (fun i ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
  have hSZ : 0 ≤ SZ := nns (fun i ω => u.Z i ω - v.Z i ω)
  have hxN : 0 ≤ xN := nn _
  have hGXN : 0 ≤ GXN := nn _
  have hSGX : 0 ≤ SGX := nns (fun i ω => Matrix.toEuclideanLin G
    (u.X i.castSucc ω - v.X i.castSucc ω))
  -- the norm relations
  have hGXN' : GXN ≤ gx ^ 2 * xN :=
    integral_norm_clm_sq_le (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G))
      (S.dX_mem (Fin.last N)).2
  have hSGX' : SGX ≤ gx ^ 2 * SX := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_norm_clm_sq_le
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)) (S.dX_mem _).2) hτ0
  have hGY0 : GY0 ≤ gy ^ 2 * y0 :=
    integral_norm_clm_sq_le (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin G.transpose)) (S.dY_mem 0).2
  have hSGY : c ^ 2 * SY ≤ SGY := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_sq_lower _ hc.le hcy (S.dY_mem _).2
      (((S.dY_mem _).clm (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin G.transpose))).2.norm.integrable_sq)) hτ0
  have hSGZ : c ^ 2 * SZ ≤ SGZ := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_sq_lower _ hc.le hcz (S.dZ_mem _).2
      (((S.dZ_mem _).clm (Mat.leftMulL G.transpose)).2.norm.integrable_sq)) hτ0
  -- the forward and backward estimates
  set Xh := KF * (ξ + SY + SZ + Sb + Sσ) with hXh
  have hF : ∀ k, ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P ≤ Xh := fun k =>
    (hF0 k).trans_eq (by rw [hXh]; ring)
  have hFx : xN ≤ Xh := hF _
  have hFs : SX ≤ T * Xh := sum_mul_le_of_le hτ0 hNτ fun i => hF _
  have hB : y0 ≤ KB * (xN + SX + Dg + Sf) := hBy 0
  -- the smallness conditions
  have h₁ : ε₁ * gy ^ 2 * KB * ((1 + T) * KF) ≤ β₁ * c ^ 2 / 24 := by
    have := div_add_one_mul_le ha (show 0 ≤ gy ^ 2 * KB * ((1 + T) * KF) by positivity)
    simp only [hε₁, c1ε₁]
    linarith [show β₁ * c ^ 2 / 24 / (gy ^ 2 * KB * ((1 + T) * KF) + 1) * gy ^ 2 * KB
      * ((1 + T) * KF) = β₁ * c ^ 2 / 24 / (gy ^ 2 * KB * ((1 + T) * KF) + 1)
        * (gy ^ 2 * KB * ((1 + T) * KF)) by ring]
  have h₂ : ε₂ * gx ^ 2 * ((1 + T) * KF) ≤ β₁ * c ^ 2 / 24 := by
    have := div_add_one_mul_le ha (show 0 ≤ gx ^ 2 * ((1 + T) * KF) by positivity)
    simp only [hε₂, c1ε₂]
    linarith [show β₁ * c ^ 2 / 24 / (gx ^ 2 * ((1 + T) * KF) + 1) * gx ^ 2 * ((1 + T) * KF)
      = β₁ * c ^ 2 / 24 / (gx ^ 2 * ((1 + T) * KF) + 1) * (gx ^ 2 * ((1 + T) * KF)) by ring]
  have hτA' : τ * (CA * ((1 + T) * KF) + CA + 1) ≤ β₁ * c ^ 2 / 24 := by
    have hd : 0 < CA * ((1 + T) * KF) + CA + 1 := by positivity
    have := mul_le_mul_of_nonneg_right hτA hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  have h₃ : CA * τ * ((1 + T) * KF) ≤ β₁ * c ^ 2 / 24 := by
    have : 0 ≤ τ * CA + τ := by positivity
    nlinarith
  have h₄ : CA * τ ≤ β₁ * c ^ 2 / 4 := by
    have : 0 ≤ τ * (CA * ((1 + T) * KF)) + τ := by positivity
    nlinarith
  -- the scalar core
  have hW := stab_case_one (T := T) (τ := τ) (ξ := ξ) (Dg := Dg) (Sf := Sf) (Sb := Sb)
    (Sσ := Sσ) (SX := SX) (SY := SY) (SZ := SZ) (xN := xN) (y0 := y0) (GXN := GXN) (SGX := SGX)
    (SGY := SGY) (SGZ := SGZ) (GY0 := GY0) (KF := KF) (KB := KB) (gx := gx) (gy := gy)
    (β₁ := β₁) (β₂ := β₂) (mα := min 1 α) (c := c ^ 2) (CA := CA) (ε₁ := ε₁) (ε₂ := ε₂)
    hT0 hτ0 hτ1 hξ hDg hSf hSb hSσ hSX hSY hSZ hxN hGXN hSGX hKF0 hKB0 hβ₁
    hcst.beta₂_nonneg (le_min zero_le_one hcst.alpha_nonneg) hCA0 hε₁0 hε₂0
    hA hGXN' hSGX' hGY0 hSGY hSGZ hFx hFs hB
    h₁ h₂ h₃ h₄
  set D := ξ + Dg + Sf + Sb + Sσ with hD
  set KW := c1KW T β₁ β₂ G L c with hKW
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hKW0 : 0 ≤ KW := by
    simp only [hKW, c1KW, ← hε₁, ← hε₂, ← hgx, ← hgy, ← hKB]; positivity
  have hWD : SY + SZ ≤ KW * D := by
    have hp : 0 < β₁ * c ^ 2 / 8 := by positivity
    have e : KW * D = (β₁ * c ^ 2 / 8 + ε₁ * gy ^ 2 * KB + (1 / (4 * ε₁) + 1 / (4 * ε₂) + 1
        + 1 / (2 * β₁) + gx ^ 2)) * D / (β₁ * c ^ 2 / 8) := by
      simp only [hKW, c1KW, ← hε₁, ← hε₂]
      field_simp
      ring
    rw [e, le_div_iff₀ hp]
    linarith
  have hXhD : Xh ≤ KF * (1 + KW) * D := by
    have : ξ + SY + SZ + Sb + Sσ ≤ (1 + KW) * D := by
      have : (1 + KW) * D = D + KW * D := by ring
      simp only [hD] at this ⊢
      linarith
    calc Xh = KF * (ξ + SY + SZ + Sb + Sσ) := rfl
      _ ≤ KF * ((1 + KW) * D) := mul_le_mul_of_nonneg_left this hKF0
      _ = KF * (1 + KW) * D := by ring
  have hBB : KB * (xN + SX + Dg + Sf) ≤ KB * ((1 + T) * (KF * (1 + KW)) + 1) * D := by
    have h1 : xN + SX + Dg + Sf ≤ (1 + T) * Xh + D := by
      have : (1 + T) * Xh = Xh + T * Xh := by ring
      simp only [hD]; linarith
    have h2 : (1 + T) * Xh ≤ (1 + T) * (KF * (1 + KW) * D) :=
      mul_le_mul_of_nonneg_left hXhD (by linarith)
    calc KB * (xN + SX + Dg + Sf) ≤ KB * ((1 + T) * Xh + D) :=
          mul_le_mul_of_nonneg_left h1 hKB0
      _ ≤ KB * ((1 + T) * (KF * (1 + KW) * D) + D) := by gcongr
      _ = KB * ((1 + T) * (KF * (1 + KW)) + 1) * D := by ring
  have hC : c1Const T β₁ β₂ G L c * D
      = KF * (1 + KW) * D + KB * ((1 + T) * (KF * (1 + KW)) + 1) * D := by
    simp only [c1Const, ← hKF, ← hKB, ← hKW]; ring
  refine ⟨fun k => ?_, ?_⟩
  · rw [hC]
    have := hF k
    have := hBy k
    linarith
  · rw [hC]
    have h0 : 0 ≤ KF * (1 + KW) * D := mul_nonneg (mul_nonneg hKF0 (by linarith)) hD0
    linarith

set_option maxHeartbeats 1600000 in
-- The case assembles many estimates over many local definitions.
/-- **The second case** (`α, β₂ > 0`, `|G ·|` a norm). -/
theorem bound_case_two (hα : 0 < α) (hβ₂ : 0 < β₂) {c : ℝ} (hc : 0 < c)
    (hcx : ∀ x, c * ‖x‖ ≤ ‖Matrix.toEuclideanLin G x‖)
    (hτ : stepSize T N ≤ c2Step T α β₁ β₂ G L c) :
    (∀ k : Fin (N + 1), ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P + ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
      ≤ c2Const T α β₁ β₂ G L c * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N)) ∧
    ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * stepSize T N
        + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
      ≤ c2Const T α β₁ β₂ G L c * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N
        + ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * stepSize T N) := by
  have hτB : stepSize T N ≤ bwdStep β₂ G L := hτ.trans (min_le_left _ _)
  have hτ1 : stepSize T N ≤ 1 := hτB.trans (min_le_left _ _)
  have hτA := hτ.trans (min_le_right _ _)
  -- the estimates, before the quantities are named
  have hA := fun (e₁ e₂ e₃ : ℝ) (h1 : 0 < e₁) (h2 : 0 < e₂) (h3 : 0 < e₃) =>
    S.apriori_real (ε₁ := e₁) (ε₂ := e₂) (ε₃ := e₃) h1 h2 h3
  have hF0 := fun k => S.forward_bound hτ1 k
  simp only [sum_add₄_mul] at hF0
  obtain ⟨hBy, hBz⟩ := S.backward_bound hτB
  set τ := stepSize T N with hτdef
  have hτ0 : 0 ≤ τ := stepSize_nonneg S.T_pos.le N
  have hNτ : (N : ℝ) * τ = T := by
    simp only [hτdef, stepSize]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := S.N_pos; omega)
    field_simp
  have hT0 : 0 ≤ T := S.T_pos.le
  have hcst := S.H1.monotone.constants
  -- the constants
  set KF := fwdConst T β₁ G L with hKF
  set KB := bwdConst T β₂ G L with hKB
  set CA := aprioriConstant G β₁ β₂ L with hCA
  set gx := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ with hgx
  set gy := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖ with hgy
  have hKF0 : 0 ≤ KF := (fwdConst_pos T β₁ G L).le
  have hKB0 : 0 ≤ KB := (bwdConst_pos T β₂ G L).le
  have hCA0 : 0 ≤ CA := (aprioriConstant_pos G β₁ β₂ L).le
  set m₀ := c2m₀ α β₂ with hm₀
  have hm₀0 : 0 < m₀ := lt_min (lt_min one_pos hα) hβ₂
  have hmα : m₀ ≤ min 1 α := min_le_left _ _
  have hmβ : m₀ ≤ β₂ := min_le_right _ _
  have hc2 : 0 < c ^ 2 := by positivity
  have ha : 0 ≤ m₀ * c ^ 2 / 12 := by positivity
  set ε₁ := c2ε₁ T α β₂ G L c with hε₁
  set ε₃ := c2ε₃ T α β₂ G L c with hε₃
  have hε₁0 : 0 < ε₁ := by simp only [hε₁, c2ε₁, ← hm₀, ← hgy, ← hKB]; positivity
  have hε₃0 : 0 < ε₃ := by simp only [hε₃, c2ε₃, ← hm₀, ← hgy, ← hKB]; positivity
  -- the quantities
  set ξ := ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
  set Dg := ∫ ω, ‖dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
  set Sf := ∑ i : Fin N, (∫ ω, ‖df P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * τ
  set Sb := ∑ i : Fin N, (∫ ω, ‖db P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * τ
  set Sσ := ∑ i : Fin N, (∫ ω, ‖dσ P T N lam gen gen' s s' v i ω‖ ^ 2 ∂P) * τ
  set SX := ∑ i : Fin N, (∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P) * τ
  set SY := ∑ i : Fin N, (∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P) * τ
  set SZ := ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * τ
  set xN := ∫ ω, ‖u.X (Fin.last N) ω - v.X (Fin.last N) ω‖ ^ 2 ∂P
  set y0 := ∫ ω, ‖u.Y 0 ω - v.Y 0 ω‖ ^ 2 ∂P
  set GXN := ∫ ω, ‖Matrix.toEuclideanLin G (u.X (Fin.last N) ω - v.X (Fin.last N) ω)‖ ^ 2 ∂P
  set SGX := ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G
    (u.X i.castSucc ω - v.X i.castSucc ω)‖ ^ 2 ∂P) * τ
  set SGY := ∑ i : Fin N, (∫ ω, ‖Matrix.toEuclideanLin G.transpose
    (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ ^ 2 ∂P) * τ
  set SGZ := ∑ i : Fin N, (∫ ω, ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ ^ 2 ∂P) * τ
  set GY0 := ∫ ω, ‖Matrix.toEuclideanLin G.transpose (u.Y 0 ω - v.Y 0 ω)‖ ^ 2 ∂P
  set M := ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
  have nn : ∀ {E : Type _} [NormedAddCommGroup E] (U : Ω → E), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun _ => by positivity
  have nns : ∀ {E : Type _} [NormedAddCommGroup E] (U : Fin N → Ω → E),
      0 ≤ ∑ i : Fin N, (∫ ω, ‖U i ω‖ ^ 2 ∂P) * τ :=
    fun U => sum_nonneg fun i _ => mul_nonneg (nn _) hτ0
  have hξ : 0 ≤ ξ := nn _
  have hDg : 0 ≤ Dg := nn _
  have hSf : 0 ≤ Sf := nns (fun i ω => df P T N lam gen gen' s s' v i ω)
  have hSb : 0 ≤ Sb := nns (fun i ω => db P T N lam gen gen' s s' v i ω)
  have hSσ : 0 ≤ Sσ := nns (fun i ω => dσ P T N lam gen gen' s s' v i ω)
  have hSX : 0 ≤ SX := nns (fun i ω => u.X i.castSucc ω - v.X i.castSucc ω)
  have hSY : 0 ≤ SY := nns (fun i ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
  have hSZ : 0 ≤ SZ := nns (fun i ω => u.Z i ω - v.Z i ω)
  have hxN : 0 ≤ xN := nn _
  have hM : 0 ≤ M := nn _
  have hSGY0 : 0 ≤ SGY := nns (fun i ω => Matrix.toEuclideanLin G.transpose
    (u.Y i.castSucc ω - v.Y i.castSucc ω))
  have hSGZ0 : 0 ≤ SGZ := nns (fun i ω => Mat.leftMul G.transpose (u.Z i ω - v.Z i ω))
  -- the norm relations
  have hGXN : c ^ 2 * xN ≤ GXN :=
    integral_sq_lower _ hc.le hcx (S.dX_mem _).2
      (((S.dX_mem _).clm (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin G))).2.norm.integrable_sq)
  have hSGX : c ^ 2 * SX ≤ SGX := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_sq_lower _ hc.le hcx (S.dX_mem _).2
      (((S.dX_mem _).clm (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin G))).2.norm.integrable_sq)) hτ0
  have hGY0 : GY0 ≤ gy ^ 2 * y0 :=
    integral_norm_clm_sq_le (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin G.transpose)) (S.dY_mem 0).2
  have hSGY : SGY ≤ gy ^ 2 * SY := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_norm_clm_sq_le
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)) (S.dY_mem _).2) hτ0
  have hSGZ : SGZ ≤ gy ^ 2 * SZ := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (integral_norm_sq_le_of_bound _
      (Mat.norm_leftMul_le G.transpose) (S.dZ_mem _).2
      ((S.dZ_mem _).clm (Mat.leftMulL G.transpose)).2) hτ0
  -- the backward estimate
  set B := xN + SX + Dg + Sf with hB
  have hBy0 : y0 ≤ KB * B := hBy 0
  have hBs : SY ≤ T * (KB * B) := sum_mul_le_of_le hτ0 hNτ fun i => hBy _
  have hBz' : SZ ≤ KB * B := by linarith
  -- the smallness conditions
  have h₁ : ε₁ * gy ^ 2 * KB ≤ m₀ * c ^ 2 / 12 := by
    have := div_add_one_mul_le ha (mul_nonneg (sq_nonneg gy) hKB0)
    simp only [hε₁, c2ε₁, ← hm₀, ← hgy, ← hKB]
    linarith [show m₀ * c ^ 2 / 12 / (gy ^ 2 * KB + 1) * gy ^ 2 * KB
      = m₀ * c ^ 2 / 12 / (gy ^ 2 * KB + 1) * (gy ^ 2 * KB) by ring]
  have h₂ : ε₃ * (gy ^ 2 + gy ^ 2) * ((1 + T) * KB) ≤ m₀ * c ^ 2 / 12 := by
    have := div_add_one_mul_le ha (show 0 ≤ (gy ^ 2 + gy ^ 2) * ((1 + T) * KB) from
      mul_nonneg (by positivity) (mul_nonneg (by linarith) hKB0))
    simp only [hε₃, c2ε₃, ← hm₀, ← hgy, ← hKB]
    linarith [show m₀ * c ^ 2 / 12 / ((gy ^ 2 + gy ^ 2) * ((1 + T) * KB) + 1)
      * (gy ^ 2 + gy ^ 2) * ((1 + T) * KB) = m₀ * c ^ 2 / 12 / ((gy ^ 2 + gy ^ 2)
        * ((1 + T) * KB) + 1) * ((gy ^ 2 + gy ^ 2) * ((1 + T) * KB)) by ring]
  have h₃ : CA * τ * ((1 + T) * KB + 1) ≤ m₀ * c ^ 2 / 12 := by
    have hd0 : 0 ≤ CA * ((1 + T) * KB + 1) :=
      mul_nonneg hCA0 (by have := mul_nonneg (show 0 ≤ 1 + T by linarith) hKB0; linarith)
    have hd : 0 < CA * ((1 + T) * KB + 1) + 1 := by linarith
    have := mul_le_mul_of_nonneg_right hτA hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at this
    have : CA * τ * ((1 + T) * KB + 1) = τ * (CA * ((1 + T) * KB + 1)) := by ring
    nlinarith
  -- the scalar core
  have hQ := stab_case_two (T := T) (τ := τ) (ξ := ξ) (Dg := Dg) (Sf := Sf) (Sb := Sb)
    (Sσ := Sσ) (SX := SX) (SY := SY) (SZ := SZ) (xN := xN) (y0 := y0) (GXN := GXN) (SGX := SGX)
    (SGY := SGY) (SGZ := SGZ) (GY0 := GY0) (KB := KB) (gx := gx) (gy := gy) (gz := gy)
    (β₁ := β₁) (β₂ := β₂) (mα := min 1 α) (m₀ := m₀) (c := c ^ 2) (CA := CA) (ε₁ := ε₁)
    (ε₃ := ε₃) hT0 hτ0 hτ1 hξ hDg hSf hSb hSσ hSX hSZ hxN hSGY0 hSGZ0 hKB0
    hcst.beta₁_nonneg hm₀0 hmα hmβ hc2 hCA0 hε₁0 hε₃0 hA hGXN hSGX hGY0 hSGY hSGZ hBy0 hBs
    hBz' h₁ h₂ h₃
  set D := ξ + Dg + Sf + Sb + Sσ with hD
  set KQ := c2KQ T α β₂ G L c with hKQ
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hKQ0 : 0 ≤ KQ := by
    simp only [hKQ, c2KQ, ← hε₁, ← hε₃, ← hgx, ← hm₀]; positivity
  have hQD : xN + SX ≤ KQ * D := by
    have hp : 0 < m₀ * c ^ 2 / 4 := by positivity
    have e : KQ * D = (m₀ * c ^ 2 / 4 + (1 / (4 * ε₁) + 1 / m₀ + 1 + 1 / (2 * ε₃) + gx ^ 2))
        * D / (m₀ * c ^ 2 / 4) := by
      simp only [hKQ, c2KQ, ← hε₁, ← hε₃, ← hgx, ← hm₀]
      field_simp
    rw [e, le_div_iff₀ hp]
    linarith
  have hBD : B ≤ (KQ + 1) * D := by
    have : (KQ + 1) * D = KQ * D + D := by ring
    simp only [hB, hD] at this ⊢
    linarith
  have hKBB : KB * B ≤ KB * (KQ + 1) * D := by
    calc KB * B ≤ KB * ((KQ + 1) * D) := mul_le_mul_of_nonneg_left hBD hKB0
      _ = KB * (KQ + 1) * D := by ring
  have hXh : ∀ k, ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P
      ≤ KF * (1 + (1 + T) * (KB * (KQ + 1))) * D := by
    intro k
    have h1 := hF0 k
    have h2 : ξ + (SY + SZ + Sb + Sσ) ≤ (1 + (1 + T) * (KB * (KQ + 1))) * D := by
      have : (1 + (1 + T) * (KB * (KQ + 1))) * D = D + T * (KB * (KQ + 1) * D)
          + KB * (KQ + 1) * D := by ring
      have : T * (KB * B) ≤ T * (KB * (KQ + 1) * D) := mul_le_mul_of_nonneg_left hKBB hT0
      simp only [hD] at *
      linarith
    calc ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P ≤ KF * (ξ + (SY + SZ + Sb + Sσ)) := h1
      _ ≤ KF * ((1 + (1 + T) * (KB * (KQ + 1))) * D) := mul_le_mul_of_nonneg_left h2 hKF0
      _ = KF * (1 + (1 + T) * (KB * (KQ + 1))) * D := by ring
  have hC : c2Const T α β₁ β₂ G L c * D
      = KF * (1 + (1 + T) * (KB * (KQ + 1))) * D + KB * (KQ + 1) * D := by
    simp only [c2Const, ← hKF, ← hKB, ← hKQ]; ring
  refine ⟨fun k => ?_, ?_⟩
  · rw [hC]
    have := hXh k
    have := hBy k
    linarith
  · rw [hC]
    have h0 : 0 ≤ KF * (1 + (1 + T) * (KB * (KQ + 1))) * D :=
      mul_nonneg (mul_nonneg hKF0 (by
        have := mul_nonneg (show 0 ≤ 1 + T by linarith)
          (mul_nonneg hKB0 (show 0 ≤ KQ + 1 by linarith))
        linarith)) hD0
    linarith

end Setting

end Stab

end MVFBSDE
