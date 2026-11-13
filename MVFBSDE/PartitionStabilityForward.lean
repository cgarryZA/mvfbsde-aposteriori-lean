/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PartitionStabilitySetting
import MVFBSDE.StabilityForward

/-!
# The forward estimate of Proposition 2.1 on a partition

The estimate `eq:deltaX_stab` of the proof of Proposition 2.1 (arXiv v3; Proposition 2.4 of the
journal version) on a partition with steps `Δ_i ≤ 1`: for every `k ≤ N`,
`𝔼|δX_k|² ≤ K_F (𝔼|δξ₀|² + ∑_{i<N} (𝔼|δY_i|² + 𝔼|δZ_i|² + 𝔼|db_i|² + 𝔼|dσ_i|²) Δ_i)`, with the
constant `K_F = Stab.fwdConst T β₁ G L` of the uniform grid.

One step gives `𝔼|δX_{j+1}|² ≤ (1 + κΔ_j) 𝔼|δX_j|² + κΔ_j (…)_j`; the discrete Grönwall
recursion with the varying ratios `1 + κΔ_j` and `∏_j (1 + κΔ_j) ≤ e^{κT}` concludes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

section Recursions

/-- A product of factors at least `1` is at least `1`. -/
lemma one_le_prod_of_one_le {R : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (s : Finset ℕ) :
    1 ≤ ∏ j ∈ s, R j :=
  Finset.prod_induction R (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun j _ => hR j

/-- **Forward discrete Grönwall recursion with varying ratios.** If
`a_{j+1} ≤ R_j a_j + b_j` for `j < N` with `R_j ≥ 1`, `b ≥ 0` and `a_0 ≥ 0`, then
`a_k ≤ (∏_{j<N} R_j)(a_0 + ∑_{j<N} b_j)` for `k ≤ N`. -/
lemma forward_recursion_var {a b R : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hb : ∀ j, 0 ≤ b j)
    (ha0 : 0 ≤ a 0) {N : ℕ} (h : ∀ j < N, a (j + 1) ≤ R j * a j + b j) :
    ∀ k ≤ N, a k ≤ (∏ j ∈ range N, R j) * (a 0 + ∑ j ∈ range N, b j) := by
  have key : ∀ k ≤ N, a k ≤ (∏ j ∈ range k, R j) * (a 0 + ∑ j ∈ range k, b j) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hP1 := one_le_prod_of_one_le hR (range (k + 1))
      have hR0 : 0 ≤ R k := zero_le_one.trans (hR k)
      calc a (k + 1) ≤ R k * a k + b k := h k (by omega)
        _ ≤ R k * ((∏ j ∈ range k, R j) * (a 0 + ∑ j ∈ range k, b j))
            + (∏ j ∈ range (k + 1), R j) * b k := by
            gcongr
            exact le_mul_of_one_le_left (hb k) hP1
        _ = (∏ j ∈ range (k + 1), R j) * (a 0 + ∑ j ∈ range (k + 1), b j) := by
            rw [sum_range_succ, prod_range_succ]; ring
  intro k hk
  have hS : 0 ≤ a 0 + ∑ j ∈ range k, b j := add_nonneg ha0 (sum_nonneg fun j _ => hb j)
  have hsplit := prod_range_mul_prod_Ico R hk
  have hIco := one_le_prod_of_one_le hR (Ico k N)
  have hk1 := one_le_prod_of_one_le hR (range k)
  calc a k ≤ (∏ j ∈ range k, R j) * (a 0 + ∑ j ∈ range k, b j) := key k hk
    _ ≤ (∏ j ∈ range N, R j) * (a 0 + ∑ j ∈ range N, b j) := by
        have h1 : ∏ j ∈ range k, R j ≤ ∏ j ∈ range N, R j := by
          rw [← hsplit]; exact le_mul_of_one_le_right (by linarith) hIco
        have h2 : ∑ j ∈ range k, b j ≤ ∑ j ∈ range N, b j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j _ _ => hb j
        calc (∏ j ∈ range k, R j) * (a 0 + ∑ j ∈ range k, b j)
            ≤ (∏ j ∈ range N, R j) * (a 0 + ∑ j ∈ range k, b j) :=
              mul_le_mul_of_nonneg_right h1 hS
          _ ≤ (∏ j ∈ range N, R j) * (a 0 + ∑ j ∈ range N, b j) := by
              gcongr
              linarith

/-- **Backward discrete Grönwall recursion with varying ratios.** If
`a_j + e_j ≤ R_j a_{j+1} + b_j` for `j < N` with `R_j ≥ 1` and `b, e ≥ 0`, then
`a_i + ∑_{i ≤ j < N} e_j ≤ (∏_{i ≤ j < N} R_j)(a_N + ∑_{i ≤ j < N} b_j)`. -/
lemma backward_recursion_var {a b e R : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j) (hb : ∀ j, 0 ≤ b j)
    (he : ∀ j, 0 ≤ e j) {N : ℕ} (h : ∀ j < N, a j + e j ≤ R j * a (j + 1) + b j) :
    ∀ i ≤ N, a i + ∑ j ∈ Ico i N, e j
      ≤ (∏ j ∈ Ico i N, R j) * (a N + ∑ j ∈ Ico i N, b j) := by
  suffices H : ∀ d i, i + d = N →
      a i + ∑ j ∈ Ico i N, e j ≤ (∏ j ∈ Ico i N, R j) * (a N + ∑ j ∈ Ico i N, b j) by
    intro i hi
    exact H (N - i) i (by omega)
  intro d
  induction d with
  | zero => intro i hi; subst hi; simp
  | succ d ih =>
    intro i hi
    have hiN : i < N := by omega
    have ih' := ih (i + 1) (by omega)
    rw [sum_eq_sum_Ico_succ_bot hiN, sum_eq_sum_Ico_succ_bot hiN,
      prod_eq_prod_Ico_succ_bot hiN]
    have hE : 0 ≤ ∑ j ∈ Ico (i + 1) N, e j := sum_nonneg fun j _ => he j
    have hP := one_le_prod_of_one_le hR (Ico (i + 1) N)
    have hRi := hR i
    have hRk : 1 ≤ R i * ∏ j ∈ Ico (i + 1) N, R j := one_le_mul_of_one_le_of_one_le hRi hP
    calc a i + (e i + ∑ j ∈ Ico (i + 1) N, e j)
        ≤ R i * a (i + 1) + b i + R i * ∑ j ∈ Ico (i + 1) N, e j := by
          have := h i hiN
          have : ∑ j ∈ Ico (i + 1) N, e j ≤ R i * ∑ j ∈ Ico (i + 1) N, e j :=
            le_mul_of_one_le_left hE hRi
          linarith
      _ = R i * (a (i + 1) + ∑ j ∈ Ico (i + 1) N, e j) + b i := by ring
      _ ≤ R i * ((∏ j ∈ Ico (i + 1) N, R j) * (a N + ∑ j ∈ Ico (i + 1) N, b j))
            + (R i * ∏ j ∈ Ico (i + 1) N, R j) * b i := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih' (by linarith))
            (le_mul_of_one_le_left (hb i) hRk)
      _ = (R i * ∏ j ∈ Ico (i + 1) N, R j) * (a N + (b i + ∑ j ∈ Ico (i + 1) N, b j)) := by
          ring

variable {T : ℝ} {N : ℕ}

/-- The ratios `1 + κ Δ_j` of the recursions on a partition, extended by `1` beyond `N`. -/
def Partition.ratio (π : Partition T N) (κ : ℝ) (j : ℕ) : ℝ :=
  if h : j < N then 1 + κ * π.step ⟨j, h⟩ else 1

lemma Partition.one_le_ratio (π : Partition T N) {κ : ℝ} (hκ : 0 ≤ κ) (j : ℕ) :
    1 ≤ π.ratio κ j := by
  unfold Partition.ratio
  split_ifs with h
  · have := π.step_pos ⟨j, h⟩; nlinarith
  · exact le_rfl

/-- `∏_{j<N} (1 + κ Δ_j) ≤ e^{κ T}` on a partition of `[0, T]`. -/
lemma Partition.prod_ratio_le_exp (π : Partition T N) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∏ j ∈ range N, π.ratio κ j ≤ Real.exp (κ * T) := by
  rw [← Fin.prod_univ_eq_prod_range (π.ratio κ)]
  have e : ∀ i : Fin N, π.ratio κ i = 1 + κ * π.step i := fun i => by
    simp [Partition.ratio, i.is_lt]
  simp only [e]
  calc ∏ i : Fin N, (1 + κ * π.step i) ≤ ∏ i : Fin N, Real.exp (κ * π.step i) :=
        prod_le_prod (fun i _ => by have := π.step_pos i; positivity)
          (fun i _ => by linarith [Real.add_one_le_exp (κ * π.step i)])
    _ = Real.exp (κ * T) := by rw [← Real.exp_sum, ← mul_sum, π.sum_step]

/-- `∏_{i ≤ j < N} (1 + κ Δ_j) ≤ e^{κ T}`. -/
lemma Partition.prod_Ico_ratio_le_exp (π : Partition T N) {κ : ℝ} (hκ : 0 ≤ κ) {i : ℕ}
    (hi : i ≤ N) : ∏ j ∈ Ico i N, π.ratio κ j ≤ Real.exp (κ * T) := by
  refine le_trans ?_ (π.prod_ratio_le_exp hκ)
  rw [← prod_range_mul_prod_Ico (π.ratio κ) hi]
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_prod_of_one_le (π.one_le_ratio hκ) _))
    (one_le_prod_of_one_le (π.one_le_ratio hκ) _)

end Recursions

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

/-- **One forward step**: `𝔼|δX_{j+1}|² ≤ (1 + κΔ_j) 𝔼|δX_j|²
  + κΔ_j (𝔼|δY_j|² + 𝔼|δZ_j|² + 𝔼|db_j|² + 𝔼|dσ_j|²)` with `κ = 1 + 3 K₀`, for `Δ_j ≤ 1`. -/
lemma forward_step (j : Fin N) (hτ1 : π.step j ≤ 1) :
    ∫ ω, ‖u.X j.succ ω - v.X j.succ ω‖ ^ 2 ∂P
      ≤ (1 + (1 + 3 * fwdK₀ β₁ G L) * π.step j)
          * ∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
        + (1 + 3 * fwdK₀ β₁ G L) * π.step j
          * (∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
            + ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P
            + ∫ ω, ‖db P π lam gen gen' s s' v j ω‖ ^ 2 ∂P
            + ∫ ω, ‖dσ P π lam gen gen' s s' v j ω‖ ^ 2 ∂P) := by
  set τ := π.step j with hτ
  have hτ0 : 0 ≤ τ := (π.step_pos j).le
  set K₀ := fwdK₀ β₁ G L with hK₀
  set gy := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖
  set gz := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)‖
  obtain ⟨hl0, hl1⟩ := S.lam_mem
  have hc1 : |1 - lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set t := π.t j.castSucc
  -- the pieces of the step
  obtain ⟨hΔb, hΔb2⟩ := coef_diff gen.b S.adapted.b S.lip_b S.u_mem S.v_mem j
  obtain ⟨hΔσ, hΔσ2⟩ := coef_diff gen.σ S.adapted.σ S.lip_σ S.u_mem
    S.v_mem j
  set x := ∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
  set y := ∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
  set z := ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P
  set Db := ∫ ω, ‖db P π lam gen gen' s s' v j ω‖ ^ 2 ∂P
  set Dσ := ∫ ω, ‖dσ P π lam gen gen' s s' v j ω‖ ^ 2 ∂P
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
      + db P π lam gen gen' s s' v j ω :=
    (ha1.add (hΔb.const_smul lam)).add (S.db_mem j)
  have hB : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₁ • -Mat.leftMul G.transpose
      (u.Z j ω - v.Z j ω)
      + lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j)) - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))
      + dσ P π lam gen gen' s s' v j ω :=
    (hB1.add (hΔσ.const_smul lam)).add (S.dσ_mem j)
  have hp := hX.add (ha.const_smul τ)
  -- the orthogonal decomposition
  have hdec := integral_norm_add_mulVec_sq_on S.drv j hp hB
  have hstep : ∫ ω, ‖u.X j.succ ω - v.X j.succ ω‖ ^ 2 ∂P
      = ∫ ω, ‖(u.X j.castSucc ω - v.X j.castSucc ω) + τ • ((1 - lam) • β₁ •
          -Matrix.toEuclideanLin G.transpose (u.Y j.castSucc ω - v.Y j.castSucc ω)
          + lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j)) - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))
          + db P π lam gen gen' s s' v j ω)‖ ^ 2 ∂P
        + τ * ∫ ω, ‖(1 - lam) • β₁ • -Mat.leftMul G.transpose (u.Z j ω - v.Z j ω)
          + lam • (gen.σ ω t (u.Θ j ω) (law P (u.Θ j)) - gen.σ ω t (v.Θ j ω) (law P (v.Θ j)))
          + dσ P π lam gen gen' s s' v j ω‖ ^ 2 ∂P := by
    rw [← hdec]
    exact integral_congr_ae ((S.forward j).mono fun ω hω => congrArg (fun z => ‖z‖ ^ 2) hω)
  -- Young
  have hyoung := integral_norm_add_smul_sq_le hX.2 ha.2 one_pos hτ0
  rw [div_one] at hyoung
  -- the bounds on the coefficients
  have hA : ∫ ω, ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose
          (u.Y j.castSucc ω - v.Y j.castSucc ω)
        + lam • (gen.b ω t (u.Θ j ω) (law P (u.Θ j)) - gen.b ω t (v.Θ j ω) (law P (v.Θ j)))
        + db P π lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ K₀ * (x + y + z + Db) := by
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
        + dσ P π lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ K₀ * (x + y + z + Dσ) := by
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
        + db P π lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ 2 * τ * (K₀ * (x + y + z + Db)) := by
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

/-- **The forward estimate** (`eq:deltaX_stab`) on a partition with steps `Δ_i ≤ 1`: for every
`k ≤ N`, `𝔼|δX_k|² ≤ K_F (𝔼|δξ₀|² + ∑_{i<N} (𝔼|δY_i|² + 𝔼|δZ_i|² + 𝔼|db_i|² + 𝔼|dσ_i|²) Δ_i)`. -/
theorem forward_bound (hτ1 : ∀ i, π.step i ≤ 1) (k : Fin (N + 1)) :
    ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P
      ≤ fwdConst T β₁ G L * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P
            + ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P
            + ∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
            + ∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i) := by
  set κ := 1 + 3 * fwdK₀ β₁ G L with hκ
  have hκ0 : 0 ≤ κ := by have := fwdK₀_nonneg β₁ G L; positivity
  set c : Fin N → ℝ := fun i => ∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P
    + ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P + ∫ ω, ‖db P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
    + ∫ ω, ‖dσ P π lam gen gen' s s' v i ω‖ ^ 2 ∂P with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [hc]
    positivity
  set a : ℕ → ℝ := fun k => if h : k < N + 1 then
    ∫ ω, ‖u.X ⟨k, h⟩ ω - v.X ⟨k, h⟩ ω‖ ^ 2 ∂P else 0 with ha
  set b : ℕ → ℝ := fun j => if h : j < N then κ * π.step ⟨j, h⟩ * c ⟨j, h⟩ else 0 with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    simp only [hb]; split_ifs with h
    · have := hc0 ⟨j, h⟩; have := π.step_pos ⟨j, h⟩; positivity
    · exact le_rfl
  have hrec : ∀ j < N, a (j + 1) ≤ π.ratio κ j * a j + b j := by
    intro j hj
    have h := S.forward_step ⟨j, hj⟩ (hτ1 _)
    simp only [ha, hb, Partition.ratio, dif_pos hj, dif_pos (show j + 1 < N + 1 by omega),
      dif_pos (show j < N + 1 by omega)]
    exact h
  have ha0 : 0 ≤ a 0 := by
    simp only [ha, dif_pos (show 0 < N + 1 by omega)]
    exact integral_nonneg fun _ => by positivity
  have hfin := forward_recursion_var (π.one_le_ratio hκ0) hb0 ha0 hrec k k.is_le
  have hk : a k = ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P := by
    simp only [ha, dif_pos k.is_lt]
  have h0 : a 0 = ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P := by
    simp only [ha, dif_pos (show 0 < N + 1 by omega)]
    exact integral_congr_ae (S.initial.mono fun ω hω => by
      simp only [Fin.zero_eta] at hω ⊢; rw [hω])
  have hsum : ∑ j ∈ range N, b j = κ * ∑ i : Fin N, c i * π.step i := by
    rw [← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hb, dif_pos i.is_lt]
    ring
  have hexp := π.prod_ratio_le_exp hκ0
  rw [hk, h0, hsum] at hfin
  have hS0 : 0 ≤ ∑ i : Fin N, c i * π.step i :=
    sum_nonneg fun i _ => mul_nonneg (hc0 i) (π.step_pos i).le
  have hξ0 : 0 ≤ ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  calc ∫ ω, ‖u.X k ω - v.X k ω‖ ^ 2 ∂P
      ≤ (∏ j ∈ range N, π.ratio κ j)
          * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + κ * ∑ i : Fin N, c i * π.step i) := hfin
    _ ≤ Real.exp (κ * T) * ((1 + κ) * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P
          + ∑ i : Fin N, c i * π.step i)) := by
        have h2 : ∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + κ * ∑ i : Fin N, c i * π.step i
            ≤ (1 + κ) * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + ∑ i : Fin N, c i * π.step i) := by
          have := mul_nonneg hκ0 hξ0
          linarith
        exact mul_le_mul hexp h2 (by linarith [mul_nonneg hκ0 hS0]) (Real.exp_pos _).le
    _ = fwdConst T β₁ G L * (∫ ω, ‖ξ₀ ω - ξ₀' ω‖ ^ 2 ∂P + ∑ i : Fin N, c i * π.step i) := by
        simp only [fwdConst, hκ]; ring

end Setting

end StabOn

end MVFBSDE
