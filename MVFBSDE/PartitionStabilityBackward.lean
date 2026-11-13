/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PartitionStabilityForward
import MVFBSDE.StabilityBackward

/-!
# The backward estimate of Proposition 2.1 on a partition

The estimate `eq:deltaYZ_stab` of the proof of Proposition 2.1 (arXiv v3; Proposition 2.4 of the
journal version) on a partition whose steps are at most `Stab.bwdStep β₂ G L`: for every
`k ≤ N`, `𝔼|δY_k|²` and `∑_{i<N} 𝔼|δZ_i|² Δ_i + 𝔼|δM_N|²` are at most
`K_B (𝔼|δX_N|² + ∑_{i<N} 𝔼|δX_i|² Δ_i + 𝔼|dg|² + ∑_{i<N} 𝔼|df_i|² Δ_i)`, with the constant
`K_B = Stab.bwdConst T β₂ G L` of the uniform grid.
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

/-- **One backward step**: for `Δ_j ≤ bwdStep β₂ G L`,
`𝔼|δY_j|² + (Δ_j/2) 𝔼|δZ_j|² + 𝔼|ΔδM_j|²
  ≤ (1 + κ_B Δ_j) 𝔼|δY_{j+1}|² + Δ_j (𝔼|δX_j|² + 𝔼|df_j|²)`. -/
lemma backward_step (j : Fin N) (hτ : π.step j ≤ bwdStep β₂ G L) :
    ∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
        + (π.step j / 2 * ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P
          + ∫ ω, ‖increment (fun k ω => u.M k ω - v.M k ω) j ω‖ ^ 2 ∂P)
      ≤ (1 + (8 * bwdK₁ β₂ G L + 1) * π.step j)
          * ∫ ω, ‖u.Y j.succ ω - v.Y j.succ ω‖ ^ 2 ∂P
        + π.step j * (∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
          + ∫ ω, ‖df P π lam gen gen' s s' v j ω‖ ^ 2 ∂P) := by
  set τ := π.step j with hτdef
  have hτ0 : 0 ≤ τ := (π.step_pos j).le
  set K₁ := bwdK₁ β₂ G L with hK₁
  have hK₁0 : 0 < K₁ := bwdK₁_pos β₂ G L
  have hτ1 : τ ≤ 1 := hτ.trans (min_le_left _ _)
  have hτK : τ ≤ 1 / (4 * K₁) := hτ.trans (min_le_right _ _)
  have hτK' : τ * K₁ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hτK hK₁0.le
    rwa [show 1 / (4 * K₁) * K₁ = 1 / 4 by field_simp] at this
  set gx := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖
  obtain ⟨hl0, hl1⟩ := S.lam_mem
  have hc1 : |1 - lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set t := π.t j.castSucc
  obtain ⟨hΔf, hΔf2⟩ := coef_diff gen.f S.adapted.f S.lip_f S.u_mem
    S.v_mem j
  set x := ∫ ω, ‖u.X j.castSucc ω - v.X j.castSucc ω‖ ^ 2 ∂P
  set y := ∫ ω, ‖u.Y j.castSucc ω - v.Y j.castSucc ω‖ ^ 2 ∂P
  set y' := ∫ ω, ‖u.Y j.succ ω - v.Y j.succ ω‖ ^ 2 ∂P
  set z := ∫ ω, ‖u.Z j ω - v.Z j ω‖ ^ 2 ∂P
  set μ := ∫ ω, ‖increment (fun k ω => u.M k ω - v.M k ω) j ω‖ ^ 2 ∂P
  set Df := ∫ ω, ‖df P π lam gen gen' s s' v j ω‖ ^ 2 ∂P
  have hx0 : 0 ≤ x := integral_nonneg fun _ => by positivity
  have hy0 : 0 ≤ y := integral_nonneg fun _ => by positivity
  have hy'0 : 0 ≤ y' := integral_nonneg fun _ => by positivity
  have hz0 : 0 ≤ z := integral_nonneg fun _ => by positivity
  have hμ0 : 0 ≤ μ := integral_nonneg fun _ => by positivity
  have hDf0 : 0 ≤ Df := integral_nonneg fun _ => by positivity
  have hX := S.dX_mem j.castSucc
  have hY := S.dY_mem j.castSucc
  have hZ := S.dZ_mem j
  have hF1 : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₂ • Matrix.toEuclideanLin G
      (u.X j.castSucc ω - v.X j.castSucc ω) :=
    ((hX.clm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G))).const_smul
      β₂).const_smul (1 - lam)
  have hF : MemL2At P (𝓕 t) fun ω => (1 - lam) • β₂ • Matrix.toEuclideanLin G
      (u.X j.castSucc ω - v.X j.castSucc ω)
      + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
      + df P π lam gen gen' s s' v j ω :=
    (hF1.add (hΔf.const_smul lam)).add (S.df_mem j)
  have hA := hY.sub (hF.const_smul τ)
  -- the orthogonal decomposition
  have hdML2 : GridAdaptedL2On P 𝓕 π fun k ω => u.M k ω - v.M k ω := fun k => S.dM_mem k
  have hμ : MemLp (increment (fun k ω => u.M k ω - v.M k ω) j) 2 P :=
    (S.dM_mem j.succ).2.sub (S.dM_mem j.castSucc).2
  have hdec := integral_norm_add_mulVec_add_sq_on S.drv j hA hZ hμ
    (S.dM_mart.condExp_increment j)
    (condExp_outer_increment_eq_zero_on S.drv hdML2 S.dM_mart S.dM_orth j)
  have hstep : y' = ∫ ω, ‖(u.Y j.castSucc ω - v.Y j.castSucc ω) - τ • ((1 - lam) • β₂ •
          Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)
          + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
          + df P π lam gen gen' s s' v j ω)‖ ^ 2 ∂P + τ * z + μ := by
    rw [← hdec]
    exact integral_congr_ae ((S.backward j).mono fun ω hω => congrArg (fun w => ‖w‖ ^ 2) hω)
  -- Young with `ε = 1/(4K₁)`
  set ε := 1 / (4 * K₁) with hε
  have hε0 : 0 < ε := by positivity
  have hyoung := integral_norm_add_smul_sq_le hA.2 hF.2 hε0 hτ0
  beta_reduce at hyoung
  have hyy : ∫ ω, ‖(u.Y j.castSucc ω - v.Y j.castSucc ω) - τ • ((1 - lam) • β₂ •
          Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)
          + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
          + df P π lam gen gen' s s' v j ω) + τ • ((1 - lam) • β₂ •
          Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)
          + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
          + df P π lam gen gen' s s' v j ω)‖ ^ 2 ∂P = y := by
    simp only [sub_add_cancel]
    rfl
  rw [hyy] at hyoung
  -- the bound on the driver
  have hFb : ∫ ω, ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G
          (u.X j.castSucc ω - v.X j.castSucc ω)
        + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
        + df P π lam gen gen' s s' v j ω‖ ^ 2 ∂P ≤ K₁ * (x + y + z + Df) := by
    have h3 := integral_norm_add₃_sq_le
      (b := fun ω => lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j))
        - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))) hF1.2 (hΔf.2.const_smul lam) (S.df_L2 j)
    have h1 : ∫ ω, ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G
        (u.X j.castSucc ω - v.X j.castSucc ω)‖ ^ 2 ∂P ≤ β₂ ^ 2 * (gx ^ 2 * x) :=
      integral_smul_clm_sq_le (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G))
        hX.2 hc1 β₂
    have h2 : ∫ ω, ‖lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j))
        - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))‖ ^ 2 ∂P ≤ 4 * L ^ 2 * (x + y + z) :=
      (integral_norm_smul_sq_le hΔf.2 hc2).trans hΔf2
    have e : K₁ = 3 * (β₂ ^ 2 * gx ^ 2 + 4 * L ^ 2 + 1) := rfl
    have g1 : 0 ≤ β₂ ^ 2 * gx ^ 2 * (y + z + Df) := by positivity
    have g3 : 0 ≤ 4 * L ^ 2 * Df := by positivity
    have g4 : 0 ≤ x + y + z := by positivity
    refine h3.trans ?_
    rw [e]
    linarith
  -- the scalar argument
  have hr : τ / ε = 4 * K₁ * τ := by rw [hε]; field_simp
  rw [hr] at hyoung
  have hIF := mul_le_mul_of_nonneg_left hFb (show 0 ≤ τ * (ε + τ) by positivity)
  have hεK : τ * (ε + τ) * K₁ ≤ τ / 2 := by
    have h1 : ε * K₁ = 1 / 4 := by rw [hε]; field_simp
    have h2 : τ * K₁ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right hτK hK₁0.le
      rwa [show 1 / (4 * K₁) * K₁ = 1 / 4 by field_simp] at this
    have : (ε + τ) * K₁ ≤ 1 / 2 := by linarith
    calc τ * (ε + τ) * K₁ = τ * ((ε + τ) * K₁) := by ring
      _ ≤ τ * (1 / 2) := mul_le_mul_of_nonneg_left this hτ0
      _ = τ / 2 := by ring
  have hIF2 := mul_le_mul_of_nonneg_right hεK (show 0 ≤ x + y + z + Df by positivity)
  have hIA0 : 0 ≤ ∫ ω, ‖(u.Y j.castSucc ω - v.Y j.castSucc ω) - τ • ((1 - lam) • β₂ •
          Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)
          + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
          + df P π lam gen gen' s s' v j ω)‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  have h1 : y ≤ (1 + 4 * K₁ * τ) * ∫ ω, ‖(u.Y j.castSucc ω - v.Y j.castSucc ω) - τ •
          ((1 - lam) • β₂ • Matrix.toEuclideanLin G (u.X j.castSucc ω - v.X j.castSucc ω)
          + lam • (gen.f ω t (u.Θ j ω) (law P (u.Θ j)) - gen.f ω t (v.Θ j ω) (law P (v.Θ j)))
          + df P π lam gen gen' s s' v j ω)‖ ^ 2 ∂P + τ / 2 * (x + y + z + Df) := by
    have : τ * (ε + τ) * (K₁ * (x + y + z + Df)) = τ * (ε + τ) * K₁ * (x + y + z + Df) := by
      ring
    linarith
  exact bwd_scalar hK₁0 hτ0 hτ1 hx0 hy'0 hz0 hμ0 hDf0 h1 hstep

/-- The terminal estimate (`eq:delta-Y_N_estimate`):
`𝔼|δY_N|² ≤ K₂ (𝔼|δX_N|² + 𝔼|dg|²)` with `K₂ = 3 (‖G‖² + 4 L² + 1)`. -/
lemma terminal_bound :
    ∫ ω, ‖u.Y (Fin.last N) ω - v.Y (Fin.last N) ω‖ ^ 2 ∂P
      ≤ 3 * (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2 + 4 * L ^ 2 + 1)
        * (∫ ω, ‖u.X (Fin.last N) ω - v.X (Fin.last N) ω‖ ^ 2 ∂P
          + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P) := by
  set gx := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖
  set XN := u.X (Fin.last N)
  set XN' := v.X (Fin.last N)
  have hXN := (S.u_mem.X (Fin.last N)).2
  have hXN' := (S.v_mem.X (Fin.last N)).2
  obtain ⟨hl0, hl1⟩ := S.lam_mem
  have hc1 : |1 - lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨hΔg, hΔg2⟩ := lipschitz_diff_bound (φ := gen.g)
    (S.H1.lipschitz.ae.mono fun ω h => h.2) hXN hXN'
    (((measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN))
      (S.H1.measurable.g _ (law_mem_P2 hXN)) ((S.u_mem.X _).1.mono (𝓕.le _)).measurable).sub
      (measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN'))
      (S.H1.measurable.g _ (law_mem_P2 hXN')) ((S.v_mem.X _).1.mono (𝓕.le _)).measurable)
      ).aemeasurable |>.aestronglyMeasurable)
  have hGX : MemLp (fun ω => (1 - lam) • Matrix.toEuclideanLin G (XN ω - XN' ω)) 2 P :=
    ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)).comp_memLp'
      (hXN.sub hXN')).const_smul (1 - lam)
  rw [integral_congr_ae (S.terminal.mono fun ω hω => congrArg (fun w => ‖w‖ ^ 2) hω)]
  refine (integral_norm_add₃_sq_le (b := fun ω => lam • (gen.g ω (XN ω) (law P XN)
    - gen.g ω (XN' ω) (law P XN'))) hGX (hΔg.const_smul lam) S.dg_L2).trans ?_
  have h1 : ∫ ω, ‖(1 - lam) • Matrix.toEuclideanLin G (XN ω - XN' ω)‖ ^ 2 ∂P
      ≤ gx ^ 2 * ∫ ω, ‖XN ω - XN' ω‖ ^ 2 ∂P :=
    (integral_norm_smul_sq_le ((LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin G)).comp_memLp' (hXN.sub hXN')) hc1).trans
      (integral_norm_clm_sq_le _ (hXN.sub hXN'))
  have h2 := (integral_norm_smul_sq_le hΔg hc2).trans hΔg2
  have g1 : 0 ≤ ∫ ω, ‖XN ω - XN' ω‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  have g2 : 0 ≤ ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ => by positivity
  have g3 : 0 ≤ (gx ^ 2 + 4 * L ^ 2) * ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P := by
    positivity
  linarith

/-- The orthogonality of the increments of `δM`: `𝔼|δM_N|² = ∑_{j<N} 𝔼|ΔδM_j|²`. -/
lemma martingale_sum :
    ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
      = ∑ j : Fin N, ∫ ω, ‖increment (fun k ω => u.M k ω - v.M k ω) j ω‖ ^ 2 ∂P := by
  set mm : Fin (N + 1) → ℝ := fun k => ∫ ω, ‖u.M k ω - v.M k ω‖ ^ 2 ∂P with hmm
  have hdML2 : GridAdaptedL2On P 𝓕 π fun k ω => u.M k ω - v.M k ω := fun k => S.dM_mem k
  have hj : ∀ j : Fin N, mm j.succ - mm j.castSucc
      = ∫ ω, ‖increment (fun k ω => u.M k ω - v.M k ω) j ω‖ ^ 2 ∂P := by
    intro j
    have hμ : MemLp (increment (fun k ω => u.M k ω - v.M k ω) j) 2 P :=
      (S.dM_mem j.succ).2.sub (S.dM_mem j.castSucc).2
    have h0 : MemL2At P (𝓕 (π.t j.castSucc)) (fun _ => (0 : Mat m d)) :=
      ⟨stronglyMeasurable_const, MemLp.zero'⟩
    have h := integral_norm_add_mulVec_add_sq_on S.drv j (S.dM_mem j.castSucc) h0 hμ
      (S.dM_mart.condExp_increment j)
      (condExp_outer_increment_eq_zero_on S.drv hdML2 S.dM_mart S.dM_orth j)
    simp only [Mat.mulVec_zero_left, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, mul_zero] at h
    have e : ∀ ω, (u.M j.castSucc ω - v.M j.castSucc ω)
        + increment (fun k ω => u.M k ω - v.M k ω) j ω = u.M j.succ ω - v.M j.succ ω := by
      intro ω; simp only [increment_apply]; abel
    simp only [e] at h
    simp only [hmm, h]
    ring
  have h0 : mm 0 = 0 := by
    simp only [hmm]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    filter_upwards [S.u_mem.M_zero, S.v_mem.M_zero] with ω h1 h2
    simp [h1, h2]
  rw [← Finset.sum_congr rfl fun j _ => hj j, Fin.sum_succ_sub_castSucc N mm, h0, sub_zero]

/-- **The backward estimate** (`eq:deltaYZ_stab`): for `Δ_i ≤ bwdStep β₂ G L`, every
`𝔼|δY_k|²` and `∑_{i<N} 𝔼|δZ_i|² Δ_i + 𝔼|δM_N|²` are at most
`K_B (𝔼|δX_N|² + ∑_{i<N} 𝔼|δX_i|² Δ_i + 𝔼|dg|² + ∑_{i<N} 𝔼|df_i|² Δ_i)`. -/
theorem backward_bound (hτ : ∀ i, π.step i ≤ bwdStep β₂ G L) :
    (∀ k : Fin (N + 1), ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P
      ≤ bwdConst T β₂ G L * (∫ ω, ‖u.X (Fin.last N) ω - v.X (Fin.last N) ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P) * π.step i
        + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i)) ∧
    ∑ i : Fin N, (∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P) * π.step i
        + ∫ ω, ‖u.M (Fin.last N) ω - v.M (Fin.last N) ω‖ ^ 2 ∂P
      ≤ bwdConst T β₂ G L * (∫ ω, ‖u.X (Fin.last N) ω - v.X (Fin.last N) ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P) * π.step i
        + ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
        + ∑ i : Fin N, (∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P) * π.step i) := by
  set κ := 8 * bwdK₁ β₂ G L + 1 with hκ
  have hκ0 : 0 ≤ κ := by have := bwdK₁_pos β₂ G L; positivity
  set K₂ := 3 * (‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖ ^ 2 + 4 * L ^ 2
    + 1) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set E := Real.exp (κ * T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set xs : Fin N → ℝ := fun i => ∫ ω, ‖u.X i.castSucc ω - v.X i.castSucc ω‖ ^ 2 ∂P
  set zs : Fin N → ℝ := fun i => ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P
  set μs : Fin N → ℝ := fun i =>
    ∫ ω, ‖increment (fun k ω => u.M k ω - v.M k ω) i ω‖ ^ 2 ∂P
  set fs : Fin N → ℝ := fun i => ∫ ω, ‖df P π lam gen gen' s s' v i ω‖ ^ 2 ∂P
  set xN := ∫ ω, ‖u.X (Fin.last N) ω - v.X (Fin.last N) ω‖ ^ 2 ∂P
  set Dg := ∫ ω, ‖Stab.dg P N lam gen gen' s s' v ω‖ ^ 2 ∂P
  have hxs : ∀ i, 0 ≤ xs i := fun i => integral_nonneg fun _ => by positivity
  have hzs : ∀ i, 0 ≤ zs i := fun i => integral_nonneg fun _ => by positivity
  have hμs : ∀ i, 0 ≤ μs i := fun i => integral_nonneg fun _ => by positivity
  have hfs : ∀ i, 0 ≤ fs i := fun i => integral_nonneg fun _ => by positivity
  have hxN : 0 ≤ xN := integral_nonneg fun _ => by positivity
  have hDg : 0 ≤ Dg := integral_nonneg fun _ => by positivity
  set a : ℕ → ℝ := fun k => if h : k < N + 1 then
    ∫ ω, ‖u.Y ⟨k, h⟩ ω - v.Y ⟨k, h⟩ ω‖ ^ 2 ∂P else 0 with ha
  set e : ℕ → ℝ := fun j => if h : j < N then π.step ⟨j, h⟩ / 2 * zs ⟨j, h⟩ + μs ⟨j, h⟩
    else 0 with he
  set b : ℕ → ℝ := fun j => if h : j < N then π.step ⟨j, h⟩ * (xs ⟨j, h⟩ + fs ⟨j, h⟩) else 0 with hb
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    simp only [he]; split_ifs with h
    · have := hzs ⟨j, h⟩; have := hμs ⟨j, h⟩; have := π.step_pos ⟨j, h⟩; positivity
    · exact le_rfl
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    simp only [hb]; split_ifs with h
    · have := hxs ⟨j, h⟩; have := hfs ⟨j, h⟩; have := π.step_pos ⟨j, h⟩; positivity
    · exact le_rfl
  have hrec : ∀ j < N, a j + e j ≤ π.ratio κ j * a (j + 1) + b j := by
    intro j hj
    simp only [ha, he, hb, Partition.ratio, dif_pos hj, dif_pos (show j + 1 < N + 1 by omega),
      dif_pos (show j < N + 1 by omega)]
    exact S.backward_step ⟨j, hj⟩ (hτ _)
  have hrecb := backward_recursion_var (π.one_le_ratio hκ0) hb0 he0 hrec
  have hRpow : ∀ i ≤ N, ∏ j ∈ Ico i N, π.ratio κ j ≤ E := fun i hi =>
    π.prod_Ico_ratio_le_exp hκ0 hi
  have hSb : ∑ j ∈ range N, b j = ∑ i : Fin N, xs i * π.step i + ∑ i : Fin N, fs i * π.step i := by
    rw [← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hb, dif_pos i.is_lt, Fin.eta]
    ring
  have hSe : ∑ j ∈ range N, e j
      = ∑ i : Fin N, π.step i / 2 * zs i + ∑ i : Fin N, μs i := by
    rw [← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [he, dif_pos i.is_lt, Fin.eta]
  have hIco : ∀ i ≤ N, ∑ j ∈ Ico i N, b j ≤ ∑ j ∈ range N, b j := fun i _ => by
    rw [range_eq_Ico]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le i))
      fun j _ _ => hb0 j
  have haN : a N = ∫ ω, ‖u.Y (Fin.last N) ω - v.Y (Fin.last N) ω‖ ^ 2 ∂P := by
    simp only [ha, dif_pos (show N < N + 1 by omega)]; rfl
  have hterm := S.terminal_bound
  rw [← haN] at hterm
  set B := xN + ∑ i : Fin N, xs i * π.step i + Dg + ∑ i : Fin N, fs i * π.step i with hB
  have hSbB : 0 ≤ ∑ j ∈ range N, b j := sum_nonneg fun j _ => hb0 j
  -- the key bound `a i + … ≤ E (K₂ + 1) B`
  have hmain : ∀ i ≤ N, a i + ∑ j ∈ Ico i N, e j ≤ E * (K₂ + 1) * B := by
    intro i hi
    have h1 := hrecb i hi
    have haN0 : 0 ≤ a N := by rw [haN]; exact integral_nonneg fun _ => by positivity
    have h2 : a N + ∑ j ∈ Ico i N, b j ≤ (K₂ + 1) * B := by
      have := hIco i hi
      rw [hSb] at this
      have hB1 : 0 ≤ ∑ i : Fin N, xs i * π.step i :=
        sum_nonneg fun i _ => mul_nonneg (hxs i) (π.step_pos i).le
      have hB2 : 0 ≤ ∑ i : Fin N, fs i * π.step i :=
        sum_nonneg fun i _ => mul_nonneg (hfs i) (π.step_pos i).le
      have : K₂ * (xN + Dg) ≤ K₂ * B := mul_le_mul_of_nonneg_left (by linarith) hK₂0
      have : K₂ * B + B = (K₂ + 1) * B := by ring
      linarith
    have h3 : 0 ≤ a N + ∑ j ∈ Ico i N, b j :=
      add_nonneg haN0 (sum_nonneg fun j _ => hb0 j)
    calc a i + ∑ j ∈ Ico i N, e j ≤ (∏ j ∈ Ico i N, π.ratio κ j) * (a N + ∑ j ∈ Ico i N, b j) := h1
      _ ≤ E * ((K₂ + 1) * B) := mul_le_mul (hRpow i hi) h2 h3 hE0.le
      _ = E * (K₂ + 1) * B := by ring
  have hKB : bwdConst T β₂ G L = 2 * (E * (K₂ + 1)) := by
    simp only [bwdConst, hE, hκ, hK₂]; ring
  have hB0 : 0 ≤ B := by
    have hB1 : 0 ≤ ∑ i : Fin N, xs i * π.step i :=
      sum_nonneg fun i _ => mul_nonneg (hxs i) (π.step_pos i).le
    have hB2 : 0 ≤ ∑ i : Fin N, fs i * π.step i :=
      sum_nonneg fun i _ => mul_nonneg (hfs i) (π.step_pos i).le
    simp only [hB]; linarith
  have hEB : 0 ≤ E * (K₂ + 1) * B := mul_nonneg (mul_nonneg hE0.le (by linarith)) hB0
  refine ⟨fun k => ?_, ?_⟩
  · have h := hmain k k.is_le
    have hk : a k = ∫ ω, ‖u.Y k ω - v.Y k ω‖ ^ 2 ∂P := by simp only [ha, dif_pos k.is_lt]
    have hE' : 0 ≤ ∑ j ∈ Ico (k : ℕ) N, e j := sum_nonneg fun j _ => he0 j
    rw [hKB, ← hk]
    linarith
  · have h := hmain 0 (Nat.zero_le N)
    rw [← range_eq_Ico, hSe] at h
    have ha0 : 0 ≤ a 0 := by
      simp only [ha, dif_pos (show 0 < N + 1 by omega)]
      exact integral_nonneg fun _ => by positivity
    rw [S.martingale_sum, hKB]
    have hz : ∑ i : Fin N, zs i * π.step i = 2 * ∑ i : Fin N, π.step i / 2 * zs i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    change ∑ i : Fin N, zs i * π.step i + ∑ i : Fin N, μs i ≤ 2 * (E * (K₂ + 1)) * B
    have hμ0 : 0 ≤ ∑ i : Fin N, μs i := sum_nonneg fun i _ => hμs i
    linarith

end Setting

end StabOn

end MVFBSDE

