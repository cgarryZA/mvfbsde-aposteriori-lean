/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5Standing
import MVFBSDEContinuous.Acceptance.Section5
import MVFBSDEContinuous.Acceptance.Section5Poles
import MVFBSDEContinuous.Acceptance.Section5Solutions

/-!
# The standing assumption (H.1) of Section 5.1 forces `c_g > 0`

`lqGenerator_monotone_cg_pos`: if the generator of (5.1) satisfies (H.1)(1) for some
`G ∈ ℝ^{1×1}` and constants `α, β₁, β₂`, then `c_g > 0`. Inputs that differ only in `z` force
`β₁ = 0`, hence `α > 0`; inputs that differ only in `y` force `G > 0`; the terminal inequality
then reads `α G² ≤ c_g G`.

`lq_mean_Y_defined_H1` follows from it and the mean formula for `c_g ≥ 0`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MVFBSDE.Acceptance

lemma toEuclideanLin_one_one (G : Matrix (Fin 1) (Fin 1) ℝ) (a : ℝ) :
    Matrix.toEuclideanLin G (oneVec a) = oneVec (G 0 0 * a) := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [Matrix.toLpLin_apply, oneVec, mul_comm]

lemma toEuclideanLin_transpose_one_one (G : Matrix (Fin 1) (Fin 1) ℝ) (a : ℝ) :
    Matrix.toEuclideanLin G.transpose (oneVec a) = oneVec (G 0 0 * a) := by
  rw [toEuclideanLin_one_one]
  rfl

lemma inner_oneVec (a b : ℝ) : ⟪oneVec a, oneVec b⟫_ℝ = a * b := by
  simp [oneVec, EuclideanSpace.inner_single_left]

/-- If the generator of (5.1) satisfies (H.1)(1) for some `G ∈ ℝ^{1×1}` and constants
`α, β₁, β₂`, on a probability space, with `c_α > 0` and `T ≥ 0`, then `c_g > 0`. -/
theorem lqGenerator_monotone_cg_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T cα s cx h cg : ℝ} (hT : 0 ≤ T) (hcα : 0 < cα)
    {G : Matrix (Fin 1) (Fin 1) ℝ} {α β₁ β₂ : ℝ}
    (hmon : MonotonicityH1 P T (lqGenerator Ω cα s cx h cg) G α β₁ β₂) : 0 < cg := by
  have hG : G 0 0 ≠ 0 := by
    intro h0
    have hG0 : G = 0 := by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      exact h0
    have := hmon.constants.rank
    rw [hG0, Matrix.rank_zero] at this
    omega
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hc : ∀ {E : Type} [NormedAddCommGroup E] (c : E), MemLp (fun _ : Ω => c) 2 P :=
    fun c => memLp_const c
  -- inputs differing in `z`
  set z : Mat 1 1 := Mat.ofMatrix (Matrix.single 0 0 1)
  have hGz : Mat.leftMul G.transpose z ≠ 0 := by
    intro h0
    have := congrArg (fun u : Mat 1 1 => u (0, 0)) h0
    exact hG (by
      simpa [z, Mat.leftMul, Mat.ofMatrix, Mat.toMatrix, Matrix.mul_apply, Matrix.single_apply]
        using this)
  have h1 := hmon.coeff 0 h0T (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => z)
    (fun _ => 0) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
  simp only [law_const, lqGenerator, integral_dirac, sub_self, map_zero, inner_zero_right,
    inner_zero_left, integral_zero, add_zero, neg_zero, norm_zero, sub_zero, Triple.y_mk,
    Triple.x_mk, smul_zero, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hpos1 : 0 < ‖Mat.leftMul G.transpose z‖ ^ 2 := by positivity
  have hb1 : β₁ = 0 := le_antisymm (by nlinarith) hmon.constants.beta₁_nonneg
  have hα : 0 < α := by linarith [hmon.constants.alpha_add_beta₁_pos]
  -- inputs differing in `y`
  have h2 := hmon.coeff 0 h0T (fun _ => 0) (fun _ => 0) (fun _ => oneVec 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
  simp only [law_const, lqGenerator, integral_dirac, sub_self, map_zero, inner_zero_right,
    inner_zero_left, integral_zero, add_zero, neg_zero, norm_zero, sub_zero, Triple.y_mk,
    Triple.x_mk, smul_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, hb1,
    zero_mul] at h2
  rw [← oneVec_smul, toEuclideanLin_transpose_one_one, inner_neg_left, inner_oneVec] at h2
  have hGpos : 0 < G 0 0 := by
    rcases lt_or_gt_of_ne hG with hn | hp
    · have : 0 < -(1 / cα * 1) * G 0 0 := by
        have : 0 < 1 / cα := by positivity
        nlinarith
      linarith
    · exact hp
  -- the terminal inequality
  have h3 := hmon.terminal (fun _ => oneVec 1) (fun _ => 0) (hc _) (hc _)
  simp only [law_const, lqGenerator, sub_zero, smul_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul, toEuclideanLin_one_one, mul_one, ← oneVec_smul, inner_oneVec,
    norm_oneVec, Real.norm_eq_abs, sq_abs] at h3
  have h4 : α * G 0 0 ≤ cg :=
    le_of_mul_le_mul_left (by nlinarith : G 0 0 * (α * G 0 0) ≤ G 0 0 * cg) hGpos
  nlinarith [mul_pos hα hGpos]

/-- If the generator of (5.1) satisfies (H.1) for some `G ∈ ℝ^{1×1}` and constants
`α, β₁, β₂, L`, on a probability space, with `c_α > 0` and `T ≥ 0`, then `c_g > 0`. -/
theorem lqGenerator_assumptionH1_cg_pos {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m0) {T x0 cα s cx h cg : ℝ} (hT : 0 ≤ T)
    (hcα : 0 < cα) {G : Matrix (Fin 1) (Fin 1) ℝ} {α β₁ β₂ L : ℝ}
    (hH1 : AssumptionH1 P 𝓕 T (lqInit x0) (lqGenerator Ω cα s cx h cg) G α β₁ β₂ L) :
    0 < cg :=
  lqGenerator_monotone_cg_pos P hT hcα hH1.monotone

/-- The mean of `Y` (lines 3323–3334), with its definedness, under the standing assumption of
Section 5.1 that (5.1) satisfies (H.1). -/
theorem lq_mean_Y_defined_H1 : PaperSpec.lq_mean_Y_defined_H1 := by
  intro x0 T cα s cx h cg hx0 hT hcα hs hcx hh Ω _ P _ S hH1 X Y Z hsol t ht
  obtain ⟨G, α, β₁, β₂, L, hA⟩ := hH1
  have hcg : 0 ≤ cg := (lqGenerator_assumptionH1_cg_pos P S.filtration hT.le hcα hA).le
  exact ⟨(lqEtaBar_defined_of_nonneg_cg hcα hcx hcg ht).1,
    (lqEtaBar_defined_of_nonneg_cg hcα hcx hcg ht).2,
    lq_mean_Y_nonneg_cg x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol t ht⟩

/-- The hypotheses of `lq_mean_Y_defined_H1` hold together: at `x_0 = T = c_α = 1`, `σ = 0.7`,
`c_x = 4`, `h̄ = 3`, `c_g = 2`, on a complete space with a Brownian setting in dimension one,
(5.1) satisfies (H.1) with the constants of `lq_H1_pos_cg` and has the solution of
`lqSolution_solves`. -/
theorem lq_mean_Y_defined_H1_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        (∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (α β₁ β₂ L : ℝ),
          AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) G α β₁ β₂ L) ∧
        ∃ (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
          SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨1, 1, 1, 7 / 10, 4, 3, 2, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, Ω, _, P, _, S, hc,
    ⟨_, _, _, _, _, lqGenerator_assumptionH1 P S.filtration (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩,
    _, _, _, lqSolution_solves S (by norm_num) (by norm_num)⟩

end MVFBSDE.Acceptance
