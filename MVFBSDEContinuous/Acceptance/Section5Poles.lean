/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5
import MVFBSDEContinuous.Examples5.LQGeneralControl
import MVFBSDEContinuous.Examples5.LQNegative
import MVFBSDEContinuous.Examples5.LQPole
import MVFBSDEContinuous.Examples5.LQEtaBarPole
import MVFBSDEContinuous.Acceptance.Section5Rate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The solution of (5.1) where `η`, `η̄` have no pole, and a counterexample to the mean formula

Proofs of `lq_decouple_eta_no_pole`, `lq_Z_eta_no_pole` and `lq_mean_Y_etabar_no_pole` of
`MVFBSDEContinuous.PaperSpec.Section5` (lines 3310–3338 of arXiv v3, under the conditions that
the denominators of `η` and `η̄` do not vanish on `[0, T]`, `lqEta_noPole_iff`,
`lqEtaBar_noPole_iff`), their witnesses, and `lq_mean_Y_neg_cg`, which refutes the Lean
encoding of the printed `lq_mean_Y`, not the printed formula itself.

At `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 16`, `h̄ = 6`, `c_g = -4`, (5.1) has a solution
(`lqnSolution_solves`) with `𝔼[Y_1] = m_1 > 0`, while the encoded formula at `t = T` is
`x_0 η̄_T e^{…} = c_g e^{…} < 0` for every real value of the exponent (`lqEtaBar_terminal`). There
`η̄` has a pole in `(0, 1)` (`lqnEtaBar_pole`) and is not integrable on `[0, 1]`
(`not_intervalIntegrable_lqnEtaBar`), so the printed formula has no value: the paper's
representation of the mean is not well-defined at these parameters, which admit a solution and
lie outside the implicit restriction `c_g ≥ 0`. The encoding totalises the divergent integral.
`lq_mean_Y_defined_neg_cg` refutes `lq_mean_Y_defined`, the printed formula with its definedness
made part of the claim, by the failure of that definedness at the same solution.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.Acceptance

/-- The affine decoupling field (5.2) (lines 3310–3322), where `η` has no pole on `[0, T]`. -/
theorem lq_decouple_eta_no_pole : PaperSpec.lq_decouple_eta_no_pole := by
  intro x0 T cα s cx h cg _ hT hcα _ hcx _ hc Ω _ P _ S X Y Z hsol t ht
  exact lq_decouple_of_den hsol hcα hcx (fun r hr => (lqEtaDen_pos_of hcα hcx hc hr).ne') ht

/-- The affine decoupling field (5.2) (lines 3310–3322), for every `c_g`: where `η` has a pole
in `[0, T)`, (5.1) has no solution (`lq_not_solves_of_pole`). -/
theorem lq_decouple : PaperSpec.lq_decouple := by
  intro x0 T cα s cx h cg _ hT hcα hs hcx _ Ω _ P _ S X Y Z hsol t ht
  by_cases hc : 0 < cα * √(cx / cα) * Real.cosh (√(cx / cα) * T)
      + cg * Real.sinh (√(cx / cα) * T)
  · exact lq_decouple_of_den hsol hcα hcx (fun r hr => (lqEtaDen_pos_of hcα hcx hc hr).ne') ht
  · exact absurd hsol (lq_not_solves_of_pole hT hcα hs hcx hc)

/-- The control of (5.1) (lines 3335–3338), for every `c_g`: where `η` has a pole in `[0, T)`,
(5.1) has no solution (`lq_not_solves_of_pole`). -/
theorem lq_Z : PaperSpec.lq_Z := by
  intro x0 T cα s cx h cg _ hT hcα hs hcx _ Ω _ P _ S X Y Z hsol
  by_cases hc : 0 < cα * √(cx / cα) * Real.cosh (√(cx / cα) * T)
      + cg * Real.sinh (√(cx / cα) * T)
  · exact lq_Z_of_den hsol hT hcα hcx fun r hr => (lqEtaDen_pos_of hcα hcx hc hr).ne'
  · exact absurd hsol (lq_not_solves_of_pole hT hcα hs hcx hc)

/-- The mean of `Y` (lines 3323–3334), where `η̄` has no pole on `[0, T]`. -/
theorem lq_mean_Y_etabar_no_pole : PaperSpec.lq_mean_Y_etabar_no_pole := by
  intro x0 T cα s cx h cg _ hT hcα _ hcx _ hc Ω _ P _ S X Y Z hsol t ht
  exact lq_mean_Y_of_den hsol hcα hcx (fun r hr => (lqEtaBarDen_neg_of hcα hcx hc hr).ne) ht

/-- The control of (5.1) (lines 3335–3338), where `η` has no pole on `[0, T]`. -/
theorem lq_Z_eta_no_pole : PaperSpec.lq_Z_eta_no_pole := by
  intro x0 T cα s cx h cg _ hT hcα _ hcx _ hc Ω _ P _ S X Y Z hsol
  exact lq_Z_of_den hsol hT hcα hcx fun r hr => (lqEtaDen_pos_of hcα hcx hc hr).ne'

/-- The Lean encoding of the mean formula of (5.1) (lines 3323–3334), which totalises a divergent
integral, fails at `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 16`, `h̄ = 6`, `c_g = -4`: a solution
has `𝔼[Y_1] > 0`, while the encoded formula gives `c_g e^{…} < 0` at `t = T`. At these parameters
the printed formula itself is undefined (`η̄` has a pole in `(0, 1)`). -/
theorem lq_mean_Y_neg_cg : ¬ PaperSpec.lq_mean_Y := by
  intro hmean
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have h := hmean 1 1 1 (7 / 10) 16 6 (-4) one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S _ _ _ (lqnSolution_solves S (by norm_num) (by norm_num)) 1
    ⟨zero_le_one, le_rfl⟩
  rw [integral_lqnY_one S (by norm_num) (by norm_num),
    lqEtaBar_terminal (by norm_num) (by norm_num)] at h
  have hpos := lqnM_one_pos
  have hexp := Real.exp_pos (-(1 / 1) * ∫ u in (0 : ℝ)..1, lqEtaBar 1 16 6 (-4) 1 u)
  nlinarith

/-- At the parameters of `lq_mean_Y_neg_cg`, `η̄` has a pole on `[0, 1]`: the condition of
`lq_mean_Y_etabar_no_pole` fails (otherwise the formula would hold for the solution there). -/
theorem lq_neg_cg_etabar_pole :
    ¬ (0 < 1 * √((6 / (2 * 1)) ^ 2 + 16 / 1 : ℝ) * Real.cosh (√((6 / (2 * 1)) ^ 2 + 16 / 1 : ℝ) * 1)
      + (-4 - 6 / 2) * Real.sinh (√((6 / (2 * 1)) ^ 2 + 16 / 1 : ℝ) * 1)) := by
  intro hc
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have h := lq_mean_Y_etabar_no_pole 1 1 1 (7 / 10) 16 6 (-4) one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) hc Ω P S _ _ _
    (lqnSolution_solves S (by norm_num) (by norm_num)) 1 ⟨zero_le_one, le_rfl⟩
  rw [integral_lqnY_one S (by norm_num) (by norm_num),
    lqEtaBar_terminal (by norm_num) (by norm_num)] at h
  have hpos := lqnM_one_pos
  have hexp := Real.exp_pos (-(1 / 1) * ∫ u in (0 : ℝ)..1, lqEtaBar 1 16 6 (-4) 1 u)
  nlinarith

/-- The mean formula of (5.1) (lines 3323–3334), read with its definedness, fails at
`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 16`, `h̄ = 6`, `c_g = -4`: (5.1) has a solution there, and
`η̄` is not integrable on `[0, 1]`, so the printed expression has no value at `t = T`. -/
theorem lq_mean_Y_defined_neg_cg : ¬ PaperSpec.lq_mean_Y_defined := by
  intro hmean
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have h := hmean 1 1 1 (7 / 10) 16 6 (-4) one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S _ _ _ (lqnSolution_solves S (by norm_num) (by norm_num)) 1
    ⟨zero_le_one, le_rfl⟩
  exact not_intervalIntegrable_lqnEtaBar lqnPole_mem.2.le h.2.1

/-- The hypotheses of `lq_mean_Y_defined` hold together with `c_g < 0`: at `x_0 = T = c_α = 1`,
`σ = 0.7`, `c_x = 16`, `h̄ = 6`, `c_g = -4`, on a complete space with a Brownian setting in
dimension one. -/
theorem lq_mean_Y_defined_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ cg < 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨1, 1, 1, 7 / 10, 16, 6, -4, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, Ω, _, P, _, S, _, _, _, hc,
    lqnSolution_solves S (by norm_num) (by norm_num)⟩

/-- For `c_g ≥ 0`, the printed expression of the mean of `Y` is defined: for every `t ∈ [0, T]`
the denominator of `η̄_t` does not vanish and `η̄` is integrable on `[0, t]`. -/
theorem lqEtaBar_defined_of_nonneg_cg {cα cx h cg T : ℝ} (hcα : 0 < cα) (hcx : 0 < cx)
    (hcg : 0 ≤ cg) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    lqEtaBarDen cα cx h cg T t ≠ 0 ∧ IntervalIntegrable (lqEtaBar cα cx h cg T) volume 0 t :=
  ⟨(lqEtaBar_den_neg hcα hcx hcg ht.2).ne,
    ((continuousOn_lqEtaBar hcα hcx hcg 0).mono (by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable⟩

/-- The hypotheses of `lq_decouple_eta_no_pole` and `lq_Z_eta_no_pole` hold together with
`c_g < 0`: at `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 16`, `h̄ = 6`, `c_g = -4` (where `η ≡ -4`),
on a complete space with a Brownian setting in dimension one. -/
theorem lq_eta_no_pole_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ cg < 0 ∧
      0 < cα * √(cx / cα) * Real.cosh (√(cx / cα) * T) + cg * Real.sinh (√(cx / cα) * T) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨1, 1, 1, 7 / 10, 16, 6, -4, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, lqEta_neg_four_cond 1, Ω, _, P, _, S, _, _, _, hc,
    lqnSolution_solves S (by norm_num) (by norm_num)⟩

/-- The hypotheses of `lq_mean_Y_etabar_no_pole` hold together: the solution of
`lq_solution_exists` at `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, where
`c_g - h̄/2 > 0`. -/
theorem lq_mean_Y_etabar_no_pole_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧
      0 < cα * √((h / (2 * cα)) ^ 2 + cx / cα) * Real.cosh (√((h / (2 * cα)) ^ 2 + cx / cα) * T)
        + (cg - h / 2) * Real.sinh (√((h / (2 * cα)) ^ 2 + cx / cα) * T) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1), P.IsComplete ∧
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨1, 1, 1, 7 / 10, 4, 3, 2, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, ?_, Ω, _, P, _, S, lqX S (7 / 10), lqY S (7 / 10), lqZ (7 / 10), hc,
    lqSolution_solves S (by norm_num) (by norm_num)⟩
  have hρ : 0 < √((3 / (2 * 1)) ^ 2 + 4 / 1 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h1 := Real.cosh_pos (√((3 / (2 * 1)) ^ 2 + 4 / 1 : ℝ) * 1)
  have h2 : 0 ≤ Real.sinh (√((3 / (2 * 1)) ^ 2 + 4 / 1 : ℝ) * 1) :=
    Real.sinh_nonneg_iff.2 (by positivity)
  have : (0 : ℝ) < 2 - 3 / 2 := by norm_num
  positivity

end MVFBSDE.Acceptance
