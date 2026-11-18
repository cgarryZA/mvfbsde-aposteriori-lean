/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Remarks
import MVFBSDEContinuous.Acceptance.Section5Standing
import MVFBSDEContinuous.Acceptance.Section4Remark41
import MVFBSDEContinuous.Acceptance.RefutationSettings

/-!
# Proofs and witnesses for Remarks 2.2 and 4.2

Proofs of the statements of `MVFBSDEContinuous.PaperSpec.Remarks`, refutations of the two
readings of Remark 2.2 that are false, the settings of their counterexamples
(`<name>_setting`), and witnesses for the hypotheses of the statements proved
(`<name>_hypotheses`).

* `rmk22_LQ_mfg`: at `c_g = 0` (and `x_0 = T = c_α = σ = c_x = h̄ = 1`) the generator of (5.1)
  satisfies (H.1)(1) for no constants (`lqGenerator_monotone_cg_pos`).
* `rmk22_LQ_control`: the generator of (5.8) with `β = 0` satisfies (H.1)(1) for no constants
  (`csGenerator_not_monotone`).
* `rmk42_modulus_vanishing`: `τ_N = T/N → 0`, and the modulus is continuous at `0` and vanishes
  there.
* `rmk42_rhs_vanishing`: the previous statement and the vanishing of `R_π` (Remark 4.1,
  `rmkR_vanishing`).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-! ### Remark 2.2 -/

/-- Remark 2.2 read for the mean field game (5.1) is false: at `c_g = 0` and
`x_0 = T = c_α = σ = c_x = h̄ = 1`, which satisfy `-c_x + h̄²/(4c_α) < 0`, the equation (5.1)
satisfies (H.1) for no constants. -/
theorem rmk22_LQ_mfg : ¬ PaperSpec.rmk22_LQ_mfg := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨G, α, β₁, β₂, L, hH⟩ := h 1 1 1 1 1 1 0 one_pos one_pos one_pos one_pos one_pos one_pos
    le_rfl (by norm_num) Ω P S
  exact lt_irrefl _ (lqGenerator_assumptionH1_cg_pos P S.filtration zero_le_one one_pos hH)

/-- The counterexample of `rmk22_LQ_mfg` lies in the paper's class: it is that of `lq_H1`, whose
generator is deterministic, hence adapted. -/
theorem rmk22_LQ_mfg_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 1 1 1 0).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 1 1 1 0).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 1 1 1 0).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 1 1 1 0).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 1 1 1 0).IsAdapted S.filtration 1 :=
  lq_H1_setting

/-- Remark 2.2 read for the control problem (5.8) with `β = 0` is false: for `n = 1`,
`T = γ = 1`, `σ = 1` and `x_0 = v_0 = 0`, the equation satisfies (H.1) for no constants. -/
theorem rmk22_LQ_control : ¬ PaperSpec.rmk22_LQ_control := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨G, α, β₁, β₂, L, hH⟩ := h 1 one_pos 1 one_pos 1 one_pos 1 Ω P S 0 0
    memL2At_zero memL2At_zero
  exact csGenerator_not_monotone one_pos P zero_le_one 0 1 1 G α β₁ β₂ hH.monotone

/-- The counterexample of `rmk22_LQ_control` lies in the paper's class: it is that of
`cs_linear_H1_H2`. -/
theorem rmk22_LQ_control_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration :=
  cs_linear_H1_H2_setting

theorem rmk22_LQ_some : PaperSpec.rmk22_LQ_some :=
  ⟨1, 1, 10 / 3, 7 / 10, 2, 2, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun Ω _ P _ S => ⟨_, _, _, _, _,
      lqGenerator_assumptionH1 P S.filtration (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩⟩

theorem rmk22_LQ_mfg_corrected : PaperSpec.rmk22_LQ_mfg_corrected := by
  intro x0 T cα s cx h cg _ hT hcα _ hcx hh hcond Ω _ P _ S
  refine ⟨⟨fun ⟨G, α, β₁, β₂, L, hH⟩ =>
      lqGenerator_assumptionH1_cg_pos P S.filtration hT.le hcα hH, fun hcg =>
      ⟨_, _, _, _, _, lqGenerator_assumptionH1 P S.filtration hcα hcx hh hcg hcond⟩⟩,
    fun hcg => ⟨_, lqGenerator_assumptionH1 P S.filtration hcα hcx hh hcg hcond⟩⟩

theorem rmk22_LQ_control_corrected : PaperSpec.rmk22_LQ_control_corrected := by
  intro n hn T hT γ _ σ Ω _ P _ S x0 v0 _ _ G α β₁ β₂ L hH
  exact csGenerator_not_monotone hn P hT.le 0 γ σ G α β₁ β₂ hH.monotone

/-- The hypotheses of `rmk22_LQ_mfg_corrected` hold together: the parameter values of
Section 5.1 (`x_0 = 1`, `T = 1`, `c_α = 10/3`, `σ = 0.7`, `c_x = 2`, `h̄ = 2`), with `c_g = 0.3`
and with `c_g = 0`, on a complete space with a Brownian setting in dimension one. -/
theorem rmk22_LQ_mfg_corrected_hypotheses :
    ∃ x0 T cα s cx h : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧
      -cx + h ^ 2 / (4 * cα) < 0 ∧ (0 : ℝ) < 3 / 10 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : BrownianSetting P 1), P.IsComplete :=
  ⟨1, 1, 10 / 3, 7 / 10, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, exists_complete_setting⟩

/-- The hypotheses of `rmk22_LQ_control_corrected` hold together: `n = 1`, `T = 1`, `γ = 0.3`
and, on a complete space with a Brownian setting in dimension one, the constant initial values
`x_0 = v_0 = e₁`. -/
theorem rmk22_LQ_control_corrected_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => oneVec 1) ∧ (0 : ℝ) < 3 / 10 :=
  cs_linear_H2_not_H1_hypotheses

/-! ### Remark 4.2 -/

theorem rmk42_modulus_vanishing : PaperSpec.rmk42_modulus_vanishing := by
  intro n m d T Ω _ P _ gen ρ hρ
  have h1 : Tendsto (fun N : ℕ => stepSize T N) atTop (𝓝 0) := by
    simpa [stepSize] using tendsto_const_div_atTop_nhds_zero_nat T
  have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (stepSize T N)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at this
  have h3 := hρ.continuousAt_zero.tendsto.comp h2
  rwa [hρ.map_zero] at h3

theorem rmk42_rhs_vanishing : PaperSpec.rmk42_rhs_vanishing := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol C
  have hω := rmk42_modulus_vanishing n m d T Ω P gen ρ hρ
  have hR := rmkR_vanishing n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol
  have h2 : Tendsto (fun N : ℕ => ρ (ENNReal.ofReal (stepSize T N)) ^ 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.pow (n := 2) hω
  have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (h2.add hR)
    (Or.inr ENNReal.ofReal_ne_top)
  simpa using h3

/-- The hypotheses of `rmk42_modulus_vanishing` hold together: on a complete space with a
Brownian setting `S` in dimension one and `T = 1`, the generator `terminalGenerator S 1`
satisfies (H.2) with the modulus `0`. -/
theorem rmk42_modulus_vanishing_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) := by
  obtain ⟨Ω, _, P, _, S, hc, -, h2, -⟩ := rmkR_vanishing_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h2⟩

/-- The hypotheses of `rmk42_rhs_vanishing` hold together: on a complete space with a Brownian
setting `S` in dimension one and `T = 1`, (H.1) and (H.2) for `terminalGenerator S 1` and the
solution `(termX S, termY S, termZ)` of (1.1). -/
theorem rmk42_rhs_vanishing_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ := by
  obtain ⟨Ω, _, P, _, S, hc, h1, h2, h3, -⟩ := rmkR_vanishing_hypotheses
  exact ⟨Ω, _, P, _, S, hc, h1, h2, h3⟩

end MVFBSDE.Acceptance
