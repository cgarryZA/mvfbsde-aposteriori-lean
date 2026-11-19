/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4Solved
import MVFBSDEContinuous.Acceptance.Section4PaperAE
import MVFBSDEContinuous.Acceptance.ContLinearCaseOne
import MVFBSDEContinuous.Acceptance.WellPosedStability
import MVFBSDEContinuous.Acceptance.WellPosedUnique
import MVFBSDEContinuous.Bridges.SquareIntegrability

/-!
# Section 4 and Lemma A.3 for the solution of (1.1)

The statements `<name>_solved` of `MVFBSDEContinuous.PaperSpec.Section4Solved`, each from
`fbsde_wellposed_M2` (a solution of (1.1) in `PaperSolutionAE` exists, and any two agree) and the
statement `<name>` for all solutions in `PaperSolutionAE`.

`fbsde_wellposed_M2` asks `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`. Under (H.2) this follows from the joint
measurability of the coefficient and its square integrability at every time, which (H.1)(3)
gives (`inM2_origin`, from `Bridges.inM2_of_memL2At`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace Section4Solved

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}

/-- A coefficient `φ` with `(ω, s, θ, μ) ↦ 1_{[0, T]}(s) φ(ω, s, θ, μ)` jointly measurable, square
integrable at the origin at every time and with a modulus in time at the origin lies at the
origin in `ℳ²(0, T)`. -/
theorem inM2_origin {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {T : ℝ} (hT : 0 < T)
    {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›}
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → E}
    (hφ : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)).prod
      ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
      fun q : (Ω × ℝ) × (Triple n m d × {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}) =>
        (Set.Icc 0 T).indicator (fun s => φ q.1.1 s q.2.1 q.2.2.1) q.1.2)
    (hL2 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => φ ω t 0 (Measure.dirac 0))
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone ρ) (h0 : ρ 0 = 0) (hc : ContinuousAt ρ 0)
    (hreg : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      ‖φ ω t 0 (Measure.dirac 0) - φ ω s 0 (Measure.dirac 0)‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) :
    InM2 P 𝓕 T fun t ω => φ ω t 0 (Measure.dirac 0) := by
  have hδ : Measure.dirac (0 : Triple n m d) ∈ P2 (Triple n m d) := dirac_zero_mem_P2
  have hin : Measurable[(inferInstance : MeasurableSpace (Ω × ℝ)),
      (inferInstance : MeasurableSpace (Ω × ℝ)).prod
        ((inferInstance : MeasurableSpace (Triple n m d)).prod (p2W2Borel n m d))]
      fun p : Ω × ℝ => (p, ((0 : Triple n m d),
        (⟨Measure.dirac 0, hδ⟩ : {μ : Measure (Triple n m d) // μ ∈ P2 (Triple n m d)}))) :=
    measurable_id.prodMk measurable_const
  refine Bridges.inM2_of_memL2At hT.le hmono h0 hc ?_ hL2 hreg
  exact hφ.comp hin

/-- Under (H.1), (H.2), adapted coefficients and `b`, `σ`, `f` jointly measurable, (1.1) has a
solution in `PaperSolutionAE`, every solution agrees with it, and it has every property `Q` that
all solutions in `PaperSolutionAE` have. -/
theorem hasUniqueSolutionWith_of (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    {S : Bridges.BrownianSettingOn P T d} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (hAd : gen.IsAdapted S.filtration T)
    (hσ : gen.SigmaMeasurableW2 T) (hb : gen.DriftMeasurableW2 T)
    (hf : gen.DriverMeasurableW2 T) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {Q : (ℝ → Ω → Vec n) → (ℝ → Ω → Vec m) → (ℝ → Ω → Mat m d) → Prop}
    (hQ : ∀ X Y Z, PaperSolutionAE S ξ₀ gen X Y Z → Q X Y Z) :
    PaperSpec.HasUniqueSolutionWith S ξ₀ gen Q := by
  have hδ : Measure.dirac (0 : Triple n m d) ∈ P2 (Triple n m d) := dirac_zero_mem_P2
  have hb0 : InM2 P S.filtration T fun t ω => gen.b ω t 0 (Measure.dirac 0) :=
    inM2_origin hT hb hH.integrable.coeff.b hρ.monotone hρ.map_zero hρ.continuousAt_zero
      (by filter_upwards [hρ.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).1)
  have hσ0 : InM2 P S.filtration T fun t ω => gen.σ ω t 0 (Measure.dirac 0) :=
    inM2_origin hT hσ hH.integrable.coeff.σ hρ.monotone hρ.map_zero hρ.continuousAt_zero
      (by filter_upwards [hρ.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).2.1)
  have hf0 : InM2 P S.filtration T fun t ω => gen.f ω t 0 (Measure.dirac 0) :=
    inM2_origin hT hf hH.integrable.coeff.f hρ.monotone hρ.map_zero hρ.continuousAt_zero
      (by filter_upwards [hρ.ae] with ω hω t ht s hs using (hω t ht s hs 0 _ hδ).2.2)
  obtain ⟨X, Y, Z, hs⟩ := fbsde_wellposed_M2.1 n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH
    hAd hσ hb hf hb0 hσ0 hf0
  exact ⟨X, Y, Z, hs, fun X' Y' Z' hs' => fbsde_wellposed_M2.2 n m d hn hm hd T hT Ω P S ξ₀ gen
    G α β₁ β₂ L hH hAd hσ hb hf hb0 X X' Y Y' Z Z' hs hs', hQ X Y Z hs⟩

end Section4Solved

open Section4Solved

/-- Proposition 4.1 (Proposition 4.2 of the journal version) for the solution of (1.1), with
adapted coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem time_error_adapted_paperAE_solved : PaperSpec.time_error_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    time_error_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ
      X Y Z hs

/-- Theorem 4.2 (Theorem 4.3 of the journal version), without the bound of `ℰ_π` by `ERR`, for
the solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem a_posterior_conts_adapted_paperAE_solved :
    PaperSpec.a_posterior_conts_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    a_posterior_conts_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ
      hρ X Y Z hs

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) for the
solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem efficient_T_adapted_paperAE_solved : PaperSpec.efficient_T_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    efficient_T_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ
      X Y Z hs

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), with `ERR_π`,
for the solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem reliable_T_errGrid_adapted_paperAE_solved :
    PaperSpec.reliable_T_errGrid_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    reliable_T_errGrid_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ
      hρ X Y Z hs

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) for the solution of
(1.1), with adapted coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem a_posterior_conts_errGrid_adapted_paperAE_solved :
    PaperSpec.a_posterior_conts_errGrid_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    a_posterior_conts_errGrid_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH
      hAd hσ ρ hρ X Y Z hs

/-- Corollary 4.3 (Corollary 4.5 of the journal version) for the solution of (1.1), with adapted
coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem deep_bsde_adapted_paperAE_solved : PaperSpec.deep_bsde_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ 𝒴 𝒵 h𝒴 h𝒵
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    deep_bsde_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ 𝒴 𝒵
      h𝒴 h𝒵 X Y Z hs

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, for the
solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem rmk43_loss_adapted_paperAE_solved : PaperSpec.rmk43_loss_adapted_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ 𝒴 𝒵 h𝒴 h𝒵
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    rmk43_loss_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ 𝒴 𝒵
      h𝒴 h𝒵 X Y Z hs

/-- Remark 4.1, the vanishing of the path regularity, for the solution of (1.1), with adapted
coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem rmkR_vanishing_paperAE_solved : PaperSpec.rmkR_vanishing_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    rmkR_vanishing_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hs

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 (Proposition 4.2 of the
journal version), for the solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly
measurable. -/
theorem time_error_constant_dependence_adapted_paperAE_solved :
    PaperSpec.time_error_constant_dependence_adapted_paperAE_solved := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := time_error_constant_dependence_adapted_paperAE T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd G hG hG₁ hG₂ Ω _ P _ S ξ₀ gen hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    h n m d hn hm hd G hG hG₁ hG₂ Ω P S ξ₀ gen hH hAd hσ ρ hρ X Y Z hs

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 (Theorem 4.3 of the journal
version), for the solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly
measurable. -/
theorem a_posterior_conts_constant_dependence_adapted_paperAE_solved :
    PaperSpec.a_posterior_conts_constant_dependence_adapted_paperAE_solved := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ :=
    a_posterior_conts_constant_dependence_adapted_paperAE T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd G hG hG₁ hG₂ Ω _ P _ S ξ₀ gen hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    h n m d hn hm hd G hG hG₁ hG₂ Ω P S ξ₀ gen hH hAd hσ ρ hρ X Y Z hs

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 (Corollary 4.5 of the
journal version), for the solution of (1.1), with adapted coefficients and `b`, `σ`, `f` jointly
measurable. -/
theorem deep_bsde_constant_dependence_adapted_paperAE_solved :
    PaperSpec.deep_bsde_constant_dependence_adapted_paperAE_solved := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := deep_bsde_constant_dependence_adapted_paperAE T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd G hG hG₁ hG₂ Ω _ P _ S ξ₀ gen hH hAd hσ hb hf ρ hρ 𝒴 𝒵 h𝒴 h𝒵
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    h n m d hn hm hd G hG hG₁ hG₂ Ω P S ξ₀ gen hH hAd hσ ρ hρ 𝒴 𝒵 h𝒴 h𝒵 X Y Z hs

/-- Remark 4.1, the rate under decoupling fields, for the solution of (1.1), with adapted
coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem rmkR_rate_decoupling_paperAE_solved : PaperSpec.rmkR_rate_decoupling_paperAE_solved := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs =>
    rmkR_rate_decoupling_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ
      X Y Z hs

/-- Lemma A.3 (the same number in the journal version) for the solution of (1.1), with adapted
coefficients and `b`, `σ`, `f` jointly measurable. -/
theorem a_prior_time_error_adapted_paperAE_solved :
    PaperSpec.a_prior_time_error_adapted_paperAE_solved := by
  intro n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  obtain ⟨C, hC, h⟩ := a_prior_time_error_adapted_paperAE n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ hε₁ hε₂
  refine ⟨C, hC, ?_⟩
  intro d hd Ω _ P _ S ξ₀ gen hH hAd hσ hb hf ρ hρ
  exact hasUniqueSolutionWith_of hn hm hd hT hH hAd hσ hb hf hρ fun X Y Z hs N hN u hu =>
    h d hd Ω P S ξ₀ gen hH hAd hσ ρ hρ N hN X Y Z hs u hu

section Witness

/-- The hypotheses common to the statements `<name>_solved` hold together: on a Brownian setting
`S` in dimension one read on `[0, 1]`, `terminalGenerator S 1` satisfies (H.1) and (H.2), and has
adapted, jointly measurable coefficients. -/
theorem section4_solved_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      (terminalGenerator S 1).DriftMeasurableW2 1 ∧
      (terminalGenerator S 1).DriverMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) := by
  obtain ⟨Ω, _, P, _, S, h1, ha, hσ, h2, -⟩ := fbsde_unique_timeRegular_hypotheses
  exact ⟨Ω, _, P, _, S, h1, ha, hσ, terminalGenerator_driftMeasurableW2 S 1 1,
    terminalGenerator_driverMeasurableW2 S 1 1, h2⟩

end Witness

end Acceptance

end MVFBSDE
