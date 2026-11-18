/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Justified
import MVFBSDE.Acceptance.Section2WellPosedness
import MVFBSDEContinuous.Acceptance.PrintedRefutationsInherited

/-!
# Proposition 2.4 with the constant of Proposition 2.1, adapted coefficients

* `stab_exp_dependence_adapted`: Proposition 2.1 with adapted coefficients and a constant chosen
  from the constants, with the step `τ₀` and the constant `C₀` of `Stab.exists_step_const`,
  `C = 2 C₀` and the threshold `⌈T/τ₀⌉ + 1`.
* `moc_bwd_imp_dependence_inherited_adapted`: Proposition 2.4 with adapted coefficients, that
  constant `C` and `c₀ = contLength C (contConstant T G β₁ β₂ L)`;
  `moc_bwd_imp_dependence_adapted_of_inherited` recovers `PaperSpec.moc_bwd_imp_dependence_adapted`
  from it, and `moc_bwd_imp_dependence_inherited_adapted_hypotheses` is a witness of its
  hypotheses for every constant the statement may choose.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- **Proposition 2.1 with adapted coefficients, with what its constant depends on.** -/
theorem stab_exp_dependence_adapted : PaperSpec.stab_exp_dependence_adapted := by
  intro n m _ _ T hT G α β₁ β₂ L
  by_cases hc : MonotonicityConstants G α β₁ β₂
  · obtain ⟨τ₀, hτ₀, C₀, hC₀, H⟩ := Stab.exists_step_const hT L hc
    refine ⟨2 * C₀, by linarith, fun d _ Ω m0 P hP 𝓕 gen hmeas hmono hlip hci had =>
      ⟨⌈T / τ₀⌉₊ + 1, by omega, fun N hN hNN W hW lam hlam u s ξ₀ hu hs hξ husol u' gen' s' ξ₀'
        hu' _ _ had' hs' hξ' husol' => ?_⟩⟩
    have hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L := ⟨hmeas, hmono, hlip, ⟨hξ, hci⟩⟩
    exact Stab.errorSq_le_of_real hT hH had had' hN hlam hs hs' hξ hξ' hW hu husol hu' husol'
      hC₀ fun S => H S (Stab.stepSize_le_of_ge hτ₀ hNN)
  · exact ⟨1, one_pos, fun d _ Ω m0 P hP 𝓕 gen _ hmono _ _ _ => absurd hmono.constants hc⟩

/-- **Proposition 2.4 with adapted coefficients, with what `c₀` depends on and the threshold of
Proposition 2.1**: the constant of `stab_exp_dependence_adapted` and the continuation length it
gives serve every threshold from which the estimate of Proposition 2.1 holds with that
constant. -/
theorem moc_bwd_imp_dependence_inherited_adapted :
    PaperSpec.moc_bwd_imp_dependence_inherited_adapted := by
  intro n m hn hm T hT G α β₁ β₂ L
  obtain ⟨C, hC, hU⟩ := stab_exp_dependence_adapted n m hn hm T hT G α β₁ β₂ L
  have hK := contConstant_nonneg hT.le G β₁ β₂ L
  refine ⟨C, hC, contLength C (contConstant T G β₁ β₂ L), contLength_mem_Ioo hC.le hK, hU,
    fun d hd Ω m0 P hP 𝓕 ξ₀ gen hH had N₀ hN₀ hst N hN hNN W hW lam₀ hlam₀ hwp lam hlam => ?_⟩
  have hstab := sourceStable_of_stabilityFromAdapted hH.measurable hH.integrable.coeff had hst hN
    hNN hW ⟨hlam₀.1, hlam₀.2.le⟩ hH.integrable.init
  have hstep := uniquelySolvable_add hT hN had hH.lipschitz hH.integrable.coeff hC.le
    (mul_sq_contLength_le hC.le hK (sub_nonneg.2 hlam.1.1) (by linarith [hlam.1.2])) hstab hwp
  rwa [add_sub_cancel] at hstep

/-- `PaperSpec.moc_bwd_imp_dependence_inherited_adapted` implies
`PaperSpec.moc_bwd_imp_dependence_adapted`: its threshold of Proposition 2.1 is one threshold of
the latter. -/
theorem moc_bwd_imp_dependence_adapted_of_inherited
    (h : PaperSpec.moc_bwd_imp_dependence_inherited_adapted) :
    PaperSpec.moc_bwd_imp_dependence_adapted := by
  intro n m hn hm T hT G α β₁ β₂ L
  obtain ⟨C, -, c₀, hc₀, hU, hstep⟩ := h n m hn hm T hT G α β₁ β₂ L
  refine ⟨c₀, hc₀, fun d hd Ω m0 P hP 𝓕 ξ₀ gen hH had => ?_⟩
  obtain ⟨N₀, hN₀, hst⟩ := hU d hd Ω m0 P hP 𝓕 gen hH.measurable hH.monotone hH.lipschitz
    hH.integrable.coeff had
  exact ⟨N₀, hN₀, hstep d hd Ω m0 P hP 𝓕 ξ₀ gen hH had N₀ hN₀ hst⟩

/-- The hypotheses of `moc_bwd_imp_dependence_inherited_adapted` hold together on the coin space
with `T = 1` for every constant `C` with which the estimate of Proposition 2.1 holds uniformly
for `G = I_1`, `α = β₁ = β₂ = L = 1`: the linear generator is adapted and satisfies (H.1) with
the initial value `coinInit` and these constants, the estimate holds with `C` from some `N₀`, and
for every `N ≥ N₀` the coin walk is a driving martingale and (2.3) is uniquely solvable for all
admissible sources at every `λ₀ ∈ [0, 1)`. Such a `C` exists (`stab_exp_dependence_adapted`). -/
theorem moc_bwd_imp_dependence_inherited_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      (∃ C : ℝ, 0 < C ∧ PaperSpec.UniformStabilityAdapted 1 1 1 1 1 1 1 1 C) ∧
      ∀ C : ℝ, PaperSpec.UniformStabilityAdapted 1 1 1 1 1 1 1 1 C →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        PaperSpec.StabilityFromAdapted coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1)
          1 1 1 N₀ C ∧
        ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
          UniquelySolvable coinMeasure coinFiltration 1 N 1 1 1 lam₀ coinInit
            (linearGenerator CoinSpace 1) (coinWalk 1 N) := by
  have hH := coin_assumptionH1
  have had : (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 :=
    linearGenerator_isAdapted coinFiltration 1
  refine ⟨inferInstance, hH, had,
    stab_exp_dependence_adapted 1 1 one_pos one_pos 1 one_pos 1 1 1 1 1, fun C hU => ?_⟩
  obtain ⟨N₀, hN₀, hst⟩ := hU 1 one_pos CoinSpace _ coinMeasure inferInstance coinFiltration
    (linearGenerator CoinSpace 1) hH.measurable hH.monotone hH.lipschitz hH.integrable.coeff had
  obtain ⟨N₁, hN₁, h⟩ := coin_uniquelySolvable
  refine ⟨max N₀ N₁, le_max_of_le_left hN₀, hst.mono (le_max_left _ _), fun N hNN =>
    ⟨hN₀.trans ((le_max_left _ _).trans hNN),
      isDrivingMartingale_coinWalk one_pos (hN₀.trans ((le_max_left _ _).trans hNN)),
      fun lam₀ hlam₀ => h N ((le_max_right _ _).trans hNN) lam₀ ⟨hlam₀.1, hlam₀.2.le⟩⟩⟩

end MVFBSDE.Acceptance
