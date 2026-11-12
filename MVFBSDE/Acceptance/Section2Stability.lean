/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.StabilityTheorem
import MVFBSDE.Acceptance.Section2Continuation

/-!
# The stability estimate of Section 2

Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version) with adapted coefficients,
and its uniform form `UniformSourceStability`, in which the constant is chosen from
`n, m, T, G, α, β₁, β₂, L` before the dimension `d` and the probability space. From these,
Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) with adapted coefficients and
its dependence clause.

The step `τ₀` and the constant `C₀` are those of `Stab.exists_step_const`; `N₀ = ⌈T/τ₀⌉ + 1` and
`C = 2 C₀`.
-/

namespace MVFBSDE.Acceptance

open MeasureTheory

theorem stab_exp_adapted : PaperSpec.stab_exp_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α β₁ β₂ L hmeas hmono hlip hci had
  obtain ⟨τ₀, hτ₀, C₀, hC₀, H⟩ := Stab.exists_step_const hT L hmono.constants
  refine ⟨⌈T / τ₀⌉₊ + 1, by omega, 2 * C₀, by linarith, fun N hN hNN W hW lam hlam u s ξ₀ hu hs
    hξ husol u' gen' s' ξ₀' hu' _ _ had' hs' hξ' husol' => ?_⟩
  have hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L := ⟨hmeas, hmono, hlip, ⟨hξ, hci⟩⟩
  exact Stab.errorSq_le_of_real hT hH had had' hN hlam hs hs' hξ hξ' hW hu husol hu' husol' hC₀
    fun S => H S (Stab.stepSize_le_of_ge hτ₀ hNN)

/-- **Proposition 2.1 with adapted coefficients, uniform form**: the constant depends only on
`n, m, T, G, α, β₁, β₂, L`, and serves every dimension `d`, every probability space and every
adapted generator with (H.1) for these constants. -/
theorem uniformSourceStability : UniformSourceStability := by
  intro n m _ _ T hT G α β₁ β₂ L
  by_cases hc : MonotonicityConstants G α β₁ β₂
  · obtain ⟨τ₀, hτ₀, C₀, hC₀, H⟩ := Stab.exists_step_const hT L hc
    refine ⟨2 * C₀, by linarith, fun d _ Ω m0 P hP 𝓕 gen hmeas hmono hlip hci had =>
      ⟨⌈T / τ₀⌉₊ + 1, by omega, fun N hN hNN W hW lam hlam ξ₀ hξ₀ u s hu hs hsu u' s' hu' hs'
        hsu' => ?_⟩⟩
    have hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L := ⟨hmeas, hmono, hlip, ⟨hξ₀, hci⟩⟩
    refine (Stab.errorSq_le_of_real hT hH had had hN hlam hs hs' hξ₀ hξ₀ hW hu hsu hu' hsu' hC₀
      fun S => H S (Stab.stepSize_le_of_ge hτ₀ hNN)).trans_eq ?_
    congr 1
    simp [sourceGap, meanSq]
  · exact ⟨1, one_pos, fun d _ Ω m0 P hP 𝓕 gen _ hmono _ _ _ => absurd hmono.constants hc⟩

/-- Proposition 2.4 with adapted coefficients. -/
theorem moc_bwd_imp_adapted : PaperSpec.moc_bwd_imp_adapted :=
  moc_bwd_imp_adapted_of_stab_exp_adapted stab_exp_adapted

/-- Proposition 2.4 with adapted coefficients, with what `c₀` depends on. -/
theorem moc_bwd_imp_dependence_adapted : PaperSpec.moc_bwd_imp_dependence_adapted :=
  moc_bwd_imp_dependence_adapted_of_uniform uniformSourceStability

end MVFBSDE.Acceptance
