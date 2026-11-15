/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Acceptance.Section3Reliability
import MVFBSDE.Acceptance.Section2WellPosedness
import MVFBSDE.Bridges.Driver

/-!
# The corrected statements read literally

Corollary 2.2, Theorem 3.2, Remark 3.1 and the equivalence of the estimator and the error with
adapted coefficients, read literally (`PaperSpec.*_literal_adapted`): the solution space of
Definition 2.1 on `[0, T]` and a family of drivers on `[0, T]` given before the constants. Each
follows from the grid statement with adapted coefficients: the grid tuple of a literal member is
a member of the Lean `𝒮_N` (`Bridges.LiteralInSN.inSN`), and the grid values of a driver on
`[0, T]` are a Lean driver (`Bridges.IsContinuousDriver.isDrivingMartingale`); the grid
statements' constants serve every grid driver, so in particular the given family.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE.Acceptance

open Bridges

theorem error_reliable_discrete_exp_literal_adapted :
    PaperSpec.error_reliable_discrete_exp_literal_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had W hW
  obtain ⟨C, hC, N₀, hall⟩ := error_reliable_discrete_exp_adapted n m d hn hm hd T hT Ω P 𝓕 ξ₀
    gen G α β₁ β₂ L hH had
  exact ⟨C, hC, N₀, fun N hN hN₀ _ _ _ _ ha _ _ _ _ hu hs =>
    hall N hN hN₀ _ ((hW N hN).isDrivingMartingale hT.le hN) _ (ha.inSN hT.le hN) _
      ⟨hu.inSN hT.le hN, hs⟩⟩

theorem constant_dependence_literal_adapted : PaperSpec.constant_dependence_literal_adapted := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, hall⟩ := constant_dependence_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω m0 P hP 𝓕 ξ₀ gen hH had W hW => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hall n m d hn hm hd G hκ hκ₁ hκ₂ Ω P 𝓕 ξ₀ gen hH had
  exact ⟨N₀, fun N hN hNN _ _ _ _ ha _ _ _ _ hu hs =>
    hN₀ N hN hNN _ ((hW N hN).isDrivingMartingale hT.le hN) _ (ha.inSN hT.le hN) _
      ⟨hu.inSN hT.le hN, hs⟩⟩

theorem estimator_equivalent_to_error_literal_adapted :
    PaperSpec.estimator_equivalent_to_error_literal_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had W hW
  obtain ⟨C, hC, N₀, hall⟩ := estimator_equivalent_to_error_adapted n m d hn hm hd T hT Ω P 𝓕
    ξ₀ gen G α β₁ β₂ L hH had
  exact ⟨C, hC, N₀, fun N hN hN₀ _ _ _ _ ha _ _ _ _ hu hs =>
    hall N hN hN₀ _ ((hW N hN).isDrivingMartingale hT.le hN) _ (ha.inSN hT.le hN) _
      ⟨hu.inSN hT.le hN, hs⟩⟩

theorem uniqueness_bwd_imp_literal_adapted : PaperSpec.uniqueness_bwd_imp_literal_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α β₁ β₂ L hmeas hmono hlip hci had W hW
  obtain ⟨N₀, hN₀, hall⟩ := uniqueness_bwd_imp_adapted n m d hn hm hd T hT Ω m0 P hP 𝓕 gen G α
    β₁ β₂ L hmeas hmono hlip hci had
  exact ⟨N₀, hN₀, fun N hN hNN lam hlam s hs ξ₀ hξ₀ _ _ _ _ _ _ _ _ hu hsu hv hsv =>
    hall N hN hNN _ ((hW N hN).isDrivingMartingale hT.le hN) lam hlam s hs ξ₀ hξ₀ _ _
      (hu.inSN hT.le hN) hsu (hv.inSN hT.le hN) hsv⟩

/-- Theorem 3.2 with adapted coefficients, read literally with one driver: the constant family
of `error_reliable_discrete_exp_literal_adapted`. -/
theorem error_reliable_discrete_exp_single_adapted :
    PaperSpec.error_reliable_discrete_exp_single_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had W hW
  exact error_reliable_discrete_exp_literal_adapted n m d hn hm hd T hT Ω P 𝓕 ξ₀ gen G α β₁ β₂
    L hH had (fun _ => W) hW

/-- Remark 3.1 with adapted coefficients, read literally with one driver: the constant family
of `constant_dependence_literal_adapted`. -/
theorem constant_dependence_single_adapted : PaperSpec.constant_dependence_single_adapted := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, hall⟩ := constant_dependence_literal_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  exact ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω m0 P hP 𝓕 ξ₀ gen hH had W hW =>
    hall n m d hn hm hd G hκ hκ₁ hκ₂ Ω P 𝓕 ξ₀ gen hH had (fun _ => W) hW⟩

/-- The equivalence of the estimator and the error with adapted coefficients, read literally
with one driver: the constant family of `estimator_equivalent_to_error_literal_adapted`. -/
theorem estimator_equivalent_to_error_single_adapted :
    PaperSpec.estimator_equivalent_to_error_single_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had W hW
  exact estimator_equivalent_to_error_literal_adapted n m d hn hm hd T hT Ω P 𝓕 ξ₀ gen G α β₁
    β₂ L hH had (fun _ => W) hW

end MVFBSDE.Acceptance
