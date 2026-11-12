/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4
import MVFBSDEContinuous.TimeError.Estimator
import MVFBSDE.Acceptance.Section3Reliability

/-!
# Proposition 4.1 with adapted coefficients

The time discretisation error of Proposition 4.1 (Proposition 4.2 of the journal version), for
generators with adapted coefficients. The grid values `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` of the solution
of (1.1) lie in `𝒮_N` (when `R_π < ∞`), their estimator is at most `K (ω̄(τ_N)² + R_π)`
(`ItoStep.estimator_gridTuple_le`), and Theorem 3.2 with adapted coefficients bounds their error
against a solution of (2.1) by `C ℰ_π`. That error is the left side of Proposition 4.1.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients. -/
theorem time_error_adapted : PaperSpec.time_error_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C₂, hC₂, N₀, h32⟩ := error_reliable_discrete_exp_adapted n m d hn hm hd T hT Ω P
    S.filtration ξ₀ gen G α β₁ β₂ L hH had
  have hK := ItoStep.timeErrorConst_pos hT L d
  refine ⟨C₂ * ItoStep.timeErrorConst T L d, mul_pos hC₂ hK, N₀, fun N hN hNN u hu => ?_⟩
  by_cases hR : pathRegularity P S.filtration T N X Y Z = ⊤
  · rw [hR, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hC₂ hK)).ne']
    exact le_top
  have hR' : pathRegularity P S.filtration T N X Y Z < ⊤ := lt_top_iff_ne_top.2 hR
  obtain ⟨-, -, hû⟩ := ItoStep.inSN_gridTuple hT hN hsol.X_mem hsol.Y_mem hsol.Z_mem hR'
    (S.gridW T N)
  have h := h32 N hN hNN (S.gridW T N) (S.isDrivingMartingale_gridW hT N) _ hû u hu
  have hest := ItoStep.estimator_gridTuple_le S hT hN hH had hρ hsol hR'
  have hlhs : errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
      = errorSq P T N (ItoStep.gridTuple P S.filtration T N X Y Z) u := by
    have hM : meanSq P (u.M (Fin.last N))
        = meanSq P (fun ω => (ItoStep.gridTuple P S.filtration T N X Y Z).M (Fin.last N) ω
          - u.M (Fin.last N) ω) := by
      simp [meanSq, ItoStep.gridTuple]
    rw [hM]
    rfl
  rw [hlhs]
  calc errorSq P T N (ItoStep.gridTuple P S.filtration T N X Y Z) u
      ≤ ENNReal.ofReal C₂ * estimator P T N ξ₀ gen (S.gridW T N)
          (ItoStep.gridTuple P S.filtration T N X Y Z) := h
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (ItoStep.timeErrorConst T L d)
          * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z)) :=
        mul_le_mul_right hest _
    _ = _ := by rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]

end MVFBSDE.Acceptance
