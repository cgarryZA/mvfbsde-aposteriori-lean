/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.AppendixA3
import MVFBSDEContinuous.LemmaA3.Main
import MVFBSDEContinuous.Acceptance.Section4Dependence

/-!
# Lemma A.3 with adapted coefficients

The a priori estimate of Lemma A.3 between the grid values `û = (X_{t_i}, Y_{t_i}, Z̄_i, 0)` of a
solution of (1.1) and a solution `u` of (2.1). The discrete form `LemmaA3.discrete_bound` (Lemma
A.2 between `u` and the auxiliary processes of `û`) bounds the left side by the `ε`-terms,
`C auxEstimator(û)` and `C τ_N^{1/2} ∑ 𝔼|δΘ_i|² τ_N`; the four terms `auxEstimator` are the
estimator (3.1) of `û` (`error_law_Theta_bar_bwd_imp`), which is at most
`timeErrorConst T L 1 · (ω̄(τ_N)² + R_π)` (`ItoStep.estimator_gridTuple_le_one`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Reliability

/-- `X̂_0 = ξ₀` for the grid values of a solution of (1.1). -/
lemma meanSq_init_gridTuple {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m d : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) {N : ℕ}
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) :
    meanSq P (fun ω => ξ₀ ω - (ItoStep.gridTuple P S.filtration T N X Y Z).X 0 ω) = 0 := by
  have h0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
  have hT0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [meanSq_congr_ae (V := fun _ => (0 : Vec n))]
  · simp [meanSq]
  filter_upwards [hsol.forward 0 hT0, ItoStep.itoIntegral_zero_ae S hsol.σ_mem] with ω h1 h2
  have hX0 : (ItoStep.gridTuple P S.filtration T N X Y Z).X 0 ω = X 0 ω := by
    change X (gridTime T N ((0 : Fin (N + 1)) : ℕ)) ω = X 0 ω
    rw [h0]
  rw [hX0, h1, h2, ItoStep.setIntegral_Icc_self]
  simp

/-- Lemma A.3 with adapted coefficients. -/
theorem a_prior_time_error_adapted : PaperSpec.a_prior_time_error_adapted := by
  intro n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  set D := LemmaA3.discConst T L G α β₁ β₂ ε₁ ε₂ with hD
  set K := ItoStep.timeErrorConst T L 1 with hK
  have hDK : D * (ENNReal.ofReal K + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (LemmaA3.discConst_ne_top _ _ _ _ _ _ _ _) (by simp)
  refine ⟨(D * (ENNReal.ofReal K + 1)).toReal + 1, by positivity, ?_⟩
  intro d hd Ω _ P _ S ξ₀ gen hH had ρ hρ N hN X Y Z hsol u hu
  have hC : ENNReal.ofReal ((D * (ENNReal.ofReal K + 1)).toReal + 1)
      = D * (ENNReal.ofReal K + 1) + 1 := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hDK,
      ENNReal.ofReal_one]
  set C := ENNReal.ofReal ((D * (ENNReal.ofReal K + 1)).toReal + 1) with hCdef
  have hDC : D ≤ C := by
    rw [hC]
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * (ENNReal.ofReal K + 1) := by gcongr; exact le_add_self
      _ ≤ _ := le_self_add
  have hDKC : D * ENNReal.ofReal K ≤ C := by
    rw [hC]
    calc D * ENNReal.ofReal K ≤ D * (ENNReal.ofReal K + 1) := by gcongr; exact le_self_add
      _ ≤ _ := le_self_add
  have hC0 : C ≠ 0 := by
    rw [hCdef]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  unfold PaperSpec.AprioriTimeErrorBound
  intro τ Gx Gty Gtz δX δY δZ
  by_cases hR : pathRegularity P S.filtration T N X Y Z = ⊤
  · rw [hR, add_top, ENNReal.mul_top hC0]
    simp
  have hR' : pathRegularity P S.filtration T N X Y Z < ⊤ := lt_top_iff_ne_top.2 hR
  obtain ⟨-, -, hû⟩ := ItoStep.inSN_gridTuple hT hN hsol.X_mem hsol.Y_mem hsol.Z_mem hR'
    (S.gridW T N)
  have hW := S.isDrivingMartingale_gridW hT N
  have hb := LemmaA3.discrete_bound hT hH had hN hW hû hu (meanSq_init_gridTuple S hT hsol) h₁ h₂
  have he : estimator P T N ξ₀ gen (S.gridW T N) (ItoStep.gridTuple P S.filtration T N X Y Z)
      = auxEstimator P T N ξ₀ gen (S.gridW T N) (ItoStep.gridTuple P S.filtration T N X Y Z) :=
    error_law_Theta_bar_bwd_imp n m d hn hm hd T hT Ω P S.filtration ξ₀ gen G α β₁ β₂ L hH N hN
      (S.gridW T N) hW _ hû
  have hest := ItoStep.estimator_gridTuple_le_one S hT hN hH had hρ hsol hR'
  rw [he] at hest
  refine hb.trans ?_
  gcongr ?_ + ?_ + ?_
  · exact le_rfl
  · calc D * auxEstimator P T N ξ₀ gen (S.gridW T N) (ItoStep.gridTuple P S.filtration T N X Y Z)
        ≤ D * (ENNReal.ofReal K * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
          + pathRegularity P S.filtration T N X Y Z)) := by gcongr
      _ = D * ENNReal.ofReal K * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
          + pathRegularity P S.filtration T N X Y Z) := by ring
      _ ≤ _ := mul_le_mul_left hDKC _
  · refine mul_le_mul (mul_le_mul_left hDC _) le_self_add (zero_le) (zero_le)

/-- The hypotheses of Lemma A.3 with adapted coefficients, `a_prior_time_error_adapted`, hold
together: on a complete space with a Brownian setting in dimension one and `T = 1`, (H.1) with
`G = 1, α = 0, β₁ = 1, β₂ = 0, L = 1`, adapted coefficients, (H.2), a solution of (1.1) with
`𝔼|Y_t|² = t`, and for every `N ≥ 1` a solution of (2.1). -/
theorem a_prior_time_error_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) :=
  time_error_adapted_hypotheses

/-- The hypotheses of Lemma A.3 as printed, `a_prior_time_error`, hold together at the instance
of `a_prior_time_error_adapted_hypotheses`. -/
theorem a_prior_time_error_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
          (termTuple S 1 N) :=
  time_error_hypotheses

end MVFBSDE.Acceptance
