/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.AppendixA3Paper
import MVFBSDEContinuous.Bridges.HorizonM2AppendixA3
import MVFBSDEContinuous.Acceptance.AppendixA3Horizon
import MVFBSDEContinuous.Acceptance.Section4Paper

/-!
# Lemma A.3 in the paper's setting

The statement `a_prior_time_error_adapted_paper`, from `a_prior_time_error_adapted_on` and its
transfer to solutions in `ℳ²` (`PaperSpec.a_prior_time_error_adapted_on.of_solvesMVFBSDEOnM2`),
with the witness `a_prior_time_error_adapted_paper_hypotheses`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- Lemma A.3 (the same number in the journal version) in the paper's setting, with adapted
coefficients. -/
theorem a_prior_time_error_adapted_paper : PaperSpec.a_prior_time_error_adapted_paper := by
  have h := PaperSpec.a_prior_time_error_adapted_on.of_solvesMVFBSDEOnM2
    a_prior_time_error_adapted_on
  unfold PaperSpec.a_prior_time_error_adapted_paper
  simpa only [paperSolution_iff, sigmaMeasurableW2_iff] using h

/-- The hypotheses of Lemma A.3 in the paper's setting, `a_prior_time_error_adapted_paper`, hold
together at the instance of `time_error_adapted_paper_hypotheses`: on a complete space with a
Brownian setting `S` in dimension one, read on `[0, 1]` (`S.restrict 1`), (H.1) with
`G = 1, α = 0, β₁ = 1, β₂ = 0, L = 1`, adapted coefficients, the joint measurability of the
diffusion and (H.2) for `terminalGenerator S 1`, the solution `(termX S, termY S, termZ)` of (1.1)
on `[0, 1]` in the paper's class (`𝔼|Y_t|² = t`), and, for every `N ≥ 1`, the solution
`termTuple S 1 N` of (2.1). -/
theorem a_prior_time_error_adapted_paper_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      PaperSolution (S.restrict 1) 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
      ∀ N : ℕ, 1 ≤ N →
        IsSolution P (S.restrict 1).filtration 1 N 0 (terminalGenerator S 1)
          ((S.restrict 1).gridW N) (termTuple S 1 N) :=
  time_error_adapted_paper_hypotheses

end MVFBSDE.Acceptance
