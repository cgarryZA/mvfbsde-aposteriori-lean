/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.ProgressiveSolution
import MVFBSDEContinuous.Examples.BrownianTerminal

/-!
# The Brownian terminal example in the paper's class

The concrete solution `(termX S, termY S, termZ)` of `MVFBSDEContinuous/Examples/BrownianTerminal`
meets the hypotheses that `SolvesMVFBSDEM2.exists_solvesMVFBSDE` adds: it solves (1.1) in the
paper's class, its `X` and `Y` have continuous paths, and the diffusion `σ = I - z` of
`terminalGenerator S T` is progressively measurable. No statement of the paper is proved here.
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (S : BrownianSetting P 1) (T : ℝ)

/-- The diffusion `σ = I - z` of `terminalGenerator S T` is progressively measurable. -/
lemma terminalGenerator_isProgressiveσ :
    (terminalGenerator S T).IsProgressiveσ S.filtration T := by
  intro t _
  have heq : (fun q : (Ω × ℝ) × (Triple 1 1 1 × Measure (Triple 1 1 1)) =>
      (Set.Icc 0 t).indicator (fun s => (terminalGenerator S T).σ q.1.1 s q.2.1 q.2.2) q.1.2) =
      (Prod.snd ∘ Prod.fst ⁻¹' Set.Icc (0 : ℝ) t).indicator
        fun q => Mat.identity 1 - q.2.1.z := by
    funext q
    by_cases hq : q.1.2 ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show q ∈ (Prod.snd ∘ Prod.fst ⁻¹'
        Set.Icc (0 : ℝ) t : Set ((Ω × ℝ) × (Triple 1 1 1 × Measure (Triple 1 1 1)))) from hq)]
      rfl
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (show q ∉ (Prod.snd ∘ Prod.fst ⁻¹'
        Set.Icc (0 : ℝ) t : Set ((Ω × ℝ) × (Triple 1 1 1 × Measure (Triple 1 1 1)))) from hq)]
  rw [heq]
  exact (measurable_const.sub (Triple.continuous_z.measurable.comp
    (measurable_fst.comp measurable_snd))).indicator
    ((measurable_snd.comp measurable_fst) measurableSet_Icc)

/-- The forward component `X_t = -∫_0^t Y_s ds` has continuous paths. -/
lemma continuousOn_termX (ω : Ω) : ContinuousOn (fun t => termX S t ω) (Set.Icc 0 T) := by
  have hc : Continuous fun s => -termY S s ω := (continuous_termY S ω).neg
  have hprim : Continuous fun t => ∫ s in (0 : ℝ)..t, -termY S s ω :=
    intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0
  refine hprim.continuousOn.congr fun t ht => ?_
  simp only [termX]
  rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]

/-- The Brownian terminal example satisfies the hypotheses of
`SolvesMVFBSDEM2.exists_solvesMVFBSDE`: it solves (1.1) in the paper's class, `X` and `Y` have
continuous paths and the diffusion is progressively measurable. -/
theorem terminal_progressive_instance :
    SolvesMVFBSDEM2 S T 0 (terminalGenerator S T) (termX S) (termY S) termZ ∧
      (terminalGenerator S T).IsProgressiveσ S.filtration T ∧
      (∀ ω, ContinuousOn (fun s => termX S s ω) (Set.Icc 0 T)) ∧
      ∀ ω, ContinuousOn (fun s => termY S s ω) (Set.Icc 0 T) :=
  ⟨(terminalSolution_solves S T).solvesMVFBSDEM2, terminalGenerator_isProgressiveσ S T,
    continuousOn_termX S T, fun ω => (continuous_termY S ω).continuousOn⟩

end MVFBSDE
