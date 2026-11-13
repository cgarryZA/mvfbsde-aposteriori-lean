/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Acceptance.LiteralCorrections
import MVFBSDEContinuous.Acceptance.PrintedRefutationsLiteral

/-!
# Witnesses for the corrected statements read literally

The hypotheses of `PaperSpec.*_literal_adapted` hold together on the completed Wiener space
with the adapted generator `cGrowthGenerator 0` (`b = 0`, `σ = -z`, `f = x`, `g = x`), the
family of drivers `N ↦ S.signDriver N`, and on every grid the step extensions of the zero tuple
and of the deterministic solution `unitTuple N` (`X = 1`, `Y_i = 1 + (N - i) τ_N`, `Z = 0`,
`M = 0`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The generator `cGrowthGenerator 0` (`b = 0`, `σ = -z`, `f = x`, `g = x`) is adapted to every
filtration. -/
lemma cGrowthGenerator_zero_isAdapted (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted 𝓕 T where
  b _ _ _ _ := measurable_const
  σ t _ _ _ := by
    simp only [cGrowthGenerator, zero_mul, zero_smul, add_zero]
    exact (Triple.continuous_z.measurable.comp (@measurable_snd _ _ (𝓕 t) _)).neg
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := @measurable_snd _ _ (𝓕 T) _

/-- The deterministic 4-tuple `X = 1`, `Y_i = 1 + (N - i) τ_N`, `Z = 0`, `M = 0` on `π_N`,
`T = 1`. -/
def unitTuple (N : ℕ) : Tuple Ω 1 1 1 N where
  X _ _ := EuclideanSpace.single 0 1
  Y i _ := (1 + ((N : ℝ) - (i : ℕ)) * stepSize 1 N) • EuclideanSpace.single 0 1
  Z _ _ := 0
  M _ _ := 0

lemma unitTuple_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) : InSN P 𝓕 1 N W (unitTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P 𝓕 1 N W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

/-- `unitTuple N` solves (2.1) for `cGrowthGenerator 0` with the initial value `1` and every
driving process. -/
lemma unitTuple_solvesScheme (P : Measure Ω) {N : ℕ} (W : Fin (N + 1) → Ω → Vec 1) :
    SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0) W (unitTuple N) where
  forward _ := ae_of_all _ fun ω => by
    ext k; fin_cases k
    simp [cGrowthGenerator, unitTuple, Tuple.Θ]
  backward i := ae_of_all _ fun ω => by
    ext k; fin_cases k
    simp only [increment_apply, cGrowthGenerator, unitTuple, Tuple.Θ, Triple.x_mk,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      PiLp.single_apply, if_true, mul_one, Fin.zero_eta, Fin.isValue, Mat.mulVec_apply,
      PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_self, Fin.val_succ,
      Fin.val_castSucc]
    push_cast
    ring
  initial := ae_of_all _ fun ω => rfl
  terminal := ae_of_all _ fun ω => by
    ext k; fin_cases k
    simp [cGrowthGenerator, unitTuple]

namespace Acceptance

open Bridges

/-- The hypotheses of Theorem 3.2 read literally with adapted coefficients,
`error_reliable_discrete_exp_literal_adapted`, hold together on the completed Wiener space:
`cGrowthGenerator 0` satisfies (H.1) with the initial value `1` and is adapted; every
`S.signDriver N` is a driver on `[0, 1]`; on every grid the step extension of the zero tuple is a
literal member and that of `unitTuple N` a literal solution of (2.1). The same instance serves
Remark 3.1 and the equivalence of the estimator and the error. -/
theorem error_reliable_discrete_exp_literal_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) 2 ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).X) (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (0 : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).M) ∧
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M) ∧
        SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0)
          (gridValues 1 N (S.signDriver N))
          (literalTuple 1 N (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
            (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S,
    cGrowthGenerator_assumptionH1 (fun _ => measurable_const) (fun _ _ => by simp) P _ 1,
    cGrowthGenerator_zero_isAdapted _ 1, fun N hN => S.isContinuousDriver_signDriver hN,
    fun N hN => ?_⟩
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (zero_inSN P S.filtration 1 N (S.signWalk N)) rfl (S.signDriver N)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (unitTuple_inSN P S.filtration N (S.signWalk N)) rfl (S.signDriver N)
  refine ⟨h0, h1, ?_⟩
  rw [e1]
  exact unitTuple_solvesScheme P _

/-- The hypotheses of Remark 3.1 read literally with adapted coefficients,
`constant_dependence_literal_adapted`, hold together at the instance of
`error_reliable_discrete_exp_literal_adapted_hypotheses` with `κ = κ₁ = κ₂ = 1`. -/
theorem constant_dependence_literal_adapted_hypotheses :
    specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) 2 ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).X) (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (0 : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).M) ∧
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M) ∧
        SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0)
          (gridValues 1 N (S.signDriver N))
          (literalTuple 1 N (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
            (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M)) :=
  ⟨specNorm_one_eq (k := 1) one_pos, error_reliable_discrete_exp_literal_adapted_hypotheses⟩

/-- The hypotheses of the equivalence of the estimator and the error read literally with adapted
coefficients, `estimator_equivalent_to_error_literal_adapted`, are those of
`error_reliable_discrete_exp_literal_adapted`. -/
theorem estimator_equivalent_to_error_literal_adapted_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) 2 ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ N : ℕ, 1 ≤ N →
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).X) (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (0 : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (0 : Tuple Ω 1 1 1 N).M) ∧
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M) ∧
        SolvesScheme P 1 N unitInit (cGrowthGenerator fun _ _ => 0)
          (gridValues 1 N (S.signDriver N))
          (literalTuple 1 N (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
            (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M)) :=
  error_reliable_discrete_exp_literal_adapted_hypotheses

/-- The hypotheses of Corollary 2.2 read literally with adapted coefficients,
`uniqueness_bwd_imp_literal_adapted`, hold together on the completed Wiener space:
`cGrowthGenerator 0` satisfies the parts of (H.1) the corollary asks and is adapted; every
`S.signDriver N` is a driver on `[0, 1]`; on every grid, at `λ₀ = 1` with zero sources and the
initial value `1`, the step extension of `unitTuple N` is a literal solution of (2.3) (two
solutions of the same system can only be one, if the corollary holds). -/
theorem uniqueness_bwd_imp_literal_adapted_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsMeasurable (m0 := m0) 1 ∧
      MonotonicityH1 P 1 (cGrowthGenerator fun _ _ => 0) 1 1 0 (3 / 4) ∧
      LipschitzH1 P 1 (cGrowthGenerator fun _ _ => 0) 2 ∧
      CoeffIntegrability P S.filtration 1 (cGrowthGenerator fun _ _ => 0) ∧
      (cGrowthGenerator (Ω := Ω) fun _ _ => 0).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ N : ℕ, 1 ≤ N →
        (0 : Sources Ω 1 1 1 N).Admissible P S.filtration 1 N ∧
        MemL2At P (S.filtration 0) unitInit ∧
        LiteralInSN P S.filtration 1 N (S.signDriver N)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
          (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
          (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M) ∧
        SolvesLambda P 1 N 1 0 (3 / 4) 1 unitInit (cGrowthGenerator fun _ _ => 0) 0
          (gridValues 1 N (S.signDriver N))
          (literalTuple 1 N (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).X)
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).Y)
            (stepExtension 1 N (Fin.snoc (unitTuple N : Tuple Ω 1 1 1 N).Z 0))
            (stepExtension 1 N (unitTuple N : Tuple Ω 1 1 1 N).M)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := cGrowthGenerator_assumptionH1 (c := fun (_ : Ω) (_ : ℝ) => (0 : ℝ))
    (fun _ => measurable_const) (fun _ _ => by simp) P S.filtration 1
  refine ⟨Ω, _, P, inferInstance, S, H.measurable, H.monotone, H.lipschitz, H.integrable.coeff,
    cGrowthGenerator_zero_isAdapted _ 1, fun N hN => S.isContinuousDriver_signDriver hN,
    fun N hN => ?_⟩
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN
    (unitTuple_inSN P S.filtration N (S.signWalk N)) rfl (S.signDriver N)
  refine ⟨Sources.zero_admissible _ _ _ _, memL2At_const _, h1, ?_⟩
  rw [e1]
  exact solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (unitTuple_solvesScheme P _)

end Acceptance

end MVFBSDE
