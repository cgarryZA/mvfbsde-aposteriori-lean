/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.PrintedRefutations
import MVFBSDEContinuous.Examples.SignDriver

/-!
# The printed statements read literally, refuted on the Wiener space

Proposition 2.1 (both printings), Corollary 2.2, Theorem 3.2, Remark 3.1 and the equivalence of
the estimator and the error, read literally (`PaperSpec.*_literal`): the solution space of
Definition 2.1 consists of step processes on `[0, T]` whose `M` and `M W^*` are martingales for
the whole filtration, and each grid `π_N` has its own driving martingale `W^N` on `[0, T]`, the
family `N ↦ W^N` being given with the space, the filtration and the generator, before the
constants.

Each is refuted on the setting of `PrintedRefutations.lean` (the completed Wiener space with its
augmented filtration, the generators `futureGrowth S` and `futureCoupling S`) with the family
`N ↦ S.signDriver N`: the sign walk of `π_N` as a martingale on `[0, 1]`, measurable jointly in
`(ω, t)` (`isContinuousDriver_signDriver`), defined for every `N` before any threshold, with
grid values the sign walk (`gridValues_signDriver`). The tuples of the counterexamples are
deterministic with `M = 0`; their step extensions are members of the literal solution space for
every filtration and every driver (`Bridges.LiteralInSN.of_inSN_of_M_eq_zero`), with the same grid
tuples, so every quantity of the counterexamples is unchanged.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

open Bridges

/-- Theorem 3.2 as printed, read literally, fails on the completed Wiener space with its
augmented filtration, for `futureGrowth S` and the family of drivers `N ↦ S.signDriver N`: on
every prime grid `π_p`, the zero tuple and the step extension of `shiftTuple p` are members of
the literal `𝒮_p`, the second a solution, and the squared error is at least `p - 2` while the
estimator is `1`. -/
theorem error_reliable_discrete_exp_literal_admissible :
    ¬ PaperSpec.error_reliable_discrete_exp_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S.filtration unitInit
    S.futureGrowth 1 1 0 (3 / 4) 2 S.futureGrowth_assumptionH1 S.signDriver
    fun N hN => S.isContinuousDriver_signDriver hN
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  have key := hall p hp1 hp₀ _ _ _ _ h0 _ _ _ _ h1
    (by rw [e1, S.gridValues_signDriver hp1]; exact (S.shiftTuple_isSolution_futureGrowth hp).2)
  rwa [e0, e1, S.gridValues_signDriver hp1, estimator_zero_cGrowth, mul_one] at key

/-- Remark 3.1 (Remark 3.3 of the journal version) as printed, read literally, fails on the
completed Wiener space: at `T = 1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`, `G = I_1`, whatever
`C`, the generator `futureGrowth S` and the drivers `N ↦ S.signDriver N` break the bound on the
prime grids. -/
theorem constant_dependence_literal_admissible : ¬ PaperSpec.constant_dependence_literal := by
  intro h
  obtain ⟨C, -, hall⟩ := h 1 one_pos 1 0 (3 / 4) 2 1 1 1
  have h1 := specNorm_one_eq (k := 1) one_pos
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, hN₀⟩ := hall 1 1 1 one_pos one_pos one_pos 1 h1 (fun _ => by simpa using h1)
    (fun _ => by simpa using h1) Ω P S.filtration unitInit S.futureGrowth
    S.futureGrowth_assumptionH1 S.signDriver fun N hN => S.isContinuousDriver_signDriver hN
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1', e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  have key := hN₀ p hp1 hp₀ _ _ _ _ h0 _ _ _ _ h1'
    (by rw [e1, S.gridValues_signDriver hp1]; exact (S.shiftTuple_isSolution_futureGrowth hp).2)
  rwa [e0, e1, S.gridValues_signDriver hp1, estimator_zero_cGrowth, mul_one] at key

/-- The equivalence of the estimator and the error, as printed, read literally, fails on the
completed Wiener space: its upper bound fails for `futureGrowth S` and the drivers
`N ↦ S.signDriver N`, as in `error_reliable_discrete_exp_literal_admissible`. -/
theorem estimator_equivalent_to_error_literal_admissible :
    ¬ PaperSpec.estimator_equivalent_to_error_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S.filtration unitInit
    S.futureGrowth 1 1 0 (3 / 4) 2 S.futureGrowth_assumptionH1 S.signDriver
    fun N hN => S.isContinuousDriver_signDriver hN
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  have key := (hall p hp1 hp₀ _ _ _ _ h0 _ _ _ _ h1
    (by rw [e1, S.gridValues_signDriver hp1]; exact (S.shiftTuple_isSolution_futureGrowth hp).2)).2
  rwa [e0, e1, S.gridValues_signDriver hp1, estimator_zero_cGrowth, mul_one] at key

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version), with the drift term of
its proof, as printed, read literally, fails on the completed Wiener space: at `λ₀ = 1`, with
`futureGrowth S` in both systems, zero sources and the drivers `N ↦ S.signDriver N`, the zero
tuple (initial value `0`) and the step extension of `shiftTuple p` (initial value `1`) are
literal solutions with squared error at least `p - 2` on every prime grid, while the right side
is `C`. -/
theorem stab_exp_literal_admissible : ¬ PaperSpec.stab_exp_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureGrowth_assumptionH1
  obtain ⟨N₀, -, C, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.futureGrowth 1 1 0 (3 / 4) 2 H.measurable H.monotone H.lipschitz
    H.integrable.coeff S.signDriver fun N hN => S.isContinuousDriver_signDriver hN
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  have key := hall p hp1 hp₀ 1 ⟨zero_le_one, le_rfl⟩ _ _ _ _ 0 0 h0
    (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (by rw [e0, S.gridValues_signDriver hp1]
        exact solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (zero_solvesScheme_cGrowth P p _))
    _ _ _ _ S.futureGrowth 0 unitInit h1 H.measurable H.integrable.coeff
    (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (by rw [e1, S.gridValues_signDriver hp1]
        exact solvesLambda_one_of_solvesScheme 1 0 (3 / 4)
          (S.shiftTuple_isSolution_futureGrowth hp).2) 0 (shiftTuple p) e0 e1
  refine key.trans (le_of_eq ?_)
  rw [meanSq_zero_sub_unitInit]
  simp [meanSq]

/-- Proposition 2.4 of the journal version (Proposition 2.1 of arXiv v3), with the journal's
drift term, read literally, fails on the completed Wiener space by the instance of
`stab_exp_literal_admissible`, at which the drift terms of both printings vanish. -/
theorem stab_exp_journal_literal_admissible : ¬ PaperSpec.stab_exp_journal_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureGrowth_assumptionH1
  obtain ⟨N₀, -, C, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.futureGrowth 1 1 0 (3 / 4) 2 H.measurable H.monotone H.lipschitz
    H.integrable.coeff S.signDriver fun N hN => S.isContinuousDriver_signDriver hN
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  have key := hall p hp1 hp₀ 1 ⟨zero_le_one, le_rfl⟩ _ _ _ _ 0 0 h0
    (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (by rw [e0, S.gridValues_signDriver hp1]
        exact solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (zero_solvesScheme_cGrowth P p _))
    _ _ _ _ S.futureGrowth 0 unitInit h1 H.measurable H.integrable.coeff
    (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (by rw [e1, S.gridValues_signDriver hp1]
        exact solvesLambda_one_of_solvesScheme 1 0 (3 / 4)
          (S.shiftTuple_isSolution_futureGrowth hp).2) 0 (shiftTuple p) e0 e1
  refine key.trans (le_of_eq ?_)
  rw [meanSq_zero_sub_unitInit]
  simp [meanSq]

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) as printed, read literally,
fails on the completed Wiener space: for `futureCoupling S` and the drivers
`N ↦ S.signDriver N`, on every prime grid `π_p` with `p ≥ 64`, the scheme (2.1) with the initial
value `0` has the zero solution and the step extension of `designTuple p`, both in the literal
`𝒮_p`, whose grid values at `t_p` differ. -/
theorem uniqueness_bwd_imp_literal_admissible : ¬ PaperSpec.uniqueness_bwd_imp_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureCoupling_assumptionH1
  obtain ⟨N₀, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.futureCoupling 1 1 (1 / 2) (1 / 2) 2 H.measurable H.monotone H.lipschitz
    H.integrable.coeff S.signDriver fun N hN => S.isContinuousDriver_signDriver hN
  obtain ⟨p, hp₀, hp⟩ := Nat.exists_infinite_primes (N₀ + 64)
  have h64 : 64 ≤ p := by omega
  have hp1 := hp.one_lt.le
  obtain ⟨h0, e0⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (designTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  have key := hall p hp1 (by omega) 1 ⟨zero_le_one, le_rfl⟩ 0 (Sources.zero_admissible _ _ _ _)
    0 memL2At_zero _ _ _ _ _ _ _ _ h0
    (by rw [e0, S.gridValues_signDriver hp1]
        exact solvesLambda_one_of_solvesScheme 1 _ _ (zero_solvesScheme_coupling P p _)) h1
    (by rw [e1, S.gridValues_signDriver hp1]
        exact solvesLambda_one_of_solvesScheme 1 _ _ (S.designTuple_solves_futureCoupling hp h64))
  rw [e0, e1] at key
  obtain ⟨ω, hω⟩ := (key.1 (Fin.last p)).exists
  have h0' := congrArg (fun v : Vec 1 => v 0) hω
  simp [designTuple] at h0'
  linarith [designX_last_pos h64]

/-- The hypotheses of Theorem 3.2 read literally, `error_reliable_discrete_exp_literal`, hold
together on the completed Wiener space: `futureGrowth S` satisfies (H.1) with the initial value
`1`; every `S.signDriver N` is a driver on `[0, 1]`; and on every prime grid `π_p`, so beyond
every threshold, the step extensions of the zero tuple and of `shiftTuple p` are members of the
literal `𝒮_p`, the second solving (2.1). The same instance serves Remark 3.1 and the
equivalence of the estimator and the error read literally. -/
theorem error_reliable_discrete_exp_literal_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ p : ℕ, p.Prime →
        LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X) (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (shiftTuple p).X) (stepExtension 1 p (shiftTuple p).Y)
          (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0)) (stepExtension 1 p (shiftTuple p).M) ∧
        SolvesScheme P 1 p unitInit S.futureGrowth (gridValues 1 p (S.signDriver p))
          (literalTuple 1 p (stepExtension 1 p (shiftTuple p).X)
            (stepExtension 1 p (shiftTuple p).Y) (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0))
            (stepExtension 1 p (shiftTuple p).M)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S, S.futureGrowth_assumptionH1,
    fun N hN => S.isContinuousDriver_signDriver hN, fun p hp => ?_⟩
  have hp1 := hp.one_lt.le
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, e1⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  refine ⟨h0, h1, ?_⟩
  rw [e1, S.gridValues_signDriver hp1]
  exact (S.shiftTuple_isSolution_futureGrowth hp).2

/-- The hypotheses of Remark 3.1 read literally, `constant_dependence_literal`, hold together at
the instance of `error_reliable_discrete_exp_literal_hypotheses` with `κ = κ₁ = κ₂ = 1`. -/
theorem constant_dependence_literal_hypotheses :
    specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ p : ℕ, p.Prime →
        LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X) (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (shiftTuple p).X) (stepExtension 1 p (shiftTuple p).Y)
          (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0)) (stepExtension 1 p (shiftTuple p).M) ∧
        SolvesScheme P 1 p unitInit S.futureGrowth (gridValues 1 p (S.signDriver p))
          (literalTuple 1 p (stepExtension 1 p (shiftTuple p).X)
            (stepExtension 1 p (shiftTuple p).Y) (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0))
            (stepExtension 1 p (shiftTuple p).M)) :=
  ⟨specNorm_one_eq (k := 1) one_pos, error_reliable_discrete_exp_literal_hypotheses⟩

/-- The hypotheses of the equivalence of the estimator and the error read literally,
`estimator_equivalent_to_error_literal`, are those of `error_reliable_discrete_exp_literal`. -/
theorem estimator_equivalent_to_error_literal_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ p : ℕ, p.Prime →
        LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X) (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (shiftTuple p).X) (stepExtension 1 p (shiftTuple p).Y)
          (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0)) (stepExtension 1 p (shiftTuple p).M) ∧
        SolvesScheme P 1 p unitInit S.futureGrowth (gridValues 1 p (S.signDriver p))
          (literalTuple 1 p (stepExtension 1 p (shiftTuple p).X)
            (stepExtension 1 p (shiftTuple p).Y) (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0))
            (stepExtension 1 p (shiftTuple p).M)) :=
  error_reliable_discrete_exp_literal_hypotheses

/-- The hypotheses of Proposition 2.1 read literally, `stab_exp_literal`, hold together on the
completed Wiener space: `futureGrowth S` satisfies the parts of (H.1) the proposition asks; every
`S.signDriver N` is a driver on `[0, 1]`; and on every prime grid `π_p`, at `λ₀ = 1` with zero
sources, the step extension of the zero tuple (initial value `0`) and that of `shiftTuple p`
(initial value `1`) are literal solutions of (2.3). The same instance serves the journal's
printing. -/
theorem stab_exp_literal_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      S.futureGrowth.IsMeasurable (m0 := m0) 1 ∧ MonotonicityH1 P 1 S.futureGrowth 1 1 0 (3 / 4) ∧
      LipschitzH1 P 1 S.futureGrowth 2 ∧ CoeffIntegrability P S.filtration 1 S.futureGrowth ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ p : ℕ, p.Prime →
        (LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X) (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 0 (3 / 4) 1 0 S.futureGrowth 0 (gridValues 1 p (S.signDriver p))
          (0 : Tuple Ω 1 1 1 p)) ∧
        (LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (shiftTuple p).X) (stepExtension 1 p (shiftTuple p).Y)
          (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0)) (stepExtension 1 p (shiftTuple p).M) ∧
        SolvesLambda P 1 p 1 0 (3 / 4) 1 unitInit S.futureGrowth 0
          (gridValues 1 p (S.signDriver p)) (shiftTuple p)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureGrowth_assumptionH1
  refine ⟨Ω, _, P, inferInstance, S, H.measurable, H.monotone, H.lipschitz, H.integrable.coeff,
    fun N hN => S.isContinuousDriver_signDriver hN, fun p hp => ?_⟩
  have hp1 := hp.one_lt.le
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (shiftTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  rw [S.gridValues_signDriver hp1]
  exact ⟨⟨h0, solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (zero_solvesScheme_cGrowth P p _)⟩,
    ⟨h1, solvesLambda_one_of_solvesScheme 1 0 (3 / 4)
      (S.shiftTuple_isSolution_futureGrowth hp).2⟩⟩

/-- The hypotheses of the journal's printing of Proposition 2.1 read literally,
`stab_exp_journal_literal`, are those of `stab_exp_literal`. -/
theorem stab_exp_journal_literal_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      S.futureGrowth.IsMeasurable (m0 := m0) 1 ∧ MonotonicityH1 P 1 S.futureGrowth 1 1 0 (3 / 4) ∧
      LipschitzH1 P 1 S.futureGrowth 2 ∧ CoeffIntegrability P S.filtration 1 S.futureGrowth ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ p : ℕ, p.Prime →
        (LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X) (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 0 (3 / 4) 1 0 S.futureGrowth 0 (gridValues 1 p (S.signDriver p))
          (0 : Tuple Ω 1 1 1 p)) ∧
        (LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (shiftTuple p).X) (stepExtension 1 p (shiftTuple p).Y)
          (stepExtension 1 p (Fin.snoc (shiftTuple p).Z 0)) (stepExtension 1 p (shiftTuple p).M) ∧
        SolvesLambda P 1 p 1 0 (3 / 4) 1 unitInit S.futureGrowth 0
          (gridValues 1 p (S.signDriver p)) (shiftTuple p)) :=
  stab_exp_literal_hypotheses

/-- The hypotheses of Corollary 2.2 read literally, `uniqueness_bwd_imp_literal`, hold together
on the completed Wiener space: `futureCoupling S` satisfies the parts of (H.1) the corollary
asks; every `S.signDriver N` is a driver on `[0, 1]`; and on every prime grid `π_p` with
`p ≥ 64`, at `λ₀ = 1` with zero sources and the initial value `0`, the step extensions of the
zero tuple and of `designTuple p` are literal solutions of (2.3). -/
theorem uniqueness_bwd_imp_literal_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      S.futureCoupling.IsMeasurable (m0 := m0) 1 ∧
      MonotonicityH1 P 1 S.futureCoupling 1 1 (1 / 2) (1 / 2) ∧
      LipschitzH1 P 1 S.futureCoupling 2 ∧ CoeffIntegrability P S.filtration 1 S.futureCoupling ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N (S.signDriver N)) ∧
      ∀ p : ℕ, p.Prime → 64 ≤ p →
        (LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X) (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 (1 / 2) (1 / 2) 1 0 S.futureCoupling 0
          (gridValues 1 p (S.signDriver p)) (0 : Tuple Ω 1 1 1 p)) ∧
        (LiteralInSN P S.filtration 1 p (S.signDriver p)
          (stepExtension 1 p (designTuple p).X) (stepExtension 1 p (designTuple p).Y)
          (stepExtension 1 p (Fin.snoc (designTuple p).Z 0))
          (stepExtension 1 p (designTuple p).M) ∧
        SolvesLambda P 1 p 1 (1 / 2) (1 / 2) 1 0 S.futureCoupling 0
          (gridValues 1 p (S.signDriver p)) (designTuple p)) := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureCoupling_assumptionH1
  refine ⟨Ω, _, P, inferInstance, S, H.measurable, H.monotone, H.lipschitz, H.integrable.coeff,
    fun N hN => S.isContinuousDriver_signDriver hN, fun p hp h64 => ?_⟩
  have hp1 := hp.one_lt.le
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.signWalk p)) rfl (S.signDriver p)
  obtain ⟨h1, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (designTuple_inSN P S.filtration p (S.signWalk p)) rfl (S.signDriver p)
  rw [S.gridValues_signDriver hp1]
  exact ⟨⟨h0, solvesLambda_one_of_solvesScheme 1 _ _ (zero_solvesScheme_coupling P p _)⟩,
    ⟨h1, solvesLambda_one_of_solvesScheme 1 _ _ (S.designTuple_solves_futureCoupling hp h64)⟩⟩

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) as printed, read literally,
fails on the completed Wiener space: for `futureDrift S` and the Brownian driver on `[0, 1]` for
every grid, the scheme (2.1) has no solution in the literal `𝒮_N` for `N ≥ 2`, since the grid
tuple of a literal solution would solve it in the Lean `𝒮_N` (`futureDrift_no_solvesLambda`). -/
theorem wp_bwd_imp_literal_admissible : ¬ PaperSpec.wp_bwd_imp_literal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 S.futureDrift_assumptionH1
    (fun N => S.continuousDriver 1 N (S.gridW 1 N))
    fun N hN =>
      S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)
  set N := max N₀ 2
  have hN : 1 ≤ N := by omega
  obtain ⟨⟨X, Y, Z, M, hlit, hsol⟩, -⟩ := hall N hN (le_max_left _ _)
  have hD :=
    S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N)
  exact S.futureDrift_no_solvesLambda (le_max_right _ _) (hD.isDrivingMartingale zero_le_one hN)
    one_pos _ (hlit.inSN zero_le_one hN) (solvesLambda_one_of_solvesScheme 1 (1 / 2) (1 / 2) hsol)

/-- The hypotheses of Theorem 2.5 read literally, `wp_bwd_imp_literal`, hold together on the
completed Wiener space: `futureDrift S` satisfies (H.1) with the initial value `1`, and for every
`N ≥ 1` the Brownian driver on `[0, 1]` is a driver for `π_N` with the Brownian grid values. -/
theorem wp_bwd_imp_literal_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) ∧
        gridValues 1 N (S.continuousDriver 1 N (S.gridW 1 N)) = S.gridW 1 N := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  exact ⟨Ω, _, P, inferInstance, S, S.futureDrift_assumptionH1, fun N hN =>
    ⟨S.isContinuousDriver_continuousDriver one_pos hN (S.isDrivingMartingale_gridW one_pos N),
      S.gridValues_continuousDriver one_pos hN _⟩⟩

end Acceptance

end MVFBSDE
