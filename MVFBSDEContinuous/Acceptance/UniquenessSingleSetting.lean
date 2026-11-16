/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.UniquenessSingle

/-!
# The counterexample to Corollary 2.2 with one driver lies in the paper's class

The generator `meanGateGen S` of `UniquenessSingle`, which refutes Corollary 2.2 of arXiv v3
(Corollary 2.5 of the journal version) read literally with one driving martingale, has
coefficients measurable jointly in `(ω, t, θ, μ)`: the fields `gateMass` and `gateSlope`, read
on the prime cell of `t`, are measurable jointly in `(ω, t)`, and the mean `𝔼_μ[y]` is a
measurable function of the law `μ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace MVFBSDE

/-- The mean `μ ↦ ∫ θ.y ∂μ` of the second component is measurable on the measures. -/
lemma measurable_integral_y :
    Measurable fun μ : Measure (Triple 1 1 1) => ∫ θ, θ.y ∂μ := by
  let κ : Kernel (Measure (Triple 1 1 1)) (Triple 1 1 1) := ⟨fun μ => μ, measurable_id⟩
  exact (Triple.continuous_y.stronglyMeasurable.integral_kernel (κ := κ)).measurable

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The field `(ω, t) ↦ gateMass (primeCell t) ω` is measurable jointly in `(ω, t)`. -/
theorem measurable_gateMass_uncurry :
    Measurable fun x : Ω × ℝ => S.gateMass (primeCell x.2) x.1 := by
  have h : Measurable fun x : Ω × (ℕ × ℕ) => S.gateMass x.2 x.1 :=
    measurable_from_prod_countable_left fun q => S.measurable_gateMass q
  exact h.comp (measurable_fst.prodMk (measurable_primeCell.comp measurable_snd))

/-- The field `(ω, t) ↦ gateSlope (primeCell t) ω` is measurable jointly in `(ω, t)`. -/
theorem measurable_gateSlope_uncurry :
    Measurable fun x : Ω × ℝ => S.gateSlope (primeCell x.2) x.1 := by
  have h : Measurable fun x : Ω × (ℕ × ℕ) => S.gateSlope x.2 x.1 :=
    measurable_from_prod_countable_left fun q => S.measurable_gateSlope q
  exact h.comp (measurable_fst.prodMk (measurable_primeCell.comp measurable_snd))

/-- The coefficients of `meanGateGen S` are measurable jointly in `(ω, t, θ, μ)`. -/
theorem meanGateGen_jointlyMeasurable :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        S.meanGateGen.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        S.meanGateGen.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        S.meanGateGen.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => S.meanGateGen.g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hωt : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hμ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      ∫ θ', θ'.y ∂p.2.2.2 :=
    measurable_integral_y.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hμ0 : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      (∫ θ', θ'.y ∂p.2.2.2) 0 :=
    ((EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous.measurable).comp hμ
  refine ⟨?_, ?_, measurable_const, measurable_fst.comp measurable_snd⟩
  · change Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      -p.2.2.1.y + S.gateMass (primeCell p.2.1) p.1 • ∫ θ', θ'.y ∂p.2.2.2
    exact (Triple.continuous_y.measurable.comp hθ).neg.add
      ((S.measurable_gateMass_uncurry.comp hωt).smul hμ)
  · change Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
      -p.2.2.1.z + (S.gateSlope (primeCell p.2.1) p.1 * (∫ θ', θ'.y ∂p.2.2.2) 0) •
        Mat.identity 1
    exact (Triple.continuous_z.measurable.comp hθ).neg.add
      (((S.measurable_gateSlope_uncurry.comp hωt).mul hμ0).smul_const _)

end BrownianSetting

namespace Acceptance

open Bridges

/-- The counterexample to Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) read
literally with one driver, `uniqueness_bwd_imp_single_admissible`, lies in the paper's class.
The space is complete, every `𝔽_t` contains the null sets and `𝔽` is right-continuous; the
fields `gateMass` and `gateSlope` are measurable jointly in `(ω, t)` and the coefficients of
`meanGateGen S` jointly in `(ω, t, θ, μ)`; they satisfy the parts of (H.1) the corollary asks,
with `G = 1`, `α = 1`, `β₁ = 1/4`, `β₂ = 0`, `L = 4`, and are not adapted; the Brownian motion
is a driver on `[0, 1]` for every grid; and on every prime grid `π_p` with `p ≥ 2^22`, at
`λ = 1` with zero sources, the step extensions of the zero tuple and of `gateTuple p` are
literal solutions of (2.3) from `ξ₀ = 0`, and the two tuples differ. -/
theorem uniqueness_bwd_imp_single_setting :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      (Measurable fun x : Ω × ℝ => S.gateMass (primeCell x.2) x.1) ∧
      (Measurable fun x : Ω × ℝ => S.gateSlope (primeCell x.2) x.1) ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.meanGateGen.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.meanGateGen.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.meanGateGen.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          S.meanGateGen.g p.1 p.2.1 p.2.2)) ∧
      S.meanGateGen.IsMeasurable (m0 := m0) 1 ∧
      MonotonicityH1 P 1 S.meanGateGen 1 1 (1 / 4) 0 ∧
      LipschitzH1 P 1 S.meanGateGen 4 ∧
      CoeffIntegrability P S.filtration 1 S.meanGateGen ∧
      ¬ S.meanGateGen.IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsContinuousDriver P S.filtration 1 N S.W) ∧
      ∀ p : ℕ, p.Prime → 4194304 ≤ p →
        (LiteralInSN P S.filtration 1 p S.W
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).X)
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (0 : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (0 : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 (1 / 4) 0 1 0 S.meanGateGen 0 (gridValues 1 p S.W)
          (0 : Tuple Ω 1 1 1 p)) ∧
        (LiteralInSN P S.filtration 1 p S.W
          (stepExtension 1 p (gateTuple p : Tuple Ω 1 1 1 p).X)
          (stepExtension 1 p (gateTuple p : Tuple Ω 1 1 1 p).Y)
          (stepExtension 1 p (Fin.snoc (gateTuple p : Tuple Ω 1 1 1 p).Z 0))
          (stepExtension 1 p (gateTuple p : Tuple Ω 1 1 1 p).M) ∧
        SolvesLambda P 1 p 1 (1 / 4) 0 1 0 S.meanGateGen 0 (gridValues 1 p S.W)
          (gateTuple p)) ∧
        ¬ (0 : Tuple Ω 1 1 1 p).AEEq P (gateTuple p) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨Ω, _, P, inferInstance, S, hc,
    fun t _ hA h0 => LevyStochCalc.Probability.measurableSet_aug_of_null hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    S.measurable_gateMass_uncurry, S.measurable_gateSlope_uncurry,
    S.meanGateGen_jointlyMeasurable, S.meanGateGen_isMeasurable 1, S.meanGateGen_monotone 1,
    S.meanGateGen_lipschitz 1, S.meanGateGen_coeffIntegrability _ 1,
    not_meanGateGen_isAdapted S, fun N _ => S.isContinuousDriver_W one_pos N,
    fun p hp hbig => ?_⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨h0, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (zero_inSN P S.filtration 1 p (S.gridW 1 p)) rfl S.W
  obtain ⟨h1, -⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hp1
    (gateTuple_inSN P S.filtration p (S.gridW 1 p)) rfl S.W
  refine ⟨⟨h0, solvesLambda_one_of_solvesScheme 1 _ _ (S.zero_solvesScheme_meanGate p _)⟩,
    ⟨h1, solvesLambda_one_of_solvesScheme 1 _ _ (S.gateTuple_solvesScheme hp hbig)⟩, ?_⟩
  intro hae
  obtain ⟨ω, hω⟩ := (hae.2.1 0).exists
  have h := congrArg (fun v : Vec 1 => v 0) hω
  simp [gateTuple] at h

end Acceptance

end MVFBSDE
