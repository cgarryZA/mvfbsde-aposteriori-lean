/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section3
import MVFBSDE.Examples.Solutions
import MVFBSDE.Examples.FutureCoin
import MVFBSDE.Examples.TwoCoin
import MVFBSDE.Examples.GrowthGenerator
import MVFBSDE.Efficiency

/-!
# Proofs of the statements of Section 3

Each theorem has exactly a proposition of `MVFBSDE.PaperSpec` as its type. A theorem named
`<name>_hypotheses` is a witness: it shows that the hypotheses of `PaperSpec.<name>` hold
together at one instance.

The instances are on the coin space (`coinMeasure`, `coinFiltration`) with `T = 1` and
`n = m = d = 1`, with the linear generator (`linearGenerator`, `G = I_1`,
`α = β₁ = β₂ = L = 1`) and the initial value `coinInit` (not almost surely zero:
`not_coinInit_ae_zero`); for every `N ≥ 1` the driver is the coin walk `W = coinWalk 1 N`, the
approximation is `û = walkTuple 1 N = (W, W, I_1, 0)` (`W_1` is not almost surely constant:
`not_ae_const_coinWalk_one`) and the solution of (2.1) is `u = linSol 1 1 N coinInit`
(`X_i = Y_i = (1 - τ_N)^i ξ₀`, `Z = 0`, `M = 0`). Where a statement asks "for all `N ≥ N₀`",
the witness holds for every `N ≥ 1`, so for every threshold `N₀` the statement may choose.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

theorem error_law_Theta_bar_bwd_imp : PaperSpec.error_law_Theta_bar_bwd_imp := by
  intro n m d _ _ _ T _ Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L _ N _ W _ û hû
  set v := û.auxiliary P T N gen W with hv
  -- the auxiliary processes as sums of their increments
  have hX : ∀ i : Fin N, ∀ ω, v.X i.succ ω = û.X 0 ω + ∑ j ∈ Finset.Iic i,
      (stepSize T N • gen.b ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
        + Mat.mulVec (gen.σ ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))) (increment W j ω)) := by
    intro i ω
    have h := Fin.sum_Iic_sub i (fun k => v.X k ω)
    have h0 : v.X 0 ω = û.X 0 ω := by simp [hv, Tuple.auxiliary]
    rw [h0] at h
    rw [eq_add_of_sub_eq' h.symm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp [hv, Tuple.auxiliary]
  have hY : ∀ i : Fin N, ∀ ω, v.Y i.succ ω = û.Y 0 ω + ∑ j ∈ Finset.Iic i,
      (-(stepSize T N • gen.f ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j)))
        + Mat.mulVec (û.Z j ω) (increment W j ω) + increment û.M j ω) := by
    intro i ω
    have h := Fin.sum_Iic_sub i (fun k => v.Y k ω)
    have h0 : v.Y 0 ω = û.Y 0 ω := by simp [hv, Tuple.auxiliary]
    rw [h0] at h
    rw [eq_add_of_sub_eq' h.symm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp [hv, Tuple.auxiliary]
  have hXterm : ∀ i : Fin N, (meanSq P fun ω => û.X i.succ ω - û.X 0 ω
      - ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
            + Mat.mulVec (gen.σ ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j)))
              (increment W j ω)))
      = meanSq P fun ω => û.X i.succ ω - v.X i.succ ω := by
    intro i
    congr 1
    funext ω
    rw [hX i ω]
    abel
  have hYterm : ∀ i : Fin N, (meanSq P fun ω => û.Y i.succ ω - û.Y 0 ω
      + ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.f ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
            - Mat.mulVec (û.Z j ω) (increment W j ω))
      - û.M i.succ ω)
      = meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω := by
    intro i
    unfold meanSq
    refine lintegral_congr_ae ?_
    filter_upwards [hû.M_zero] with ω hω
    have hM : ∑ j ∈ Finset.Iic i, increment û.M j ω = û.M i.succ ω - û.M 0 ω :=
      Fin.sum_Iic_sub i (fun k => û.M k ω)
    rw [hY i ω]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hM, hω, Pi.zero_apply]
    abel_nf
  simp only [estimator, hXterm, hYterm]

theorem estimator_reduces_to_intro : PaperSpec.estimator_reduces_to_intro := by
  intro n m d _ _ _ T _ Ω m0 P _ 𝓕 ξ₀ gen N _ W _ X Y Z _
  have hΔ : ∀ j : Fin N, gridTime T N (j.succ : ℕ) - gridTime T N (j : ℕ) = stepSize T N := by
    intro j
    simp only [gridTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  simp only [introEstimator, Fin.val_castSucc, hΔ]
  simp only [estimator, Tuple.ofTriple, sub_zero]

theorem error_efficient_discrete_exp_adapted : PaperSpec.error_efficient_discrete_exp_adapted := by
  intro T hT L
  refine ⟨efficiencyConstant T L, efficiencyConstant_pos T L, ?_⟩
  intro n m d _ _ _ Ω m0 P _ 𝓕 ξ₀ gen _ hadapt hlip N hN W hW û hû u hu
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact estimator_le_errorSq hT hadapt hlip hN hW hû hu

theorem error_efficient_discrete_exp : ¬ PaperSpec.error_efficient_discrete_exp := by
  intro h
  obtain ⟨C, hC, hall⟩ := h 1 one_pos 1
  set N := ⌈C⌉₊ + 1 with hNdef
  have hN : 1 ≤ N := by omega
  have key := hall 1 1 1 one_pos one_pos one_pos CoinSpace coinMeasure coinFiltration 0
    peekGenerator (peekGenerator_isMeasurable 1) (peekGenerator_lipschitz _ 1) N hN
    (coinWalk 1 N) (isDrivingMartingale_coinWalk one_pos hN) (peekTuple N)
    (peekTuple_inSN 1 N _) 0 (zero_isSolution_peekGenerator N _)
  have h1 := key.trans (errorSq_peekTuple_zero_le 1 N)
  rw [ENNReal.div_le_iff (by simp [hC]) ENNReal.ofReal_ne_top, one_mul] at h1
  have h2 := (estimator_peekTuple_ge hN).trans h1
  rw [ENNReal.ofReal_le_ofReal_iff hC.le] at h2
  have h3 : C < N := by
    have := Nat.le_ceil C
    rw [hNdef]
    push_cast
    linarith
  linarith

/-- Theorem 3.2 as stated in Lean, `PaperSpec.error_reliable_discrete_exp`, is false in the
class of the Lean definitions. The generator `growthGenerator` satisfies `AssumptionH1` with
`G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`, but its diffusion coefficient
`-z + coinSign t · x` reads the coin of the current step, so it is not adapted, which (H.1)
omits and the paper's proof uses. With `T = 1` and initial value `1`, the zero tuple has
estimator `1` and squared error at least `N` against the solution `growTuple N`.
The space is the coin space, whose filtration is neither right-continuous nor complete and on
which `σ` is not shown jointly measurable in `(ω, t)`: the counterexample lies in the class of
the Lean definitions only, not in the paper's, so it is not recorded as a refutation of the
printed claim. -/
theorem error_reliable_discrete_exp : ¬ PaperSpec.error_reliable_discrete_exp := by
  intro h
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos CoinSpace coinMeasure
    coinFiltration oneInit growthGenerator 1 1 0 (3 / 4) 2 (growthGenerator_assumptionH1 1)
  refine not_errorSq_zero_growTuple_le C N₀ fun N hN hN₀ => ?_
  have key := hall N hN hN₀ (coinWalk 1 N) (isDrivingMartingale_coinWalk one_pos hN) 0
    (zero_inSN _ _ _ _ _) (growTuple N) (growTuple_isSolution N)
  rwa [estimator_zero_growthGenerator, mul_one] at key

/-- Remark 3.1 (Remark 3.3 of the journal version) as stated in Lean,
`PaperSpec.constant_dependence`, is false in the class of the Lean definitions: at `T = 1`,
`α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`, `G = I_1`, whatever `C`, the non-adapted
`growthGenerator` of `error_reliable_discrete_exp` breaks the bound for large `N`.
The space is the coin space, whose filtration is neither right-continuous nor complete and on
which `σ` is not shown jointly measurable in `(ω, t)`: the counterexample lies in the class of
the Lean definitions only, not in the paper's, so it is not recorded as a refutation of the
printed claim. -/
theorem constant_dependence : ¬ PaperSpec.constant_dependence := by
  intro h
  obtain ⟨C, -, hall⟩ := h 1 one_pos 1 0 (3 / 4) 2 1 1 1
  have h1 := specNorm_one_eq (k := 1) one_pos
  obtain ⟨N₀, hN₀⟩ := hall 1 1 1 one_pos one_pos one_pos 1 h1 (fun _ => by simpa using h1)
    (fun _ => by simpa using h1) CoinSpace coinMeasure coinFiltration oneInit growthGenerator
    (growthGenerator_assumptionH1 1)
  refine not_errorSq_zero_growTuple_le C N₀ fun N hN hN' => ?_
  have key := hN₀ N hN hN' (coinWalk 1 N) (isDrivingMartingale_coinWalk one_pos hN) 0
    (zero_inSN _ _ _ _ _) (growTuple N) (growTuple_isSolution N)
  rwa [estimator_zero_growthGenerator, mul_one] at key

/-- The sentence that the estimator is equivalent to the squared error, as stated in Lean,
`PaperSpec.estimator_equivalent_to_error`, is false in the class of the Lean definitions: its
upper bound fails for the non-adapted `growthGenerator`, as in `error_reliable_discrete_exp`.
The space is the coin space, whose filtration is neither right-continuous nor complete and on
which `σ` is not shown jointly measurable in `(ω, t)`: the counterexample lies in the class of
the Lean definitions only, not in the paper's, so it is not recorded as a refutation of the
printed claim. -/
theorem estimator_equivalent_to_error : ¬ PaperSpec.estimator_equivalent_to_error := by
  intro h
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos CoinSpace coinMeasure
    coinFiltration oneInit growthGenerator 1 1 0 (3 / 4) 2 (growthGenerator_assumptionH1 1)
  refine not_errorSq_zero_growTuple_le C N₀ fun N hN hN₀ => ?_
  have key := (hall N hN hN₀ (coinWalk 1 N) (isDrivingMartingale_coinWalk one_pos hN) 0
    (zero_inSN _ _ _ _ _) (growTuple N) (growTuple_isSolution N)).2
  rwa [estimator_zero_growthGenerator, mul_one] at key

/-- The claim that the auxiliary processes lie in `𝒮_N` (Section 3), as printed, is false.
On two fair coins with the filtration revealing the first at time `1` (a complete space, a
complete right-continuous filtration), take `T = N = 1` and the drift `b = -y + c · x`, where
`c` is the sign of the second coin, which the filtration never reveals: the generator satisfies
`AssumptionH1`, its coefficients do not depend on the law and are measurable jointly in
`(ω, t, x, y, z)` (`signDriftGenerator_jointlyMeasurable`), and it is not adapted, an assumption
that (H.1) omits and that the paper uses. From the constant tuple `X̂ = 1`,
`Ŷ = Ẑ = M̂ = 0` in `𝒮_1` it gives `X̄_1 = (1 + c) e`, which is not `𝓕_{t_1}`-measurable. -/
theorem auxiliary_inSN : ¬ PaperSpec.auxiliary_inSN := fun h =>
  not_inSN_auxiliary_pair
    (h 1 1 1 one_pos one_pos one_pos 1 one_pos (Bool × Bool) pairMeasure pairFiltration pairInit
      (signDriftGenerator secondSign) 1 1 (1 / 2) (1 / 2) 2
      (signDriftGenerator_assumptionH1 measurable_secondSign abs_secondSign pairMeasure
        pairFiltration 1 (memL2At_const _))
      1 le_rfl pairWalk isDrivingMartingale_pairWalk pairConstTuple pairConstTuple_inSN)

/-- The hypotheses of Theorem 3.1, `error_efficient_discrete_exp`, hold together on the coin
space with `T = 1` and `L = 1`: the linear generator is measurable and satisfies (H.1)(2) with
`L = 1`, and for every `N ≥ 1` the coin walk is a driving martingale, `walkTuple ∈ 𝒮_N`, and
`linSol` with initial value `coinInit` solves (2.1). -/
theorem error_efficient_discrete_exp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  ⟨inferInstance, coin_assumptionH1.measurable, coin_assumptionH1.lipschitz, fun N hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN one_pos hN,
      coin_linSol_isSolution N⟩⟩

/-- The hypotheses of Theorem 3.1 with adapted coefficients,
`error_efficient_discrete_exp_adapted`, hold together at the instance of
`error_efficient_discrete_exp_hypotheses`, the linear generator being adapted. -/
theorem error_efficient_discrete_exp_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  ⟨inferInstance, coin_assumptionH1.measurable, linearGenerator_isAdapted coinFiltration 1,
    coin_assumptionH1.lipschitz, fun N hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN one_pos hN,
      coin_linSol_isSolution N⟩⟩

/-- The hypotheses of Theorem 3.2, `error_reliable_discrete_exp`, hold together on the coin
space with `T = 1`: the linear generator satisfies (H.1) with `coinInit`, `G = I_1`,
`α = β₁ = β₂ = L = 1`, and for every `N ≥ 1` the coin walk is a driving martingale,
`walkTuple ∈ 𝒮_N`, and `linSol` solves (2.1). -/
theorem error_reliable_discrete_exp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  ⟨inferInstance, coin_assumptionH1, fun N hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN one_pos hN,
      coin_linSol_isSolution N⟩⟩

/-- The hypotheses of Theorem 3.2 with adapted coefficients,
`error_reliable_discrete_exp_adapted`, hold together at the instance of
`error_reliable_discrete_exp_hypotheses`, the linear generator being adapted. -/
theorem error_reliable_discrete_exp_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  ⟨inferInstance, coin_assumptionH1, linearGenerator_isAdapted coinFiltration 1, fun N hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN one_pos hN,
      coin_linSol_isSolution N⟩⟩

/-- The hypotheses of Remark 3.1 (Remark 3.3 of the journal version), `constant_dependence`,
hold together at the instance of `error_reliable_discrete_exp_hypotheses` with
`κ = κ₁ = κ₂ = 1`: the spectral norms of `G = I_1`, of `(G^*G)^{-1}G^*` and of `(GG^*)^{-1}G`
are `1`. -/
theorem constant_dependence_hypotheses :
    specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1) ∧
      IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) := by
  have h1 := specNorm_one_eq (k := 1) one_pos
  refine ⟨h1, fun _ => ?_, fun _ => ?_, error_reliable_discrete_exp_hypotheses⟩ <;>
    simpa using h1

/-- The hypotheses of Remark 3.1 with adapted coefficients, `constant_dependence_adapted`, hold
together at the instance of `constant_dependence_hypotheses`, the linear generator being
adapted. -/
theorem constant_dependence_adapted_hypotheses :
    specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1) ∧
      IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) := by
  obtain ⟨h1, h2, h3, h⟩ := constant_dependence_hypotheses
  exact ⟨h1, h2, h3, error_reliable_discrete_exp_adapted_hypotheses⟩

/-- The hypotheses of the equivalence of the estimator and the error,
`estimator_equivalent_to_error`, hold together at the instance of
`error_reliable_discrete_exp_hypotheses`. -/
theorem estimator_equivalent_to_error_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  error_reliable_discrete_exp_hypotheses

/-- The hypotheses of the equivalence of the estimator and the error with adapted coefficients,
`estimator_equivalent_to_error_adapted`, hold together at the instance of
`error_reliable_discrete_exp_adapted_hypotheses`. -/
theorem estimator_equivalent_to_error_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) ∧
        IsSolution coinMeasure coinFiltration 1 N coinInit (linearGenerator CoinSpace 1)
          (coinWalk 1 N) (linSol 1 1 N coinInit) :=
  error_reliable_discrete_exp_adapted_hypotheses

/-- The hypotheses of `auxiliary_inSN` hold together on the coin space with `T = 1`: the linear
generator satisfies (H.1) with `coinInit`, and for every `N ≥ 1` the coin walk is a driving
martingale and `walkTuple ∈ 𝒮_N`. -/
theorem auxiliary_inSN_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) :=
  ⟨inferInstance, coin_assumptionH1, fun _ hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN one_pos hN⟩⟩

/-- The hypotheses of `auxiliary_inSN_adapted` hold together at the instance of
`auxiliary_inSN_hypotheses`, the linear generator being adapted. -/
theorem auxiliary_inSN_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) :=
  ⟨inferInstance, coin_assumptionH1, linearGenerator_isAdapted coinFiltration 1, fun _ hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN one_pos hN⟩⟩

/-- The hypotheses of `error_law_Theta_bar_bwd_imp` (the estimator written with the auxiliary
processes) hold together at the instance of `auxiliary_inSN_hypotheses`. -/
theorem error_law_Theta_bar_bwd_imp_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN coinMeasure coinFiltration 1 N (coinWalk 1 N) (walkTuple 1 N) :=
  auxiliary_inSN_hypotheses

/-- The hypotheses of `estimator_reduces_to_intro` hold together on the coin space with
`T = 1`: for every `N ≥ 1` the coin walk `W` is a driving martingale and `(W, W, I_1, 0)` lies
in `𝒮_N^0`. The statement asks nothing of the initial value or the generator. -/
theorem estimator_reduces_to_intro_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      ∀ N : ℕ, 1 ≤ N →
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        InSN0 coinMeasure coinFiltration 1 N (coinWalk 1 N)
          (Tuple.ofTriple (coinWalk 1 N) (coinWalk 1 N) fun _ _ => Mat.identity 1) :=
  ⟨inferInstance, fun _ hN =>
    ⟨isDrivingMartingale_coinWalk one_pos hN, walkTuple_inSN0 one_pos hN⟩⟩

end MVFBSDE.Acceptance
