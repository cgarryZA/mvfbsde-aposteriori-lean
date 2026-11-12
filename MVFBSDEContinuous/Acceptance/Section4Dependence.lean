/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4DeepBSDE
import MVFBSDEContinuous.TimeError.ItoIso
import MVFBSDEContinuous.Acceptance.Section4Witnesses
import MVFBSDEContinuous.Acceptance.Section4Refutations

/-!
# The dependence of the Section 4 constants, with adapted coefficients

Remark 3.1 (Remark 3.3 of the journal version) for the constants of Proposition 4.1, Theorem 4.2
and Corollary 4.3: with adapted coefficients, each constant is a function of
`T, α, β₁, β₂, L` and the three spectral norms of Remark 3.1 only.

The estimator of the grid values of the solution of (1.1) is at most
`timeErrorConst T L 1 · (ω̄(τ_N)² + R_π)` (`ItoStep.estimator_gridTuple_le_one`, by the matrix
Itô isometry, which has no dimension factor). The constant of Theorem 3.2 is uniform
(`constant_dependence_adapted`) and that of Theorem 3.1 depends on `T, L` only, so the
constants `C₂ · timeErrorConst T L 1` of Proposition 4.1 and `thm42Const` of Theorem 4.2 are
uniform. Corollary 4.3 inherits that of Theorem 4.2.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

namespace ItoStep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}

/-- **The estimator of the grid values, without dimension factor.** Under (H.1) with constant
`L`, adapted coefficients and (H.2) with modulus `ρ`, for a solution `(X, Y, Z)` of (1.1) with
`R_π < ∞` and `N ≥ 1`, the estimator of `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` driven by the Brownian grid
values is at most `timeErrorConst T L 1 · (ρ(τ_N)² + R_π)`. -/
theorem estimator_gridTuple_le_one (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted S.filtration T) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z)
    (hR : pathRegularity P S.filtration T N X Y Z < ∞) :
    estimator P T N ξ₀ gen (S.gridW T N) (gridTuple P S.filtration T N X Y Z)
      ≤ ENNReal.ofReal (timeErrorConst T L 1)
        * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z) :=
  estimator_gridTuple_le_of S hT hN hH had hρ hsol hR 1 fun hH V hV hV2 i => by
    rw [Nat.cast_one, one_mul]
    exact meanSq_ito_sub_euler_le_iso S hT hN hH V hV hV2 i

end ItoStep

namespace Acceptance

/-- Proposition 4.1 from a bound of Theorem 3.2 on the Brownian grid: if every tuple of `𝒮_N`
has error at most `C₂ ℰ_π` against every solution of (2.1) for `N ≥ N₀`, then the bound of
Proposition 4.1 holds for `N ≥ N₀` with the constant `C₂ · timeErrorConst T L 1`. -/
theorem time_error_of {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : BrownianSetting P d} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted S.filtration T)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) {C₂ : ℝ} (hC₂ : 0 < C₂) {N₀ : ℕ}
    (h32 : ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P S.filtration T N W →
      ∀ û : Tuple Ω n m d N, InSN P S.filtration T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C₂ * estimator P T N ξ₀ gen W û) :
    ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal (C₂ * ItoStep.timeErrorConst T L 1)
            * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
              + pathRegularity P S.filtration T N X Y Z) := by
  intro N hN hNN u hu
  have hK := ItoStep.timeErrorConst_pos hT L 1
  by_cases hR : pathRegularity P S.filtration T N X Y Z = ⊤
  · rw [hR, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hC₂ hK)).ne']
    exact le_top
  have hR' : pathRegularity P S.filtration T N X Y Z < ⊤ := lt_top_iff_ne_top.2 hR
  obtain ⟨-, -, hû⟩ := ItoStep.inSN_gridTuple hT hN hsol.X_mem hsol.Y_mem hsol.Z_mem hR'
    (S.gridW T N)
  have h := h32 N hN hNN (S.gridW T N) (S.isDrivingMartingale_gridW hT N) _ hû u hu
  have hest := ItoStep.estimator_gridTuple_le_one S hT hN hH had hρ hsol hR'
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
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (ItoStep.timeErrorConst T L 1)
          * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z)) :=
        mul_le_mul_right hest _
    _ = _ := by rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 (Proposition 4.2 of the
journal version) with adapted coefficients. -/
theorem time_error_constant_dependence_adapted :
    PaperSpec.time_error_constant_dependence_adapted := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C₂, hC₂, h⟩ := constant_dependence_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C₂ * ItoStep.timeErrorConst T L 1, mul_pos hC₂ (ItoStep.timeErrorConst_pos hT L 1), ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ X Y Z hsol
  obtain ⟨N₀, h32⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S.filtration ξ₀ gen hH had
  exact ⟨N₀, time_error_of hT hH had hρ hsol hC₂ h32⟩

/-- The three true bounds of Theorem 4.2 with adapted coefficients, with the constant
`thm42Const` of the uniform constants of Proposition 4.1, Theorem 3.2 and Theorem 3.1. -/
theorem thm42_constant_dependence_adapted (T : ℝ) (hT : 0 < T) (α β₁ β₂ L κ κ₁ κ₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDE S T ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) := by
  obtain ⟨C₂, hC₂, h⟩ := constant_dependence_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C₃, hC₃, h31⟩ := error_efficient_discrete_exp_adapted T hT L
  have hC₁ : 0 < C₂ * ItoStep.timeErrorConst T L 1 :=
    mul_pos hC₂ (ItoStep.timeErrorConst_pos hT L 1)
  refine ⟨thm42Const (C₂ * ItoStep.timeErrorConst T L 1) C₂ C₃, by rw [thm42Const]; positivity,
    ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ X Y Z hsol
  obtain ⟨N₂, h32⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S.filtration ξ₀ gen hH had
  obtain ⟨N₃, -, hwp⟩ := wp_bwd_imp_adapted n m d hn hm hd T hT Ω mΩ P hP S.filtration ξ₀ gen
    G α β₁ β₂ L hH had
  exact ⟨max N₂ (max N₂ N₃), thm42_bounds_of hT hsol ρ hC₁ hC₂ hC₃
    (time_error_of hT hH had hρ hsol hC₂ h32) h32
    (fun N hN W hW û hû u hu => h31 n m d hn hm hd Ω P S.filtration ξ₀ gen hH.measurable had
      hH.lipschitz N hN W hW û hû u hu) fun N hN hN3 W hW => (hwp N hN hN3 W hW).1⟩

/-- Remark 3.1 (Remark 3.3 of the journal version) for Theorem 4.2 (Theorem 4.3 of the journal
version) with adapted coefficients, in its three true forms. -/
theorem a_posterior_conts_constant_dependence_adapted :
    PaperSpec.a_posterior_conts_constant_dependence_adapted := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := thm42_constant_dependence_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ X Y Z hsol => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH had ρ hρ X Y Z hsol
  exact ⟨N₀, fun N hN hNN Xh Yh Zh hin =>
    ⟨(hN₀ N hN hNN Xh Yh Zh hin).2.2, (hN₀ N hN hNN Xh Yh Zh hin).1,
      (hN₀ N hN hNN Xh Yh Zh hin).2.1⟩⟩

/-- Remark 3.1 (Remark 3.3 of the journal version) for Corollary 4.3 (Corollary 4.5 of the
journal version) with adapted coefficients. -/
theorem deep_bsde_constant_dependence_adapted :
    PaperSpec.deep_bsde_constant_dependence_adapted := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := thm42_constant_dependence_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH had ρ hρ X Y Z hsol
  refine ⟨N₀, fun N hN hNN c hc => ?_⟩
  have hin := deepTuple_inSN0 hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init
    (S.isDrivingMartingale_gridW hT N) (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2
  have key := (hN₀ N hN hNN _ _ _ hin).2.2
  rwa [show Tuple.ofTriple (deepX P T N ξ₀ gen (S.gridW T N) c)
      (deepY P T N ξ₀ gen (S.gridW T N) c) (deepZ P T N ξ₀ gen (S.gridW T N) c)
      = deepTuple P T N ξ₀ gen (S.gridW T N) c from rfl, estimator_deepTuple] at key

/-- Remark 3.1 for Theorem 4.2 as printed fails in the formal class: a constant chosen before the
dimensions gives the constant of `PaperSpec.a_posterior_conts`, whose bound of `ℰ_π` by `ERR`
fails (`a_posterior_conts`). -/
theorem a_posterior_conts_constant_dependence :
    ¬ PaperSpec.a_posterior_conts_constant_dependence := by
  intro h
  refine a_posterior_conts fun n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z
    hsol => ?_
  obtain ⟨C, hC, h'⟩ := h T hT α β₁ β₂ L (specNorm G)
    (specNorm ((G.transpose * G)⁻¹ * G.transpose)) (specNorm ((G * G.transpose)⁻¹ * G))
  obtain ⟨N₀, hN₀⟩ := h' n m d hn hm hd G rfl (fun _ => rfl) (fun _ => rfl) Ω P S ξ₀ gen hH ρ hρ
    X Y Z hsol
  exact ⟨C, hC, N₀, hN₀⟩

/-! ### Witnesses -/

/-- The hypotheses of Remark 3.1 for Proposition 4.1 (Proposition 4.2 of the journal version),
`time_error_constant_dependence`, hold together with `κ = κ₁ = κ₂ = 1` (the spectral norms for `G =
I_1`) at the instance of `time_error_hypotheses`. -/
theorem time_error_constant_dependence_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
            (termTuple S 1 N)) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, time_error_hypotheses⟩

/-- The hypotheses of Remark 3.1 for Proposition 4.1 (Proposition 4.2 of the journal version) with
adapted coefficients, `time_error_constant_dependence_adapted`, hold together with `κ = κ₁ = κ₂ = 1`
(the spectral norms for `G = I_1`) at the instance of `time_error_adapted_hypotheses`. -/
theorem time_error_constant_dependence_adapted_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          IsSolution P S.filtration 1 N 0 (terminalGenerator S 1) (S.gridW 1 N)
            (termTuple S 1 N)) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, time_error_adapted_hypotheses⟩

/-- The hypotheses of Remark 3.1 for Theorem 4.2 (Theorem 4.3 of the journal version),
`a_posterior_conts_constant_dependence`, hold together with `κ = κ₁ = κ₂ = 1` (the spectral norms
for `G = I_1`) at the instance of `efficient_T_hypotheses`. -/
theorem a_posterior_conts_constant_dependence_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          InSN0 P S.filtration 1 N (S.gridW 1 N)
            (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z)) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, efficient_T_hypotheses⟩

/-- The hypotheses of Remark 3.1 for Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients, `a_posterior_conts_constant_dependence_adapted`, hold together with `κ = κ₁ = κ₂ = 1`
(the spectral norms for `G = I_1`) at the instance of `efficient_T_adapted_hypotheses`. -/
theorem a_posterior_conts_constant_dependence_adapted_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) ∧
        ∀ N : ℕ, 1 ≤ N →
          InSN0 P S.filtration 1 N (S.gridW 1 N)
            (Tuple.ofTriple (termTuple S 1 N).X (termTuple S 1 N).Y (termTuple S 1 N).Z)) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, efficient_T_adapted_hypotheses⟩

/-- The hypotheses of Remark 3.1 for Corollary 4.3 (Corollary 4.5 of the journal version),
`deep_bsde_constant_dependence`, hold together with `κ = κ₁ = κ₂ = 1` (the spectral norms for `G =
I_1`) at the instance of `deep_bsde_hypotheses`. -/
theorem deep_bsde_constant_dependence_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
          LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
        (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
        SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, deep_bsde_hypotheses⟩

/-- The hypotheses of Remark 3.1 for Corollary 4.3 (Corollary 4.5 of the journal version) with
adapted coefficients, `deep_bsde_constant_dependence_adapted`, hold together with `κ = κ₁ = κ₂ = 1`
(the spectral norms for `G = I_1`) at the instance of `deep_bsde_adapted_hypotheses`. -/
theorem deep_bsde_constant_dependence_adapted_hypotheses :
    (specNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 ≤ 1 → specNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * 1)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) = 1) ∧
      (1 ≤ 1 → specNorm ((1 * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose)⁻¹ *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : BrownianSetting P 1), P.IsComplete ∧
        AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
        (terminalGenerator S 1).IsAdapted S.filtration 1 ∧
        TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N), c.Admissible) ∧
        (∀ N, ∀ c ∈ trialFamily (unitTrialY N) (unitTrialZ N),
          LinearGrowth c.y₀ ∧ ∀ i, LinearGrowth (c.z i)) ∧
        (∀ N, (trialFamily (unitTrialY N) (unitTrialZ N)).Nonempty) ∧
        SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, meanSq P (termY S t) = ENNReal.ofReal t) := by
  obtain ⟨h1, h2, h3, -⟩ := constant_dependence_hypotheses
  exact ⟨⟨h1, h2, h3⟩, deep_bsde_adapted_hypotheses⟩

end Acceptance

end MVFBSDE
