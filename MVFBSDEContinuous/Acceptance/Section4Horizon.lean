/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4Horizon
import MVFBSDEContinuous.Horizon.Quantities
import MVFBSDEContinuous.Acceptance.Section4Dependence

/-!
# Section 4 on the horizon `[0, T]`

Proofs of the statements of `MVFBSDEContinuous.PaperSpec.Section4Horizon`: Proposition 4.1,
Theorem 4.2 in its true forms, Corollary 4.3, Remark 4.3 and the dependence of their constants
(Remark 3.1), with adapted coefficients, in a finite-horizon setting. The proofs are those of the
`BrownianSetting` versions. The discrete results (Theorems 2.5, 3.1, 3.2) are applied on `Ω`
with `S.filtration` and the grid values of `W`, which form a driving martingale
(`BrownianSettingOn.isDrivingMartingale_gridW`); the one continuous-time input, the bound of the
estimator of the grid values of the solution, is `BrownianSettingOn.estimator_gridTuple_le`,
obtained in an extension of the space by independent noise. The monotonicity (H.1)(1) is used
only on `Ω`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- Proposition 4.1 on `[0, T]` from a bound of Theorem 3.2 on the grid of a finite-horizon
setting, with the constant `C₂ · timeErrorConst T L 1`. -/
theorem time_error_of_on {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Bridges.BrownianSettingOn P T d}
    {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted S.filtration T)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDEOn S ξ₀ gen X Y Z) {C₂ : ℝ} (hC₂ : 0 < C₂) {N₀ : ℕ}
    (h32 : ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P S.filtration T N W →
      ∀ û : Tuple Ω n m d N, InSN P S.filtration T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C₂ * estimator P T N ξ₀ gen W û) :
    ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW N) u →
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
    (S.gridW N)
  have h := h32 N hN hNN (S.gridW N) (S.isDrivingMartingale_gridW hT hN) _ hû u hu
  have hest := S.estimator_gridTuple_le hT hN hH.lipschitz hH.integrable had hρ hsol hR'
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
      ≤ ENNReal.ofReal C₂ * estimator P T N ξ₀ gen (S.gridW N)
          (ItoStep.gridTuple P S.filtration T N X Y Z) := h
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (ItoStep.timeErrorConst T L 1)
          * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z)) :=
        mul_le_mul_right hest _
    _ = _ := by rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]

/-- Proposition 4.1 (Proposition 4.2 of the journal version) with adapted coefficients on
`[0, T]`. -/
theorem time_error_adapted_on : PaperSpec.time_error_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C₂, hC₂, N₀, h32⟩ := error_reliable_discrete_exp_adapted n m d hn hm hd T hT Ω P
    S.filtration ξ₀ gen G α β₁ β₂ L hH had
  exact ⟨C₂ * ItoStep.timeErrorConst T L 1, mul_pos hC₂ (ItoStep.timeErrorConst_pos hT L 1), N₀,
    time_error_of_on hT hH had hρ hsol hC₂ h32⟩

/-- The three bounds of Theorem 4.2 with adapted coefficients on `[0, T]`, under one constant and
one threshold. -/
theorem thm42_bounds_adapted_on (n m d : ℕ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (T : ℝ)
    (hT : 0 < T) (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [hP : IsProbabilityMeasure P]
    (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ)
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted S.filtration T)
    (ρ : ℝ≥0∞ → ℝ≥0∞) (hρ : TimeRegularity P T gen ρ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (hsol : SolvesMVFBSDEOn S ξ₀ gen X Y Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) := by
  obtain ⟨C₁, hC₁, N₁, h41⟩ := time_error_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  obtain ⟨C₂, hC₂, N₂, h32⟩ := error_reliable_discrete_exp_adapted n m d hn hm hd T hT Ω P
    S.filtration ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨C₃, hC₃, h31⟩ := error_efficient_discrete_exp_adapted T hT L
  obtain ⟨N₃, -, hwp⟩ := wp_bwd_imp_adapted n m d hn hm hd T hT Ω mΩ P hP S.filtration ξ₀ gen
    G α β₁ β₂ L hH had
  have hK : 0 < thm42Const C₁ C₂ C₃ := by rw [thm42Const]; positivity
  refine ⟨thm42Const C₁ C₂ C₃, hK, max N₁ (max N₂ N₃), thm42_bounds_of_filtration hT
    (fun N hN => S.isDrivingMartingale_gridW hT hN) hsol.X_mem hsol.Y_mem hsol.Z_mem ρ hC₁ hC₂ hC₃
    h41
    h32 (fun N hN W hW û hû u hu => h31 n m d hn hm hd Ω P S.filtration ξ₀ gen hH.measurable had
      hH.lipschitz N hN W hW û hû u hu) fun N hN hN3 W hW => (hwp N hN hN3 W hW).1⟩

/-- The last sentence of Theorem 4.2 with adapted coefficients on `[0, T]`. -/
theorem a_posterior_conts_errGrid_adapted_on : PaperSpec.a_posterior_conts_errGrid_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin =>
    ⟨(h N hN hNN Xh Yh Zh hin).1, (h N hN hNN Xh Yh Zh hin).2.1⟩⟩

/-- The display (4.reliable_T) of Theorem 4.2 with `ERR_π` and adapted coefficients on `[0, T]`. -/
theorem reliable_T_errGrid_adapted_on : PaperSpec.reliable_T_errGrid_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin => (h N hN hNN Xh Yh Zh hin).2.1⟩

/-- The display (4.efficient_T) of Theorem 4.2 with adapted coefficients on `[0, T]`. -/
theorem efficient_T_adapted_on : PaperSpec.efficient_T_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin => (h N hN hNN Xh Yh Zh hin).2.2⟩

/-- Theorem 4.2 with adapted coefficients on `[0, T]`, without the bound of `ℰ_π` by `ERR`. -/
theorem a_posterior_conts_adapted_on : PaperSpec.a_posterior_conts_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin =>
    ⟨(h N hN hNN Xh Yh Zh hin).2.2, (h N hN hNN Xh Yh Zh hin).1,
      (h N hN hNN Xh Yh Zh hin).2.1⟩⟩

/-- Corollary 4.3 (Corollary 4.5 of the journal version) with adapted coefficients on `[0, T]`. -/
theorem deep_bsde_adapted_on : PaperSpec.deep_bsde_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := efficient_T_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  refine ⟨C, hC, N₀, fun N hN hNN c hc => ?_⟩
  have hin := deepTuple_inSN0 hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init
    (S.isDrivingMartingale_gridW hT hN) (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2
  have key := h N hN hNN _ _ _ hin
  rwa [show Tuple.ofTriple (deepX P T N ξ₀ gen (S.gridW N) c)
      (deepY P T N ξ₀ gen (S.gridW N) c) (deepZ P T N ξ₀ gen (S.gridW N) c)
      = deepTuple P T N ξ₀ gen (S.gridW N) c from rfl, estimator_deepTuple] at key

/-- Remark 4.3 (Remark 4.6 of the journal version), the stability of the Euler scheme, with
adapted coefficients on `[0, T]`. -/
theorem rmk43_euler_adapted_on : PaperSpec.rmk43_euler_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ 𝒴 𝒵 hadm hlin
  refine ⟨eulerConst T L, eulerConst_pos hT.le L, fun N hN c hc u hu => ?_⟩
  exact deep_euler_bound hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init
    (S.isDrivingMartingale_gridW hT hN) (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2 hu

/-- Remark 4.3 (Remark 4.6 of the journal version), the bound of the terminal loss, with adapted
coefficients on `[0, T]`. -/
theorem rmk43_loss_adapted_on : PaperSpec.rmk43_loss_adapted_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ 𝒴 𝒵 hadm hlin X Y Z hsol
  obtain ⟨C₁, hC₁, N₁, h41⟩ := time_error_adapted_on n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  obtain ⟨C₃, hC₃, h31⟩ := error_efficient_discrete_exp_adapted T hT L
  obtain ⟨N₃, -, hwp⟩ := wp_bwd_imp_adapted n m d hn hm hd T hT Ω mΩ P hP S.filtration ξ₀ gen
    G α β₁ β₂ L hH had
  set CE := eulerConst T L
  have hCE : 0 < CE := eulerConst_pos hT.le L
  set K : ℝ := C₃ * (CE + 2) * (2 * (1 + C₁)) with hK_def
  have hK : 0 < K := by positivity
  refine ⟨K, hK, max N₁ N₃, fun N hN hNN => ⟨?_, ?_⟩⟩
  · exact iInf_congr fun c => iInf_congr fun _ =>
      (estimator_deepTuple P T ξ₀ gen (S.gridW N) c).symm
  have hN1 : N₁ ≤ N := le_of_max_le_left hNN
  have hN3 : N₃ ≤ N := le_of_max_le_right hNN
  set W := S.gridW N
  have hW : IsDrivingMartingale P S.filtration T N W := S.isDrivingMartingale_gridW hT hN
  obtain ⟨u, hu⟩ := (hwp N hN hN3 W hW).1
  set A := ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z
  set q : Trial n m d N → ℝ≥0∞ := fun c =>
    meanSq P (fun ω => deepY P T N ξ₀ gen W c 0 ω - Y 0 ω)
      + ∑ i : Fin N, meanSq P (fun ω => deepZ P T N ξ₀ gen W c i ω
          - zBar P S.filtration T N Z i ω) * ENNReal.ofReal (stepSize T N) with hq
  have hY0 : StronglyMeasurable (Y 0) :=
    (hsol.Y_mem.adapted 0 ⟨le_rfl, hT.le⟩).mono (S.filtration.le 0)
  have hZb : ∀ i, StronglyMeasurable (zBar P S.filtration T N Z i) := fun i => by
    have h := (stronglyMeasurable_condExp (μ := P) (m := S.filtration (gridTime T N i))
      (f := fun ω' => ∫ s in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), Z s ω')).mono
      (S.filtration.le _)
    exact h.const_smul (stepSize T N)⁻¹
  -- Proposition 4.1 for `u`
  have hP41 : meanSq P (fun ω => Y 0 ω - u.Y 0 ω)
      + ∑ i : Fin N, meanSq P (fun ω => zBar P S.filtration T N Z i ω - u.Z i ω)
        * ENNReal.ofReal (stepSize T N)
      + meanSq P (u.M (Fin.last N)) ≤ ENNReal.ofReal C₁ * A := by
    refine le_trans ?_ (h41 N hN hN1 u hu)
    unfold errGrid
    gcongr
    have h0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
    refine le_trans ?_ (le_iSup _ (0 : Fin (N + 1)))
    rw [h0]
    exact le_add_self
  have hone : ∀ c ∈ trialFamily (𝒴 N) (𝒵 N),
      estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c) ≤ ENNReal.ofReal K * (A + q c) := by
    intro c hc
    have hDS : InSN P S.filtration T N W (deepTuple P T N ξ₀ gen W c) :=
      (deepTuple_inSN0 hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init hW
        (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2).1
    have h31' : estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c)
        ≤ ENNReal.ofReal C₃ * errorSq P T N (deepTuple P T N ξ₀ gen W c) u := by
      have := h31 n m d hn hm hd Ω P S.filtration ξ₀ gen hH.measurable had hH.lipschitz N hN W
        hW _ hDS u hu
      rwa [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hC₃).ne' ENNReal.ofReal_ne_top,
        mul_comm] at this
    have hb := estimator_deep_le hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init hW
      (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2 hu hY0 hZb h31'
    refine hb.trans ?_
    have hK' : ENNReal.ofReal K
        = ENNReal.ofReal C₃ * (ENNReal.ofReal CE + 2) * (2 * (1 + ENNReal.ofReal C₁)) := by
      rw [hK_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add hCE.le (by norm_num), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (by norm_num) hC₁.le]
      simp
    rw [hK', mul_assoc, mul_assoc]
    gcongr
    calc 2 * q c + 2 * (meanSq P (fun ω => Y 0 ω - u.Y 0 ω)
          + ∑ i : Fin N, meanSq P (fun ω => zBar P S.filtration T N Z i ω - u.Z i ω)
            * ENNReal.ofReal (stepSize T N) + meanSq P (u.M (Fin.last N)))
        ≤ 2 * q c + 2 * (ENNReal.ofReal C₁ * A) := by gcongr
      _ ≤ 2 * q c + 2 * (ENNReal.ofReal C₁ * A) + (2 * A + 2 * ENNReal.ofReal C₁ * q c) :=
          le_self_add
      _ = 2 * (1 + ENNReal.ofReal C₁) * (A + q c) := by ring
  calc (⨅ c ∈ trialFamily (𝒴 N) (𝒵 N),
        estimator P T N ξ₀ gen W (deepTuple P T N ξ₀ gen W c))
      ≤ ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), ENNReal.ofReal K * (A + q c) :=
        iInf₂_mono hone
    _ = ENNReal.ofReal K * (A + ⨅ c ∈ trialFamily (𝒴 N) (𝒵 N), q c) := by
        have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
        rw [ENNReal.add_iInf, ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]
        refine iInf_congr fun c => ?_
        rw [ENNReal.add_iInf, ENNReal.mul_iInf_of_ne hK0 ENNReal.ofReal_ne_top]

/-- Remark 3.1 for Proposition 4.1 with adapted coefficients on `[0, T]`. -/
theorem time_error_constant_dependence_adapted_on :
    PaperSpec.time_error_constant_dependence_adapted_on := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C₂, hC₂, h⟩ := constant_dependence_adapted T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C₂ * ItoStep.timeErrorConst T L 1, mul_pos hC₂ (ItoStep.timeErrorConst_pos hT L 1), ?_⟩
  intro n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ X Y Z hsol
  obtain ⟨N₀, h32⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S.filtration ξ₀ gen hH had
  exact ⟨N₀, time_error_of_on hT hH had hρ hsol hC₂ h32⟩

/-- The three true bounds of Theorem 4.2 with adapted coefficients on `[0, T]`, with a constant
chosen before the dimensions. -/
theorem thm42_constant_dependence_adapted_on (T : ℝ) (hT : 0 < T) (α β₁ β₂ L κ κ₁ κ₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ G : Matrix (Fin m) (Fin n) ℝ,
      specNorm G = κ → (n ≤ m → specNorm ((G.transpose * G)⁻¹ * G.transpose) = κ₁) →
      (m ≤ n → specNorm ((G * G.transpose)⁻¹ * G) = κ₂) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      SolvesMVFBSDEOn S ξ₀ gen X Y Z →
      ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) := by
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
  exact ⟨max N₂ (max N₂ N₃), thm42_bounds_of_filtration hT
    (fun N hN => S.isDrivingMartingale_gridW hT hN) hsol.X_mem hsol.Y_mem hsol.Z_mem ρ hC₁ hC₂ hC₃
    (time_error_of_on hT hH had hρ hsol hC₂ h32) h32
    (fun N hN W hW û hû u hu => h31 n m d hn hm hd Ω P S.filtration ξ₀ gen hH.measurable had
      hH.lipschitz N hN W hW û hû u hu) fun N hN hN3 W hW => (hwp N hN hN3 W hW).1⟩

/-- Remark 3.1 for Theorem 4.2 with adapted coefficients on `[0, T]`. -/
theorem a_posterior_conts_constant_dependence_adapted_on :
    PaperSpec.a_posterior_conts_constant_dependence_adapted_on := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := thm42_constant_dependence_adapted_on T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ X Y Z hsol => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH had ρ hρ X Y Z hsol
  exact ⟨N₀, fun N hN hNN Xh Yh Zh hin =>
    ⟨(hN₀ N hN hNN Xh Yh Zh hin).2.2, (hN₀ N hN hNN Xh Yh Zh hin).1,
      (hN₀ N hN hNN Xh Yh Zh hin).2.1⟩⟩

/-- Remark 3.1 for Corollary 4.3 with adapted coefficients on `[0, T]`. -/
theorem deep_bsde_constant_dependence_adapted_on :
    PaperSpec.deep_bsde_constant_dependence_adapted_on := by
  intro T hT α β₁ β₂ L κ κ₁ κ₂
  obtain ⟨C, hC, h⟩ := thm42_constant_dependence_adapted_on T hT α β₁ β₂ L κ κ₁ κ₂
  refine ⟨C, hC, fun n m d hn hm hd G hκ hκ₁ hκ₂ Ω mΩ P hP S ξ₀ gen hH had ρ hρ 𝒴 𝒵 hadm hlin
    X Y Z hsol => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h n m d hn hm hd G hκ hκ₁ hκ₂ Ω P S ξ₀ gen hH had ρ hρ X Y Z hsol
  refine ⟨N₀, fun N hN hNN c hc => ?_⟩
  have hin := deepTuple_inSN0 hT hN had hH.lipschitz hH.integrable.coeff hH.integrable.init
    (S.isDrivingMartingale_gridW hT hN) (hadm N c hc) (hlin N c hc).1 (hlin N c hc).2
  have key := (hN₀ N hN hNN _ _ _ hin).2.2
  rwa [show Tuple.ofTriple (deepX P T N ξ₀ gen (S.gridW N) c)
      (deepY P T N ξ₀ gen (S.gridW N) c) (deepZ P T N ξ₀ gen (S.gridW N) c)
      = deepTuple P T N ξ₀ gen (S.gridW N) c from rfl, estimator_deepTuple] at key

end MVFBSDE.Acceptance
