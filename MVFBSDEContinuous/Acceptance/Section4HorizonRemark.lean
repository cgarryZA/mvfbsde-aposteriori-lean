/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4HorizonRemark
import MVFBSDEContinuous.Horizon.Quantities
import MVFBSDEContinuous.Acceptance.Section4Remark41

/-!
# Remark 4.1 on the horizon `[0, T]`

Proofs of the statements of `MVFBSDEContinuous.PaperSpec.Section4HorizonRemark`. The arguments
of `MVFBSDEContinuous.Acceptance.Section4Remark41` use, of (H.1), only the Lipschitz condition
(H.1)(2) and the integrability (H.1)(3), together with (H.2); they are stated here for a
`BrownianSetting` under these hypotheses alone (`rmkR_vanishing_of_lipschitz`,
`rmkR_rate_decoupling_of_lipschitz`). A solution on `[0, T]` in a finite-horizon setting, read on
the first factor, solves (1.1) in the extension of the space by independent noise
(`BrownianSettingOn.SolvesMVFBSDEOn.extend`), where (H.1)(2), (H.1)(3) and (H.2) hold for the
generator read on the first factor and `R_π` is unchanged
(`BrownianSettingOn.pathRegularity_extend`).
The monotonicity (H.1)(1) is not used, and is not transferred to the extension.
-/

noncomputable section

open MeasureTheory Filter Topology
open LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE.Acceptance

open MVFBSDE.ItoStep MVFBSDE.PathReg

/-- The vanishing of the path regularity of Remark 4.1 in a `BrownianSetting`, under the Lipschitz
condition (H.1)(2), the integrability (H.1)(3) and (H.2): `R_π(X, Y, Z) → 0` as `N → ∞` for a
solution `(X, Y, Z)` of (1.1). -/
theorem rmkR_vanishing_of_lipschitz {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : BrownianSetting P d)
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {L : ℝ} (hLip : LipschitzH1 P T gen L)
    (hInt : IntegrabilityH1 P S.filtration T ξ₀ gen) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) :
    Tendsto (fun N : ℕ => pathRegularity P S.filtration T N X Y Z) atTop (𝓝 0) := by
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hLip.nonneg
  have hgb : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).1, fun t ht => (hl.1 t ht).1⟩
  have hgf : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.2, fun t ht => (hl.1 t ht).2.2⟩
  obtain ⟨rb, hrb, βb, hβbm, hβbi, hbb⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgb
    (fun t ht => (hInt.coeff.b t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.b t ht).2)
  obtain ⟨rf, hrf, βf, hβfm, hβfi, hbf⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgf
    (fun t ht => (hInt.coeff.f t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.f t ht).2)
  set c := ENNReal.ofReal (4 * L ^ 2) with hc
  set Θn := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P with hΘn
  have hΘn_lt : Θn < ∞ := lintegral_tripleExt_lt_top hsol.X_mem hsol.Y_mem hsol.Z_mem
  -- the coefficients along the solution, on an interval
  have hK : ∀ {F : Type} [NormedAddCommGroup F]
      (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F) (r : ℝ≥0∞) (β : Ω → ℝ≥0∞),
      Measurable β →
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d, ∀ μ ∈ P2 (Triple n m d),
        ‖φ ω s θ μ‖ₑ ^ 2 ≤ 2 * (2 * r ^ 2 + c *
          (‖θ - 0‖ₑ ^ 2 + wasserstein2 μ (Measure.dirac 0) ^ 2)) + β ω) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖φ ω s (tripleProcess X Y Z s ω)
            (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P
          ≤ 2 * (2 * r ^ 2 * ENNReal.ofReal T + 2 * c * Θn)
            + ENNReal.ofReal T * ∫⁻ ω, β ω ∂P := by
    intro F _ φ r β hβ hb a b ha hab hbT
    refine (lintegral_coeff_sq_le hb hβ hsol.X_mem hsol.Y_mem hsol.Z_mem ha hbT).trans ?_
    have hv : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal T :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hI : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P ≤ Θn :=
      lintegral_mono fun ω => lintegral_mono_set fun x hx => ⟨ha.trans hx.1, hx.2.trans hbT⟩
    gcongr
  set Kb := 2 * (2 * rb ^ 2 * ENNReal.ofReal T + 2 * c * Θn) + ENNReal.ofReal T * ∫⁻ ω, βb ω ∂P
    with hKb
  set Kf := 2 * (2 * rf ^ 2 * ENNReal.ofReal T + 2 * c * Θn) + ENNReal.ofReal T * ∫⁻ ω, βf ω ∂P
    with hKf
  have hrb' := hrb.ne
  have hrf' := hrf.ne
  have hΘn' := hΘn_lt.ne
  have hβbi' := hβbi.ne
  have hβfi' := hβfi.ne
  have hKb_lt : Kb ≠ ∞ := by rw [hKb]; finiteness
  have hKf_lt : Kf ≠ ∞ := by rw [hKf]; finiteness
  -- the stochastic integrands, on short intervals
  set Gσ : Ω × ℝ → ℝ≥0∞ := fun p => ‖extendByZero T (fun s ω => gen.σ ω s
    (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) p.2 p.1‖ₑ ^ 2 with hGσ
  set GZ : Ω × ℝ → ℝ≥0∞ := fun p => ‖extendByZero T Z p.2 p.1‖ₑ ^ 2 with hGZ
  have hσS := tendsto_smallSup (P := P) (T := T) (G := Gσ)
    (hsol.σ_mem.measurable.enorm.pow_const 2)
    (by rw [hGσ, ← lintegral_Icc_extendByZero _ le_rfl le_rfl]; exact hsol.σ_mem.sq_integrable)
  have hZS := tendsto_smallSup (P := P) (T := T) (G := GZ)
    (hsol.Z_mem.measurable.enorm.pow_const 2)
    (by rw [hGZ, ← lintegral_Icc_extendByZero _ le_rfl le_rfl]; exact hsol.Z_mem.sq_integrable)
  -- the supremum part
  have hsup : ∀ N : ℕ, 1 ≤ N → regSup P T N X Y
      ≤ (2 * ((d : ℝ≥0∞) * smallSup P T (stepSize T N) Gσ)
          + 2 * (ENNReal.ofReal (stepSize T N) * Kb))
        + (2 * ((d : ℝ≥0∞) * smallSup P T (stepSize T N) GZ)
          + 2 * (ENNReal.ofReal (stepSize T N) * Kf)) := by
    intro N hN
    refine iSup_le fun i => iSup₂_le fun t ht => ?_
    have ha : 0 ≤ gridTime T N i := gridTime_nonneg hT.le N i
    have hbT : t ≤ T := (cell_subset hT i ht).2
    have hlen : t - gridTime T N i ≤ stepSize T N := by
      have := gridTime_succ_sub' T N i
      linarith [ht.2]
    have hv : ENNReal.ofReal (t - gridTime T N i) ≤ ENNReal.ofReal (stepSize T N) :=
      ENNReal.ofReal_le_ofReal hlen
    refine add_le_add ((meanSq_X_sub_le S hsol ha ht.1 hbT).trans ?_)
      ((meanSq_Y_sub_le S hsol ha ht.1 hbT).trans ?_)
    · gcongr
      · rw [lintegral_Icc_extendByZero _ ha hbT]
        exact le_smallSup Gσ ha hbT hlen
      · exact hK gen.b rb βb hβbm hbb _ _ ha ht.1 hbT
    · gcongr
      · rw [lintegral_Icc_extendByZero _ ha hbT]
        exact le_smallSup GZ ha hbT hlen
      · exact hK gen.f rf βf hβfm hbf _ _ ha ht.1 hbT
  have hτ : Tendsto (fun N : ℕ => ENNReal.ofReal (stepSize T N)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_stepSize (T := T))
    rw [ENNReal.ofReal_zero] at this
    exact this
  have hB : Tendsto (fun N : ℕ => (2 * ((d : ℝ≥0∞) * smallSup P T (stepSize T N) Gσ)
          + 2 * (ENNReal.ofReal (stepSize T N) * Kb))
        + (2 * ((d : ℝ≥0∞) * smallSup P T (stepSize T N) GZ)
          + 2 * (ENNReal.ofReal (stepSize T N) * Kf))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hσS
      (Or.inr (ENNReal.natCast_ne_top d))) (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hτ (Or.inr hKb_lt))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hZS
      (Or.inr (ENNReal.natCast_ne_top d))) (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    have h4 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hτ (Or.inr hKf_lt))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using (h1.add h2).add (h3.add h4)
  have hsupT : Tendsto (fun N => regSup P T N X Y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ => bot_le)
      ((eventually_ge_atTop 1).mono fun N hN => hsup N hN)
  have hZT := tendsto_sum_regZ hT hsol.Z_mem (P := P)
  simpa [pathRegularity_eq] using hsupT.add hZT

/-- The rate of Remark 4.1 under decoupling fields in a `BrownianSetting`, under the Lipschitz
condition (H.1)(2), the integrability (H.1)(3) and (H.2): for a solution `(X, Y, Z)` of (1.1) with
decoupling fields `𝒰, 𝒱` that are `1/2`-Hölder in time and Lipschitz in the state and the law,
`R_π(X, Y, Z) = O(τ_N)`. -/
theorem rmkR_rate_decoupling_of_lipschitz {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : BrownianSetting P d)
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {L : ℝ} (hLip : LipschitzH1 P T gen L)
    (hInt : IntegrabilityH1 P S.filtration T ξ₀ gen) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z)
    {U : ℝ → Vec n → Measure (Vec n) → Vec m} {V : ℝ → Vec n → Measure (Vec n) → Mat m d}
    (hUY : ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] fun ω => U t (X t ω) (law P (X t)))
    (hVZ : ∀ t ∈ Set.Icc 0 T, Z t =ᵐ[P] fun ω => V t (X t ω) (law P (X t)))
    {K₁ : ℝ} (hK₁ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
      ‖U t x μ - U s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ) ∧
        ‖V t x μ - V s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ))
    {K₂ : ℝ} (hK₂ : ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
      ‖U t x μ - U t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal) ∧
        ‖V t x μ - V t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N) := by
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hLip.nonneg
  have hT0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hgb : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).1, fun t ht => (hl.1 t ht).1⟩
  have hgσ : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.σ ω t θ μ - gen.σ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.1, fun t ht => (hl.1 t ht).2.1⟩
  obtain ⟨rb, hrb, βb, hβbm, hβbi, hbb⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgb
    (fun t ht => (hInt.coeff.b t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.b t ht).2)
  obtain ⟨rσ, hrσ, βσ, hβσm, hβσi, hbσ⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgσ
    (fun t ht => (hInt.coeff.σ t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.σ t ht).2)
  set c := ENNReal.ofReal (4 * L ^ 2) with hc
  set Θn := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P with hΘn
  have hΘn' : Θn ≠ ∞ := (lintegral_tripleExt_lt_top hsol.X_mem hsol.Y_mem hsol.Z_mem).ne
  have hrb' := hrb.ne
  have hrσ' := hrσ.ne
  have hβbi' := hβbi.ne
  have hβσi' := hβσi.ne
  -- the second moments of `X`
  set Sn := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P with hSn
  have hSn' : Sn ≠ ∞ := hsol.σ_mem.sq_integrable.ne
  set Kb := 2 * (2 * rb ^ 2 * ENNReal.ofReal T + 2 * c * Θn) + ENNReal.ofReal T * ∫⁻ ω, βb ω ∂P
    with hKb
  have hbT : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P ≤ Kb := by
    simpa using lintegral_coeff_sq_le hbb hβbm hsol.X_mem hsol.Y_mem hsol.Z_mem le_rfl le_rfl
  have hξ₀ : MemLp ξ₀ 2 P := hInt.init.2
  have hξ₀' : meanSq P ξ₀ ≠ ∞ := (meanSq_lt_top_of_memLp hξ₀).ne
  set CX := 2 * (2 * meanSq P ξ₀ + 2 * ((d : ℝ≥0∞) * Sn)) + 2 * (ENNReal.ofReal T * Kb)
    with hCX_def
  have hCX' : CX ≠ ∞ := by rw [hCX_def, hKb]; finiteness
  have hCX : ∀ r ∈ Set.Icc 0 T, meanSq P (X r) ≤ CX := by
    intro r hr
    have heq : X r =ᵐ[P] fun ω => (ξ₀ ω + (S.itoIntegral hsol.σ_mem r ω
        - S.itoIntegral hsol.σ_mem 0 ω)) + ∫ s in Set.Icc 0 r, gen.b ω s
          (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) := by
      filter_upwards [hsol.forward r hr, itoIntegral_zero_ae S hsol.σ_mem] with ω h1 h2
      rw [h1, h2]
      simp only [Pi.zero_apply, sub_zero]
      abel
    rw [meanSq_congr_ae heq]
    refine (meanSq_add_le (hξ₀.1.add ((measurable_itoIntegral S hsol.σ_mem r).sub
      (measurable_itoIntegral S hsol.σ_mem 0)).aestronglyMeasurable)).trans (add_le_add ?_ ?_)
    · gcongr
      refine (meanSq_add_le hξ₀.1).trans (add_le_add le_rfl ?_)
      gcongr
      refine (meanSq_itoIntegral_sub_le S hsol.σ_mem le_rfl hr.1 hr.2).trans ?_
      gcongr
      exact lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc le_rfl hr.2)
    · gcongr
      refine (meanSq_setIntegral_le hsol.b_integrable le_rfl hr.2).trans ?_
      rw [sub_zero]
      gcongr
      · exact hr.2
      · exact (lintegral_mono fun ω => lintegral_mono_set
          (Set.Icc_subset_Icc le_rfl hr.2)).trans hbT
  have hXm : ∀ r ∈ Set.Icc 0 T, Measurable (X r) := fun r hr =>
    ((hsol.X_mem.adapted r hr).mono (𝓕.le r)).measurable
  have hX2 : ∀ r ∈ Set.Icc 0 T, MemLp (X r) 2 P := fun r hr =>
    memLp_of_meanSq_lt_top (hXm r hr).aestronglyMeasurable
      ((hCX r hr).trans_lt (lt_top_iff_ne_top.2 hCX'))
  have hμ : ∀ r ∈ Set.Icc 0 T, law P (X r) ∈ P2 (Vec n) := fun r hr => law_mem_P2 (hX2 r hr)
  -- the decoupling fields
  have hU₁ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
      ‖U t x μ - U s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ) :=
    fun t ht s hs x μ hμ => (hK₁ t ht s hs x μ hμ).1
  have hV₁ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
      ‖V t x μ - V s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ) :=
    fun t ht s hs x μ hμ => (hK₁ t ht s hs x μ hμ).2
  have hU₂ : ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
      ‖U t x μ - U t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal) :=
    fun t ht x x' μ hμ μ' hμ' => (hK₂ t ht x x' μ hμ μ' hμ').1
  have hV₂ : ∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
      ‖V t x μ - V t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal) :=
    fun t ht x x' μ hμ μ' hμ' => (hK₂ t ht x x' μ hμ μ' hμ').2
  set c₂ := ENNReal.ofReal (4 * K₂ ^ 2) with hc₂
  have hfield : ∀ {Gt : Type} [NormedAddCommGroup Gt] (F : ℝ → Vec n → Measure (Vec n) → Gt),
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
        ‖F t x μ - F s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
        ‖F t x μ - F t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) →
      ∀ r ∈ Set.Icc 0 T, meanSq P (fun ω => F r (X r ω) (law P (X r)))
        ≤ 2 * (ENNReal.ofReal (2 * K₁ ^ 2 * T) + 2 * c₂ * CX)
          + 2 * ‖F 0 0 (Measure.dirac 0)‖ₑ ^ 2 := by
    intro Gt _ F hF₁ hF₂ r hr
    have h0 : MemLp (fun _ : Ω => (0 : Vec n)) 2 P := memLp_const 0
    have hlaw0 : law P (fun _ : Ω => (0 : Vec n)) = Measure.dirac 0 := by
      simp [law, Measure.map_const]
    have hd := meanSq_field_sub_le hF₁ hF₂ hr hT0 (hX2 r hr) h0
    rw [hlaw0] at hd
    simp only [sub_zero] at hd
    have hmeas : AEStronglyMeasurable (fun ω => F r (X r ω) (law P (X r))
        - F 0 0 (Measure.dirac 0)) P :=
      (((continuous_field hF₂ hr (hμ r hr)).comp_stronglyMeasurable
        (hXm r hr).stronglyMeasurable).sub stronglyMeasurable_const).aestronglyMeasurable
    calc meanSq P (fun ω => F r (X r ω) (law P (X r)))
        = meanSq P (fun ω => (F r (X r ω) (law P (X r)) - F 0 0 (Measure.dirac 0))
            + F 0 0 (Measure.dirac 0)) := by simp
      _ ≤ 2 * meanSq P (fun ω => F r (X r ω) (law P (X r)) - F 0 0 (Measure.dirac 0))
            + 2 * meanSq P (fun _ => F 0 0 (Measure.dirac 0)) := meanSq_add_le hmeas
      _ ≤ _ := by
          gcongr
          · refine hd.trans ?_
            gcongr
            · rw [abs_of_nonneg hr.1]; exact hr.2
            · exact hCX r hr
          · simp [meanSq]
  set CY := 2 * (ENNReal.ofReal (2 * K₁ ^ 2 * T) + 2 * c₂ * CX)
    + 2 * ‖U 0 0 (Measure.dirac 0)‖ₑ ^ 2 with hCY_def
  set CZ := 2 * (ENNReal.ofReal (2 * K₁ ^ 2 * T) + 2 * c₂ * CX)
    + 2 * ‖V 0 0 (Measure.dirac 0)‖ₑ ^ 2 with hCZ_def
  have hCY' : CY ≠ ∞ := by rw [hCY_def]; finiteness
  have hCZ' : CZ ≠ ∞ := by rw [hCZ_def]; finiteness
  have hCY : ∀ r ∈ Set.Icc 0 T, meanSq P (Y r) ≤ CY := fun r hr => by
    rw [meanSq_congr_ae (hUY r hr)]; exact hfield U hU₁ hU₂ r hr
  have hCZ : ∀ r ∈ Set.Icc 0 T, meanSq P (Z r) ≤ CZ := fun r hr => by
    rw [meanSq_congr_ae (hVZ r hr)]; exact hfield V hV₁ hV₂ r hr
  -- the triple
  set CΘ := CX + CY + CZ with hCΘ_def
  have hCΘ' : CΘ ≠ ∞ := by rw [hCΘ_def]; finiteness
  have hΘm := measurable_tripleExt hsol.X_mem.measurable hsol.Y_mem.measurable
    hsol.Z_mem.measurable
  have hΘs : ∀ s ∈ Set.Icc 0 T, ∫⁻ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂P ≤ CΘ := by
    intro s hs
    have hYm : Measurable (Y s) := ((hsol.Y_mem.adapted s hs).mono (𝓕.le s)).measurable
    have hpt : ∀ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2
        = ‖X s ω‖ₑ ^ 2 + ‖Y s ω‖ₑ ^ 2 + ‖Z s ω‖ₑ ^ 2 := by
      intro ω
      rw [← tripleProcess_eq_tripleExt X Y Z hs ω]
      simp only [tripleProcess, enorm_sq_eq_ofReal, Triple.norm_sq_mk]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    simp_rw [hpt]
    rw [lintegral_add_left (show Measurable fun ω => ‖X s ω‖ₑ ^ 2 + ‖Y s ω‖ₑ ^ 2 from
      ((hXm s hs).enorm.pow_const 2).add (hYm.enorm.pow_const 2)),
      lintegral_add_left ((hXm s hs).enorm.pow_const 2)]
    exact add_le_add (add_le_add (hCX s hs) (hCY s hs)) (hCZ s hs)
  have hΘI : ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal (b - a) * CΘ := by
    intro a b ha hbT
    rw [lintegral_lintegral_swap (f := fun ω s => ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2)
      (hΘm.enorm.pow_const 2).aemeasurable]
    calc ∫⁻ s in Set.Icc a b, ∫⁻ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂P
        ≤ ∫⁻ _s in Set.Icc a b, CΘ :=
          setLIntegral_mono measurable_const fun s hs => hΘs s ⟨ha.trans hs.1, hs.2.trans hbT⟩
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]
  -- the coefficients along the solution
  have hφI : ∀ {Ft : Type} [NormedAddCommGroup Ft]
      (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Ft) (r : ℝ≥0∞) (β : Ω → ℝ≥0∞),
      Measurable β →
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d, ∀ μ ∈ P2 (Triple n m d),
        ‖φ ω s θ μ‖ₑ ^ 2 ≤ 2 * (2 * r ^ 2 + c *
          (‖θ - 0‖ₑ ^ 2 + wasserstein2 μ (Measure.dirac 0) ^ 2)) + β ω) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖φ ω s (tripleProcess X Y Z s ω)
            (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal (b - a) * (2 * (2 * r ^ 2 + 2 * c * CΘ) + ∫⁻ ω, β ω ∂P) := by
    intro Ft _ φ r β hβ hb a b ha hab hbT
    calc _ ≤ 2 * (2 * r ^ 2 * ENNReal.ofReal (b - a) + 2 * c *
          ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P)
          + ENNReal.ofReal (b - a) * ∫⁻ ω, β ω ∂P :=
          lintegral_coeff_sq_le hb hβ hsol.X_mem hsol.Y_mem hsol.Z_mem ha hbT
      _ ≤ 2 * (2 * r ^ 2 * ENNReal.ofReal (b - a) + 2 * c * (ENNReal.ofReal (b - a) * CΘ))
          + ENNReal.ofReal (b - a) * ∫⁻ ω, β ω ∂P := by
          gcongr
          exact hΘI a b ha hbT
      _ = _ := by ring
  set Cb := 2 * (2 * rb ^ 2 + 2 * c * CΘ) + ∫⁻ ω, βb ω ∂P with hCb_def
  set Cσ := 2 * (2 * rσ ^ 2 + 2 * c * CΘ) + ∫⁻ ω, βσ ω ∂P with hCσ_def
  -- the increments of `X`
  set CXi := 2 * ((d : ℝ≥0∞) * Cσ) + 2 * (ENNReal.ofReal T * Cb) with hCXi_def
  have hXi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      meanSq P (fun ω => X b ω - X a ω) ≤ ENNReal.ofReal (b - a) * CXi := by
    intro a b ha hab hbT
    have hℓ : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal (by linarith)
    calc meanSq P (fun ω => X b ω - X a ω)
        ≤ 2 * ((d : ℝ≥0∞) * (ENNReal.ofReal (b - a) * Cσ))
          + 2 * (ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) * Cb)) := by
          refine (meanSq_X_sub_le S hsol ha hab hbT).trans ?_
          gcongr
          · exact hφI gen.σ rσ βσ hβσm hbσ a b ha hab hbT
          · exact hφI gen.b rb βb hβbm hbb a b ha hab hbT
      _ ≤ 2 * ((d : ℝ≥0∞) * (ENNReal.ofReal (b - a) * Cσ))
          + 2 * (ENNReal.ofReal (b - a) * (ENNReal.ofReal T * Cb)) := by gcongr
      _ = _ := by rw [hCXi_def]; ring
  -- the increments of the fields along `X`
  set CF := ENNReal.ofReal (2 * K₁ ^ 2) + 2 * c₂ * CXi with hCF_def
  have hFi : ∀ {Gt : Type} [NormedAddCommGroup Gt] (F : ℝ → Vec n → Measure (Vec n) → Gt),
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x : Vec n, ∀ μ ∈ P2 (Vec n),
        ‖F t x μ - F s x μ‖ ≤ K₁ * |t - s| ^ (1 / 2 : ℝ)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x x' : Vec n, ∀ μ ∈ P2 (Vec n), ∀ μ' ∈ P2 (Vec n),
        ‖F t x μ - F t x' μ'‖ ≤ K₂ * (‖x - x'‖ + (wasserstein2 μ μ').toReal)) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        meanSq P (fun ω => F b (X b ω) (law P (X b)) - F a (X a ω) (law P (X a)))
          ≤ ENNReal.ofReal (b - a) * CF := by
    intro Gt _ F hF₁ hF₂ a b ha hab hbT
    have haT : a ∈ Set.Icc 0 T := ⟨ha, hab.trans hbT⟩
    have hbT' : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hbT⟩
    refine (meanSq_field_sub_le hF₁ hF₂ hbT' haT (hX2 b hbT') (hX2 a haT)).trans ?_
    rw [abs_of_nonneg (by linarith), ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (2 * K₁ ^ 2) * ENNReal.ofReal (b - a)
          + 2 * c₂ * meanSq P (fun ω => X b ω - X a ω)
        ≤ ENNReal.ofReal (2 * K₁ ^ 2) * ENNReal.ofReal (b - a)
          + 2 * c₂ * (ENNReal.ofReal (b - a) * CXi) := by gcongr; exact hXi a b ha hab hbT
      _ = _ := by rw [hCF_def]; ring
  -- the supremum part
  have hτ0 : ∀ N : ℕ, 1 ≤ N → 0 < stepSize T N := fun N hN => stepSize_pos' hT hN
  have hsup : ∀ N : ℕ, 1 ≤ N → regSup P T N X Y ≤ ENNReal.ofReal (stepSize T N) * (CXi + CF) := by
    intro N hN
    refine iSup_le fun i => iSup₂_le fun t ht => ?_
    have ha : 0 ≤ gridTime T N i := gridTime_nonneg hT.le N i
    have hbT : t ≤ T := (cell_subset hT i ht).2
    have hlen : t - gridTime T N i ≤ stepSize T N := by
      have := gridTime_succ_sub' T N i
      linarith [ht.2]
    have hv : ENNReal.ofReal (t - gridTime T N i) ≤ ENNReal.ofReal (stepSize T N) :=
      ENNReal.ofReal_le_ofReal hlen
    have htT : t ∈ Set.Icc 0 T := ⟨ha.trans ht.1, hbT⟩
    have hiT : gridTime T N i ∈ Set.Icc 0 T := ⟨ha, ht.1.trans hbT⟩
    have hYeq : meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω)
        = meanSq P (fun ω => U t (X t ω) (law P (X t))
          - U (gridTime T N i) (X (gridTime T N i) ω) (law P (X (gridTime T N i)))) := by
      refine meanSq_congr_ae ?_
      filter_upwards [hUY t htT, hUY _ hiT] with ω h1 h2
      rw [h1, h2]
    rw [hYeq, mul_add]
    refine add_le_add ((hXi _ _ ha ht.1 hbT).trans ?_) ((hFi U hU₁ hU₂ _ _ ha ht.1 hbT).trans ?_)
    · gcongr
    · gcongr
  -- the `Z` part
  have hZpart : ∀ N : ℕ, 1 ≤ N → ∀ j : Fin N, regZ P 𝓕 T N Z j
      ≤ 4 * (ENNReal.ofReal (stepSize T N) * (ENNReal.ofReal (stepSize T N) * CF)) := by
    intro N hN j
    have htj : gridTime T N j ∈ Set.Icc 0 T :=
      ⟨gridTime_nonneg hT.le N j, gridTime_le_T hT (by omega)⟩
    set η : Ω → Mat m d := fun ω => V (gridTime T N j) (X (gridTime T N j) ω)
      (law P (X (gridTime T N j))) with hη
    have hηsm : StronglyMeasurable[𝓕 (gridTime T N j)] η :=
      (continuous_field hV₂ htj (hμ _ htj)).comp_stronglyMeasurable
        (hsol.X_mem.adapted _ htj)
    have hηm : Measurable η := (hηsm.mono (𝓕.le _)).measurable
    have hη2 : MemLp η 2 P := by
      refine memLp_of_meanSq_lt_top hηm.aestronglyMeasurable ?_
      rw [hη, ← meanSq_congr_ae (hVZ _ htj)]
      exact (hCZ _ htj).trans_lt (lt_top_iff_ne_top.2 hCZ')
    refine (lintegral_cell_sub_zBar_le hT hN hsol.Z_mem j hηsm hη2).trans ?_
    gcongr
    have hcellT := cell_subset hT j
    have hext : ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖Z t ω - η ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
          ‖extendByZero T Z t ω - η ω‖ₑ ^ 2 ∂volume ∂P := by
      refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp [extendByZero, Set.indicator_of_mem (hcellT hs)]
    rw [hext, lintegral_lintegral_swap (f := fun ω t => ‖extendByZero T Z t ω - η ω‖ₑ ^ 2)
      ((hsol.Z_mem.measurable.sub (hηm.comp measurable_fst)).enorm.pow_const 2).aemeasurable]
    calc ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
          ∫⁻ ω, ‖extendByZero T Z t ω - η ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ _t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ENNReal.ofReal (stepSize T N) * CF := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          have htT := hcellT ht
          have hlen : t - gridTime T N j ≤ stepSize T N := by
            have := gridTime_succ_sub' T N j
            linarith [ht.2]
          have h1 : ∫⁻ ω, ‖extendByZero T Z t ω - η ω‖ₑ ^ 2 ∂P
              = meanSq P (fun ω => V t (X t ω) (law P (X t)) - η ω) := by
            refine meanSq_congr_ae ?_
            filter_upwards [hVZ t htT] with ω h
            simp [extendByZero, Set.indicator_of_mem htT, h]
          rw [h1]
          refine (hFi V hV₁ hV₂ _ _ htj.1 ht.1 htT.2).trans ?_
          gcongr
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, volume_cell, mul_comm]
  -- the bound
  set Ctot := CXi + CF + 4 * ENNReal.ofReal T * CF with hCtot_def
  have hCtot' : Ctot ≠ ∞ := by
    rw [hCtot_def, hCF_def, hCXi_def, hCb_def, hCσ_def]; finiteness
  refine ⟨Ctot.toReal + 1, by positivity, 0, fun N hN _ => ?_⟩
  have hNτ : (N : ℝ≥0∞) * ENNReal.ofReal (stepSize T N) = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [stepSize]
    field_simp
  calc pathRegularity P S.filtration T N X Y Z
      = regSup P T N X Y + ∑ j, regZ P 𝓕 T N Z j := pathRegularity_eq _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal (stepSize T N) * (CXi + CF)
        + ∑ _j : Fin N, 4 * (ENNReal.ofReal (stepSize T N) *
          (ENNReal.ofReal (stepSize T N) * CF)) :=
        add_le_add (hsup N hN) (Finset.sum_le_sum fun j _ => hZpart N hN j)
    _ = ENNReal.ofReal (stepSize T N) * Ctot := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCtot_def]
        calc ENNReal.ofReal (stepSize T N) * (CXi + CF)
              + (N : ℝ≥0∞) * (4 * (ENNReal.ofReal (stepSize T N) *
                (ENNReal.ofReal (stepSize T N) * CF)))
            = ENNReal.ofReal (stepSize T N) * (CXi + CF)
              + 4 * ((N : ℝ≥0∞) * ENNReal.ofReal (stepSize T N)) *
                (ENNReal.ofReal (stepSize T N) * CF) := by ring
          _ = _ := by rw [hNτ]; ring
    _ ≤ ENNReal.ofReal (stepSize T N) * ENNReal.ofReal (Ctot.toReal + 1) := by
        gcongr
        calc Ctot = ENNReal.ofReal Ctot.toReal := (ENNReal.ofReal_toReal hCtot').symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal ((Ctot.toReal + 1) * stepSize T N) := by
        rw [← ENNReal.ofReal_mul (hτ0 N hN).le, mul_comm]

/-- Remark 4.1 (Remark 4.1 of the journal version), the vanishing of the path regularity, on
`[0, T]`. -/
theorem rmkR_vanishing_on : PaperSpec.rmkR_vanishing_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  have key := rmkR_vanishing_of_lipschitz hT (S.extend hT.le B)
    (Bridges.LipschitzH1.compFst (P' := P') hH.lipschitz)
    (S.integrabilityH1_extend hT.le B hH.integrable)
    (Bridges.TimeRegularity.compFst (P' := P') hρ)
    (Bridges.BrownianSettingOn.SolvesMVFBSDEOn.extend S hT B hsol)
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact S.pathRegularity_extend hT B hN hsol.Z_mem.measurable

/-- Remark 4.1 (Remark 4.1 of the journal version), the rate under decoupling fields, on
`[0, T]`. -/
theorem rmkR_rate_decoupling_on : PaperSpec.rmkR_rate_decoupling_on := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol U V hUY hVZ
    ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  have hXm : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P := fun t ht =>
    ((hsol.X_mem.adapted t ht).mono (S.filtration.le t)).measurable.aemeasurable
  have hUY' : ∀ t ∈ Set.Icc 0 T, (fun p : Ω × Ω' => Y t p.1) =ᵐ[P.prod P']
      fun p => U t (X t p.1) (law (P.prod P') fun p : Ω × Ω' => X t p.1) := by
    intro t ht
    rw [Bridges.law_comp_fst (hXm t ht)]
    exact Bridges.ae_eq_comp_fst (hUY t ht)
  have hVZ' : ∀ t ∈ Set.Icc 0 T, (fun p : Ω × Ω' => Z t p.1) =ᵐ[P.prod P']
      fun p => V t (X t p.1) (law (P.prod P') fun p : Ω × Ω' => X t p.1) := by
    intro t ht
    rw [Bridges.law_comp_fst (hXm t ht)]
    exact Bridges.ae_eq_comp_fst (hVZ t ht)
  obtain ⟨C, hC, N₀, h⟩ := rmkR_rate_decoupling_of_lipschitz hT (S.extend hT.le B)
    (Bridges.LipschitzH1.compFst (P' := P') hH.lipschitz)
    (S.integrabilityH1_extend hT.le B hH.integrable)
    (Bridges.TimeRegularity.compFst (P' := P') hρ)
    (Bridges.BrownianSettingOn.SolvesMVFBSDEOn.extend S hT B hsol) hUY' hVZ' hK₁ hK₂
  refine ⟨C, hC, N₀, fun N hN hNN => ?_⟩
  rw [← S.pathRegularity_extend hT B hN hsol.Z_mem.measurable]
  exact h N hN hNN

end MVFBSDE.Acceptance
