/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.PathRate
import MVFBSDEContinuous.PathRegularity.Solution
import MVFBSDEContinuous.Acceptance.Section4Witnesses

/-!
# Remark 4.1: the first-order rate from the regularity of `Z`

The bound `R_π(X, Y, Z) = O(τ_N)` of Remark 4.1 for a solution of (1.1) whose control process `Z`
has bounded second moments and `L²` time regularity at first order (`ZSecondMomentBound`,
`ZL2TimeRegularity`). The equation of `X` and the linear growth of `b, σ` give
`sup_t 𝔼|X_t|² < ∞`; the increments of `Y` from one time where `Y` is square integrable give
`sup_t 𝔼|Y_t|² < ∞`; with the bound on `Z` the triple has `𝔼 ∫_a^b |Θ|² ≤ C (b - a)`, so the
coefficients along it do as well, and the Itô isometry gives `𝔼|X_b - X_a|² + 𝔼|Y_b - Y_a|²
≤ C (b - a)`. The `Z` part of `R_π` is at most four times the distance of `ZL2TimeRegularity`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE.Acceptance

open MVFBSDE.ItoStep MVFBSDE.PathReg

/-- An `L¹`-in-time bound from a bound at almost every time: for a jointly measurable
`G ≥ 0` with `∫ G(ω, s) dP ≤ K` for almost every `s ∈ [0, T]` and `[a, b] ⊆ [0, T]`,
`𝔼 ∫_a^b G ≤ (b - a) K`. -/
lemma lintegral_Icc_le_of_ae_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ} {G : Ω × ℝ → ℝ≥0∞} (hG : Measurable G) {K : ℝ≥0∞}
    (hK : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∫⁻ ω, G (ω, s) ∂P ≤ K) {a b : ℝ}
    (ha : 0 ≤ a) (hbT : b ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, G (ω, s) ∂volume ∂P ≤ ENNReal.ofReal (b - a) * K := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := fun x hx => ⟨ha.trans hx.1, hx.2.trans hbT⟩
  rw [lintegral_lintegral_swap (f := fun ω s => G (ω, s)) hG.aemeasurable]
  calc ∫⁻ s in Set.Icc a b, ∫⁻ ω, G (ω, s) ∂P
      ≤ ∫⁻ _s in Set.Icc a b, K := lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hsub hK)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]

/-- The first-order rate of Remark 4.1 from the regularity of `Z`, in a `BrownianSetting`,
under the Lipschitz condition (H.1)(2), the integrability (H.1)(3) and (H.2): for a solution
`(X, Y, Z)` of (1.1) whose `Z` has bounded second moments and `L²` time regularity at first order,
`R_π(X, Y, Z) = O(τ_N)`. -/
theorem rmkR_rate_of_zRegularity_of_lipschitz {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : BrownianSetting P d)
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {L : ℝ} (hLip : LipschitzH1 P T gen L)
    (hInt : IntegrabilityH1 P S.filtration T ξ₀ gen) {ρ : ℝ≥0∞ → ℝ≥0∞}
    (hρ : TimeRegularity P T gen ρ) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z)
    (hZK : PaperSpec.ZSecondMomentBound P T Z)
    (hZR : PaperSpec.ZL2TimeRegularity P S.filtration T Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      pathRegularity P S.filtration T N X Y Z ≤ ENNReal.ofReal (C * stepSize T N) := by
  obtain ⟨KZ, hKZ⟩ := hZK
  obtain ⟨CR, hCR⟩ := hZR
  set 𝓕 := S.filtration with h𝓕
  have hL : 0 ≤ L := hLip.nonneg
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
  have hgf : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.2, fun t ht => (hl.1 t ht).2.2⟩
  obtain ⟨rb, hrb, βb, hβbm, hβbi, hbb⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgb
    (fun t ht => (hInt.coeff.b t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.b t ht).2)
  obtain ⟨rσ, hrσ, βσ, hβσm, hβσi, hbσ⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgσ
    (fun t ht => (hInt.coeff.σ t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.σ t ht).2)
  obtain ⟨rf, hrf, βf, hβfm, hβfi, hbf⟩ := exists_coeff_bound hL hρ.monotone hρ.map_zero
    hρ.continuousAt_zero hT hgf
    (fun t ht => (hInt.coeff.f t ht).1.mono (𝓕.le t))
    (fun t ht => (hInt.coeff.f t ht).2)
  set c := ENNReal.ofReal (4 * L ^ 2) with hc
  set Θn := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P with hΘn
  have hΘn' : Θn ≠ ∞ := (lintegral_tripleExt_lt_top hsol.X_mem hsol.Y_mem hsol.Z_mem).ne
  have hrb' := hrb.ne
  have hrσ' := hrσ.ne
  have hrf' := hrf.ne
  have hβbi' := hβbi.ne
  have hβσi' := hβσi.ne
  have hβfi' := hβfi.ne
  -- the coefficients on `[0, T]`
  set Sn := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.σ ω s (tripleProcess X Y Z s ω)
    (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P with hSn
  have hSn' : Sn ≠ ∞ := hsol.σ_mem.sq_integrable.ne
  set Zn := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P with hZn
  have hZn' : Zn ≠ ∞ := hsol.Z_mem.sq_integrable.ne
  set Kb := 2 * (2 * rb ^ 2 * ENNReal.ofReal T + 2 * c * Θn) + ENNReal.ofReal T * ∫⁻ ω, βb ω ∂P
    with hKb
  set Kf := 2 * (2 * rf ^ 2 * ENNReal.ofReal T + 2 * c * Θn) + ENNReal.ofReal T * ∫⁻ ω, βf ω ∂P
    with hKf
  have hbT : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.b ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P ≤ Kb := by
    simpa using lintegral_coeff_sq_le hbb hβbm hsol.X_mem hsol.Y_mem hsol.Z_mem le_rfl le_rfl
  have hfT : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖gen.f ω s (tripleProcess X Y Z s ω)
      (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P ≤ Kf := by
    simpa using lintegral_coeff_sq_le hbf hβfm hsol.X_mem hsol.Y_mem hsol.Z_mem le_rfl le_rfl
  -- the second moments of `X`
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
  -- the second moments of `Y`, from one time where `Y` is square integrable
  have hYasm : ∀ s ∈ Set.Icc 0 T, AEStronglyMeasurable (Y s) P := fun s hs =>
    ((hsol.Y_mem.adapted s hs).mono (𝓕.le s)).aestronglyMeasurable
  obtain ⟨s₀, hs₀, hs₀fin⟩ : ∃ s ∈ Set.Icc 0 T, meanSq P (Y s) < ∞ := by
    by_contra hcon
    push Not at hcon
    have hinf : ∫⁻ s in Set.Icc 0 T, meanSq P (Y s) = ∞ := by
      rw [setLIntegral_congr_fun measurableSet_Icc fun s hs => top_le_iff.1 (hcon s hs),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.top_mul]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have := lintegral_meanSq_lt_top hsol.Y_mem
    rw [hinf] at this
    exact lt_irrefl _ this
  set CYi := 2 * ((d : ℝ≥0∞) * Zn) + 2 * (ENNReal.ofReal T * Kf) with hCYi_def
  have hYinc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      meanSq P (fun ω => Y b ω - Y a ω) ≤ CYi := by
    intro a b ha hab hbT
    refine (meanSq_Y_sub_le S hsol ha hab hbT).trans ?_
    rw [hCYi_def]
    gcongr
    · exact lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc ha hbT)
    · linarith
    · exact (lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc ha hbT)).trans hfT
  set CY := 2 * CYi + 2 * meanSq P (Y s₀) with hCY_def
  have hCY' : CY ≠ ∞ := by rw [hCY_def, hCYi_def, hKf]; finiteness
  have hCY : ∀ r ∈ Set.Icc 0 T, meanSq P (Y r) ≤ CY := by
    intro r hr
    have h1 := meanSq_add_le (P := P) (U := fun ω => Y r ω - Y s₀ ω) (V := Y s₀)
      ((hYasm r hr).sub (hYasm s₀ hs₀))
    simp only [sub_add_cancel] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    gcongr
    rcases le_total s₀ r with h | h
    · exact hYinc s₀ r hs₀.1 h hr.2
    · rw [meanSq_sub_comm']
      exact hYinc r s₀ hr.1 h hs₀.2
  -- the triple
  set CΘ := CX + CY + ENNReal.ofReal KZ with hCΘ_def
  have hCΘ' : CΘ ≠ ∞ := by rw [hCΘ_def]; finiteness
  have hΘm := measurable_tripleExt hsol.X_mem.measurable hsol.Y_mem.measurable
    hsol.Z_mem.measurable
  have hΘs : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      ∫⁻ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂P ≤ CΘ := by
    filter_upwards [hKZ, ae_restrict_mem measurableSet_Icc] with s hsK hs
    have hYm : Measurable (Y s) := ((hsol.Y_mem.adapted s hs).mono (𝓕.le s)).measurable
    have hXm : Measurable (X s) := ((hsol.X_mem.adapted s hs).mono (𝓕.le s)).measurable
    have hpt : ∀ ω, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2
        = ‖X s ω‖ₑ ^ 2 + ‖Y s ω‖ₑ ^ 2 + ‖Z s ω‖ₑ ^ 2 := by
      intro ω
      rw [← tripleProcess_eq_tripleExt X Y Z hs ω]
      simp only [tripleProcess, enorm_sq_eq_ofReal, Triple.norm_sq_mk]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    simp_rw [hpt]
    rw [lintegral_add_left (show Measurable fun ω => ‖X s ω‖ₑ ^ 2 + ‖Y s ω‖ₑ ^ 2 from
      (hXm.enorm.pow_const 2).add (hYm.enorm.pow_const 2)),
      lintegral_add_left (hXm.enorm.pow_const 2)]
    exact add_le_add (add_le_add (hCX s hs) (hCY s hs)) hsK
  have hΘI : ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖tripleExt T X Y Z (ω, s)‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal (b - a) * CΘ := fun a b ha hbT =>
    lintegral_Icc_le_of_ae_bound (hΘm.enorm.pow_const 2) hΘs ha hbT
  have hZs : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      ∫⁻ ω, ‖extendByZero T Z s ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal KZ := by
    filter_upwards [hKZ, ae_restrict_mem measurableSet_Icc] with s hsK hs
    simpa [meanSq, extendByZero, Set.indicator_of_mem hs] using hsK
  have hZI : ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal KZ := by
    intro a b ha hbT
    rw [lintegral_Icc_extendByZero Z ha hbT]
    exact lintegral_Icc_le_of_ae_bound (G := fun p => ‖extendByZero T Z p.2 p.1‖ₑ ^ 2)
      (hsol.Z_mem.measurable.enorm.pow_const 2) hZs ha hbT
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
  set Cf := 2 * (2 * rf ^ 2 + 2 * c * CΘ) + ∫⁻ ω, βf ω ∂P with hCf_def
  -- the increments of `X` and `Y`
  set CXi := 2 * ((d : ℝ≥0∞) * Cσ) + 2 * (ENNReal.ofReal T * Cb) with hCXi_def
  set CYr := 2 * ((d : ℝ≥0∞) * ENNReal.ofReal KZ) + 2 * (ENNReal.ofReal T * Cf) with hCYr_def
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
  have hYi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      meanSq P (fun ω => Y b ω - Y a ω) ≤ ENNReal.ofReal (b - a) * CYr := by
    intro a b ha hab hbT
    have hℓ : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal (by linarith)
    calc meanSq P (fun ω => Y b ω - Y a ω)
        ≤ 2 * ((d : ℝ≥0∞) * (ENNReal.ofReal (b - a) * ENNReal.ofReal KZ))
          + 2 * (ENNReal.ofReal (b - a) * (ENNReal.ofReal (b - a) * Cf)) := by
          refine (meanSq_Y_sub_le S hsol ha hab hbT).trans ?_
          gcongr
          · exact hZI a b ha hbT
          · exact hφI gen.f rf βf hβfm hbf a b ha hab hbT
      _ ≤ 2 * ((d : ℝ≥0∞) * (ENNReal.ofReal (b - a) * ENNReal.ofReal KZ))
          + 2 * (ENNReal.ofReal (b - a) * (ENNReal.ofReal T * Cf)) := by gcongr
      _ = _ := by rw [hCYr_def]; ring
  -- the supremum part
  have hτ0 : ∀ N : ℕ, 1 ≤ N → 0 < stepSize T N := fun N hN => stepSize_pos' hT hN
  have hsup : ∀ N : ℕ, 1 ≤ N → regSup P T N X Y ≤ ENNReal.ofReal (stepSize T N) * (CXi + CYr) := by
    intro N hN
    refine iSup_le fun i => iSup₂_le fun t ht => ?_
    have ha : 0 ≤ gridTime T N i := gridTime_nonneg hT.le N i
    have hbT : t ≤ T := (cell_subset hT i ht).2
    have hlen : t - gridTime T N i ≤ stepSize T N := by
      have := gridTime_succ_sub' T N i
      linarith [ht.2]
    have hv : ENNReal.ofReal (t - gridTime T N i) ≤ ENNReal.ofReal (stepSize T N) :=
      ENNReal.ofReal_le_ofReal hlen
    rw [mul_add]
    refine add_le_add ((hXi _ _ ha ht.1 hbT).trans ?_) ((hYi _ _ ha ht.1 hbT).trans ?_)
    · gcongr
    · gcongr
  -- the bound
  set Ctot := CXi + CYr with hCtot_def
  have hCtot' : Ctot ≠ ∞ := by
    rw [hCtot_def, hCXi_def, hCYr_def, hCb_def, hCσ_def, hCf_def]; finiteness
  refine ⟨Ctot.toReal + 4 * max CR 0 + 1, by positivity, 0, fun N hN _ => ?_⟩
  obtain ⟨η, hη, hηsum⟩ := hCR N hN
  have hτ := hτ0 N hN
  have hZpart : ∑ j : Fin N, regZ P 𝓕 T N Z j
      ≤ ENNReal.ofReal (4 * max CR 0 * stepSize T N) := by
    calc ∑ j : Fin N, regZ P 𝓕 T N Z j
        ≤ ∑ j : Fin N, 4 * ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ‖Z t ω - η j ω‖ₑ ^ 2 ∂volume ∂P :=
          Finset.sum_le_sum fun j _ =>
            lintegral_cell_sub_zBar_le hT hN hsol.Z_mem j (hη j).1 (hη j).2
      _ = 4 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
            ‖Z t ω - η j ω‖ₑ ^ 2 ∂volume ∂P := by rw [Finset.mul_sum]
      _ ≤ 4 * ENNReal.ofReal (CR * stepSize T N) := by gcongr
      _ ≤ 4 * ENNReal.ofReal (max CR 0 * stepSize T N) := by
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (4 * max CR 0 * stepSize T N) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
  calc pathRegularity P S.filtration T N X Y Z
      = regSup P T N X Y + ∑ j, regZ P 𝓕 T N Z j := pathRegularity_eq _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal (stepSize T N) * Ctot
        + ENNReal.ofReal (4 * max CR 0 * stepSize T N) := add_le_add (hsup N hN) hZpart
    _ ≤ ENNReal.ofReal (stepSize T N) * ENNReal.ofReal Ctot.toReal
        + ENNReal.ofReal (4 * max CR 0 * stepSize T N) := by
        rw [ENNReal.ofReal_toReal hCtot']
    _ = ENNReal.ofReal (Ctot.toReal * stepSize T N + 4 * max CR 0 * stepSize T N) := by
        rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          mul_comm (stepSize T N)]
    _ ≤ ENNReal.ofReal ((Ctot.toReal + 4 * max CR 0 + 1) * stepSize T N) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

/-- Remark 4.1 (the same number in the journal version), the first-order rate attributed to the
literature, with the cited properties of `Z` as hypotheses: under (H.1) and (H.2), for a solution
`(X, Y, Z)` of (1.1) whose `Z` has bounded second moments and `L²` time regularity at first order,
`R_π(X, Y, Z) = O(τ_N)`. -/
theorem rmkR_rate_of_zRegularity : PaperSpec.rmkR_rate_of_zRegularity := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH ρ hρ X Y Z hsol hZK hZR
  exact rmkR_rate_of_zRegularity_of_lipschitz hT S hH.lipschitz hH.integrable hρ hsol hZK hZR

/-- The hypotheses of `rmkR_rate_of_zRegularity` hold together: on a complete space with a
Brownian setting `S` in dimension one and `T = 1`, (H.1) and (H.2) for `terminalGenerator S 1`,
the solution `(termX S, termY S, termZ)` of (1.1), whose control process `Z = I` is constant, has
bounded second moments and `L²` time regularity at first order. -/
theorem rmkR_rate_of_zRegularity_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      AssumptionH1 P S.filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      TimeRegularity P 1 (terminalGenerator S 1) (fun _ => 0) ∧
      SolvesMVFBSDE S 1 0 (terminalGenerator S 1) (termX S) (termY S) termZ ∧
      PaperSpec.ZSecondMomentBound P 1 termZ ∧
      PaperSpec.ZL2TimeRegularity P S.filtration 1 termZ := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨h1, -, h2, h3, -⟩ := terminal_instance S
  refine ⟨Ω, _, P, _, S, hc, h1, h2, h3, ⟨‖Mat.identity 1‖ ^ 2, ?_⟩, ⟨0, fun N _ => ?_⟩⟩
  · refine ae_of_all _ fun t => ?_
    simp only [meanSq, termZ, lintegral_const, measure_univ, mul_one]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  · refine ⟨fun _ _ => Mat.identity 1, fun _ => ⟨stronglyMeasurable_const, memLp_const _⟩, ?_⟩
    simp [termZ]

end MVFBSDE.Acceptance
