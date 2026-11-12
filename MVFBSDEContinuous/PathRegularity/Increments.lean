/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PathRegularity.Projection
import MVFBSDEContinuous.TimeError.Estimator
import LevyStochCalc.Brownian.ItoCellIsometry

/-!
# The increments of a solution of (1.1)

Bounds on the second moments of the increments `X_b - X_a` and `Y_b - Y_a` of a solution of the
MV-FBSDE (1.1) on `[a, b] ⊆ [0, T]`, from its two integral equations: the Itô isometry on
`(a, b]` for the stochastic integrals, the Cauchy–Schwarz inequality for the time integrals, and
a bound of the coefficients along the solution by the Lipschitz condition of (H.1)(2), the time
modulus of (H.2) and the integrability of (H.1)(3).

* `meanSq_itoIntegral_sub_le`: `𝔼|∫_a^b H dW|² ≤ d 𝔼 ∫_a^b |H|²`.
* `exists_coeff_bound`: `|φ(s, θ, μ)|² ≤ 2 (2 r² + 4L² (|θ|² + 𝒲₂(μ, δ₀)²)) + β` almost surely.
* `smallSup`, `tendsto_smallSup`: the absolute continuity of `𝔼 ∫ G` over short intervals.
* `meanSq_X_sub_le`, `meanSq_Y_sub_le`: the increments of the solution.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.PathReg

open MVFBSDE.ItoStep

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

/-- **The Itô isometry on an interval**, as a bound for the matrix integral:
`𝔼|∫_0^b H dW - ∫_0^a H dW|² ≤ d 𝔼 ∫_a^b |H_s|² ds` for `0 ≤ a ≤ b ≤ T`. -/
theorem meanSq_itoIntegral_sub_le (S : BrownianSetting P d) {T : ℝ} {k : ℕ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbT : b ≤ T) :
    meanSq P (fun ω => S.itoIntegral hH b ω - S.itoIntegral hH a ω)
      ≤ (d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖H s ω‖ₑ ^ 2 ∂volume ∂P := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [meanSq]
  let I : Fin k → Fin d → ℝ → Ω → ℝ := fun i l u =>
    stochasticIntegralBrownian (S.motion.W l) S.filtration (S.isBrownianFiltration l)
      (fun ω s => extendByZero T H s ω (i, l)) (hH.measurable_entry i l)
      (hH.progressive_entry i l) (hH.lintegral_entry_lt_top i l) u
  let r : Fin k → Fin d → Ω → ℝ := fun i l ω => I i l b ω - I i l a ω
  have hR : ∀ ω (i : Fin k), (S.itoIntegral hH b ω - S.itoIntegral hH a ω) i
      = ∑ l, r i l ω := by
    intro ω i
    have hI : ∀ u, S.itoIntegral hH u ω i = ∑ l, I i l u ω := fun u => rfl
    simp only [PiLp.sub_apply, hI, r, Finset.sum_sub_distrib]
  have hpt : ∀ ω, ‖S.itoIntegral hH b ω - S.itoIntegral hH a ω‖ₑ ^ 2
      ≤ (d : ℝ≥0∞) * ∑ i, ∑ l, (‖r i l ω‖₊ : ℝ≥0∞) ^ 2 := by
    intro ω
    rw [enorm_sq_eq_ofReal, EuclideanSpace.norm_sq_eq]
    simp only [hR, Real.norm_eq_abs, sq_abs, sq_nnnorm_eq_ofReal_sq]
    have e : ∑ i, ∑ l, ENNReal.ofReal (r i l ω ^ 2)
        = ENNReal.ofReal (∑ i, ∑ l, r i l ω ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun i _ =>
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => ?_)
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun l => r i l ω)
    simpa using this
  have hIm : ∀ i l u, Measurable (I i l u) := fun i l u =>
    ((stochasticIntegralBrownian_stronglyAdapted _ _ _ _ _ _ _ u).mono
      (S.filtration.le u)).measurable
  have hrm : ∀ i l, Measurable fun ω => (‖r i l ω‖₊ : ℝ≥0∞) ^ 2 := fun i l =>
    ((hIm i l b).sub (hIm i l a)).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hr : ∀ i l, ∫⁻ ω, (‖r i l ω‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Ioc a b, (‖extendByZero T H s ω (i, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
    fun i l => lintegral_sq_stochasticIntegralBrownian_sub (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (i, l))
      (hH.measurable_entry i l) (hH.progressive_entry i l) (hH.lintegral_entry_lt_top i l) ha hlt
  have hFm : ∀ i l, Measurable fun p : Ω × ℝ =>
      (‖extendByZero T H p.2 p.1 (i, l)‖₊ : ℝ≥0∞) ^ 2 := fun i l =>
    ((EuclideanSpace.proj (i, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp
      hH.measurable).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hcell : ∀ ω, ∫⁻ s in Set.Ioc a b,
      ∑ i, ∑ l, (‖extendByZero T H s ω (i, l)‖₊ : ℝ≥0∞) ^ 2
      ≤ ∫⁻ s in Set.Icc a b, ‖H s ω‖ₑ ^ 2 := by
    intro ω
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_))
      (lintegral_mono_set Set.Ioc_subset_Icc_self)
    have hs0 : s ∈ Set.Icc 0 T := ⟨ha.trans hs.1.le, hs.2.trans hbT⟩
    rw [enorm_sq_eq_ofReal, Mat.norm_sq_eq]
    simp only [extendByZero, Set.indicator_of_mem hs0, sq_nnnorm_eq_ofReal_sq]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  calc meanSq P (fun ω => S.itoIntegral hH b ω - S.itoIntegral hH a ω)
      ≤ ∫⁻ ω, (d : ℝ≥0∞) * ∑ i, ∑ l, (‖r i l ω‖₊ : ℝ≥0∞) ^ 2 ∂P := lintegral_mono hpt
    _ = (d : ℝ≥0∞) * ∑ i, ∑ l, ∫⁻ ω, (‖r i l ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
          Finset.measurable_sum _ fun l _ => hrm i l), lintegral_finsetSum _ fun i _ =>
          Finset.measurable_sum _ fun l _ => hrm i l]
        congr 1
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun l _ => hrm i l
    _ = (d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s in Set.Ioc a b,
          ∑ i, ∑ l, (‖extendByZero T H s ω (i, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
        simp_rw [hr]
        exact congrArg _ (lintegral_sum_sum_swap (fun i l p =>
          (‖extendByZero T H p.2 p.1 (i, l)‖₊ : ℝ≥0∞) ^ 2) hFm)
    _ ≤ _ := mul_le_mul_right (lintegral_mono fun ω => hcell ω) _

omit [IsProbabilityMeasure P] in
/-- **The coefficients are bounded along any state.** For a coefficient with time modulus `ρ`
(Assumption (H.2)), Lipschitz constant `L` (Assumption (H.1)(2)) and square-integrable values
at `(0, δ₀)` (Assumption (H.1)(3)), there are `r < ∞` and an integrable `β` with, almost surely,
`|φ(s, θ, μ)|² ≤ 2 (2 r² + 4 L² (|θ|² + 𝒲₂(μ, δ₀)²)) + β` for all `s ∈ [0, T]`, `θ`, `μ ∈ 𝒫₂`. -/
lemma exists_coeff_bound {F : Type*} [NormedAddCommGroup F]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F} {L : ℝ} (hL : 0 ≤ L)
    {ρ : ℝ≥0∞ → ℝ≥0∞} (hρm : Monotone ρ) (hρ0 : ρ 0 = 0) (hρc : ContinuousAt ρ 0)
    {T : ℝ} (hT : 0 < T)
    (hgood : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖φ ω t θ μ - φ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (h0m : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable fun ω => φ ω t 0 (Measure.dirac 0))
    (h0 : ∀ t ∈ Set.Icc 0 T, MemLp (fun ω => φ ω t 0 (Measure.dirac 0)) 2 P) :
    ∃ r : ℝ≥0∞, r < ∞ ∧ ∃ β : Ω → ℝ≥0∞, Measurable β ∧ ∫⁻ ω, β ω ∂P < ∞ ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d, ∀ μ ∈ P2 (Triple n m d),
        ‖φ ω s θ μ‖ₑ ^ 2 ≤ 2 * (2 * r ^ 2 + ENNReal.ofReal (4 * L ^ 2) *
          (‖θ - 0‖ₑ ^ 2 + wasserstein2 μ (Measure.dirac 0) ^ 2)) + β ω := by
  have hlim : Tendsto (fun N : ℕ => ρ (ENNReal.ofReal (stepSize T N))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (stepSize T N)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_stepSize (T := T))
      rw [ENNReal.ofReal_zero] at this
      exact this
    have h2 := hρc.tendsto.comp h1
    rwa [hρ0] at h2
  obtain ⟨N₁, hρN, hN₁⟩ :=
    ((hlim.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)).exists
  set r := ρ (ENNReal.ofReal (stepSize T N₁)) with hr
  have htk : ∀ k : Fin N₁, gridTime T N₁ k ∈ Set.Icc 0 T := fun k =>
    ⟨gridTime_nonneg hT.le N₁ k, gridTime_le_T hT (by omega)⟩
  refine ⟨r, hρN.trans ENNReal.one_lt_top,
    fun ω => 2 * ∑ k : Fin N₁, ‖φ ω (gridTime T N₁ k) 0 (Measure.dirac 0)‖ₑ ^ 2, ?_, ?_, ?_⟩
  · exact (Finset.measurable_sum _ fun k _ => (h0m _ (htk k)).enorm.pow_const 2).const_mul 2
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
      (h0m _ (htk k)).enorm.pow_const 2), lintegral_finsetSum _ fun k _ =>
      (h0m _ (htk k)).enorm.pow_const 2]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.2 fun k _ =>
      meanSq_lt_top_of_memLp (h0 _ (htk k)))
  · filter_upwards [hgood] with ω hω s hs θ μ hμ
    obtain ⟨j, hj⟩ := exists_cell hT hN₁ hs
    have hsj : |s - gridTime T N₁ j| ≤ stepSize T N₁ := by
      rw [abs_of_nonneg (by linarith [hj.1])]
      have := gridTime_succ_sub' T N₁ j
      linarith [hj.2]
    have h1 := coeff_sq_le hL hρm hω.1 hω.2 hs (htk j) hsj θ 0 hμ dirac_zero_mem_P2
    have h2 : ‖φ ω (gridTime T N₁ j) 0 (Measure.dirac 0)‖ₑ ^ 2
        ≤ ∑ k : Fin N₁, ‖φ ω (gridTime T N₁ k) 0 (Measure.dirac 0)‖ₑ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin N₁ =>
        ‖φ ω (gridTime T N₁ k) 0 (Measure.dirac 0)‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ j)
    calc ‖φ ω s θ μ‖ₑ ^ 2
        = ‖(φ ω s θ μ - φ ω (gridTime T N₁ j) 0 (Measure.dirac 0))
            + φ ω (gridTime T N₁ j) 0 (Measure.dirac 0)‖ₑ ^ 2 := by rw [sub_add_cancel]
      _ ≤ 2 * ‖φ ω s θ μ - φ ω (gridTime T N₁ j) 0 (Measure.dirac 0)‖ₑ ^ 2
          + 2 * ‖φ ω (gridTime T N₁ j) 0 (Measure.dirac 0)‖ₑ ^ 2 := enorm_add_sq_le _ _
      _ ≤ _ := by gcongr

/-- **The coefficient along a process.** Under the bound of `exists_coeff_bound`, for a process
`Θ` agreeing on `I ⊆ [0, T]` with a jointly measurable `Θe` and with laws in `𝒫₂` at almost
every time of `I`, almost surely
`∫_I |φ(s, Θ_s, ℙ_{Θ_s})|² ds ≤ 2 ∫_I (2 r² + c (|Θ_s|² + 𝔼|Θ_s|²)) ds + |I| β`. -/
lemma ae_lintegral_coeff_sq_le {F : Type*} [NormedAddCommGroup F]
    {φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F} {r c : ℝ≥0∞} {β : Ω → ℝ≥0∞}
    {T : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d, ∀ μ ∈ P2 (Triple n m d),
      ‖φ ω s θ μ‖ₑ ^ 2 ≤ 2 * (2 * r ^ 2 + c *
        (‖θ - 0‖ₑ ^ 2 + wasserstein2 μ (Measure.dirac 0) ^ 2)) + β ω)
    {I : Set ℝ} (hI : MeasurableSet I) (hIT : I ⊆ Set.Icc 0 T)
    (Θ : ℝ → Ω → Triple n m d) (Θe : Ω × ℝ → Triple n m d) (hΘm : Measurable Θe)
    (hΘe : ∀ s ∈ I, ∀ ω, Θ s ω = Θe (ω, s))
    (hP2 : ∀ᵐ s ∂volume.restrict I, law P (Θ s) ∈ P2 (Triple n m d)) :
    ∀ᵐ ω ∂P, ∫⁻ s in I, ‖φ ω s (Θ s ω) (law P (Θ s))‖ₑ ^ 2
      ≤ 2 * coeffMajorant P I r c Θe (fun _ => 0) ω + volume I * β ω := by
  filter_upwards [hb] with ω hω
  calc ∫⁻ s in I, ‖φ ω s (Θ s ω) (law P (Θ s))‖ₑ ^ 2
      ≤ ∫⁻ s in I, (2 * (2 * r ^ 2 + c * (‖Θe (ω, s) - 0‖ₑ ^ 2
          + ∫⁻ ω', ‖Θe (ω', s) - 0‖ₑ ^ 2 ∂P)) + β ω) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hP2, ae_restrict_mem hI] with s hs hsI
        refine (hω s (hIT hsI) _ _ hs).trans ?_
        have hΘs : Θ s = fun ω' => Θe (ω', s) := funext fun ω' => hΘe s hsI ω'
        have hW := wasserstein2_law_sq_le (P := P) (X₁ := Θ s) (X₂ := fun _ => 0)
          (by rw [hΘs]; exact (hΘm.comp measurable_prodMk_right).aemeasurable)
          aemeasurable_const
        have hlaw0 : law P (fun _ : Ω => (0 : Triple n m d)) = Measure.dirac 0 := by
          simp [law, Measure.map_const]
        rw [hlaw0] at hW
        rw [hΘe s hsI ω]
        gcongr
        refine hW.trans_eq ?_
        unfold meanSq
        rw [hΘs]
    _ = 2 * coeffMajorant P I r c Θe (fun _ => 0) ω + volume I * β ω := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const, Measure.restrict_apply_univ, mul_comm (volume I)]
        rfl

/-- The supremum of `𝔼 ∫_a^b G` over the intervals `[a, b] ⊆ [0, T]` of length at most `r`. -/
def smallSup (P : Measure Ω) (T r : ℝ) (G : Ω × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : 0 ≤ a ∧ b ≤ T ∧ b - a ≤ r),
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, G (ω, s) ∂volume ∂P

omit [IsProbabilityMeasure P] in
lemma le_smallSup {T r : ℝ} (G : Ω × ℝ → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hab : b - a ≤ r) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, G (ω, s) ∂volume ∂P ≤ smallSup P T r G :=
  le_iSup₂_of_le a b (le_iSup_of_le ⟨ha, hb, hab⟩ le_rfl)

/-- **Absolute continuity.** For a jointly measurable `G ≥ 0` with `𝔼 ∫_0^T G < ∞`, the supremum
of `𝔼 ∫_a^b G` over the intervals `[a, b] ⊆ [0, T]` of length at most `τ_N` tends to `0`. -/
lemma tendsto_smallSup {T : ℝ} {G : Ω × ℝ → ℝ≥0∞} (hG : Measurable G)
    (hfin : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, G (ω, s) ∂volume ∂P < ∞) :
    Tendsto (fun N : ℕ => smallSup P T (stepSize T N) G) atTop (𝓝 0) := by
  set μ := volume.restrict (Set.Icc (0 : ℝ) T) with hμ
  set φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ ω, G (ω, s) ∂P with hφ
  have hswap : ∀ I : Set ℝ, ∫⁻ ω, ∫⁻ s in I, G (ω, s) ∂volume ∂P = ∫⁻ s in I, φ s :=
    fun I => lintegral_lintegral_swap (hG.comp measurable_id).aemeasurable
  have hφfin : ∫⁻ s, φ s ∂μ ≠ ∞ := by rw [← hswap]; exact hfin.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_setLIntegral_lt_of_measure_lt hφfin hε.ne'
  have hτ : Tendsto (fun N : ℕ => ENNReal.ofReal (stepSize T N)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_stepSize (T := T))
    rw [ENNReal.ofReal_zero] at this
    exact this
  filter_upwards [hτ.eventually (gt_mem_nhds hδ)] with N hN
  refine iSup₂_le fun a b => iSup_le fun hab => ?_
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := fun x hx => ⟨hab.1.trans hx.1, hx.2.trans hab.2.1⟩
  rw [hswap]
  have hrestr : ∫⁻ s in Set.Icc a b, φ s = ∫⁻ s in Set.Icc a b, φ s ∂μ := by
    rw [hμ, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
  rw [hrestr]
  refine (hδε _ ?_).le
  calc μ (Set.Icc a b) ≤ volume (Set.Icc a b) := Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (b - a) := Real.volume_Icc
    _ ≤ ENNReal.ofReal (stepSize T N) := ENNReal.ofReal_le_ofReal hab.2.2
    _ < δ := hN

omit [IsProbabilityMeasure P] in
/-- **The time integral on an interval.** For `g` almost surely integrable on `[0, T]` and
`[a, b] ⊆ [0, T]`, `𝔼|∫_a^b g|² ≤ (b - a) 𝔼 ∫_a^b |g|²`. -/
lemma meanSq_setIntegral_le {k : ℕ} {T : ℝ} {g : Ω → ℝ → Vec k}
    (hg : ∀ᵐ ω ∂P, IntegrableOn (g ω) (Set.Icc 0 T)) {a b : ℝ} (ha : 0 ≤ a) (hbT : b ≤ T) :
    meanSq P (fun ω => ∫ s in Set.Icc a b, g ω s)
      ≤ ENNReal.ofReal (b - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖g ω s‖ₑ ^ 2 ∂volume ∂P := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := fun x hx => ⟨ha.trans hx.1, hx.2.trans hbT⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hg] with ω hω
  have h := sq_setLIntegral_le (volume.restrict (Set.Icc a b)) (g := fun s => ‖g ω s‖ₑ)
    ((hω.mono_set hsub).aestronglyMeasurable.enorm)
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at h
  exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans h

/-- The integral over `[a, c]` splits at `b ∈ [a, c]`. -/
lemma setIntegral_Icc_split' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Set.Icc a c)) :
    ∫ s in Set.Icc a c, f s = (∫ s in Set.Icc a b, f s) + ∫ s in Set.Icc b c, f s := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hbc, ← intervalIntegral.integral_of_le (hab.trans hbc)]
  refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hf.mono_set (Set.Icc_subset_Icc le_rfl hbc)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc]
    exact hf.mono_set (Set.Icc_subset_Icc hab le_rfl)

variable (S : BrownianSetting P d) {T : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
  {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- **The forward increment.** For a solution of (1.1) and `0 ≤ a ≤ b ≤ T`,
`𝔼|X_b - X_a|² ≤ 2 d 𝔼 ∫_a^b |σ|² + 2 (b - a) 𝔼 ∫_a^b |b|²`, the coefficients along the
solution. -/
theorem meanSq_X_sub_le (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbT : b ≤ T) :
    meanSq P (fun ω => X b ω - X a ω)
      ≤ 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s in Set.Icc a b,
          ‖gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2 ∂volume ∂P)
        + 2 * (ENNReal.ofReal (b - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a b,
          ‖gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2
            ∂volume ∂P) := by
  have haT : a ∈ Set.Icc 0 T := ⟨ha, hab.trans hbT⟩
  have hbT' : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hbT⟩
  have heq : (fun ω => X b ω - X a ω) =ᵐ[P] fun ω =>
      (S.itoIntegral hsol.σ_mem b ω - S.itoIntegral hsol.σ_mem a ω)
        + ∫ s in Set.Icc a b, gen.b ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s)) := by
    filter_upwards [hsol.forward b hbT', hsol.forward a haT, hsol.b_integrable] with ω h1 h2 h3
    rw [h1, h2, setIntegral_Icc_split' ha hab (h3.mono_set (Set.Icc_subset_Icc le_rfl hbT))]
    abel
  rw [meanSq_congr_ae heq]
  refine (meanSq_add_le (((measurable_itoIntegral S hsol.σ_mem b).sub
    (measurable_itoIntegral S hsol.σ_mem a)).aestronglyMeasurable)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_right (meanSq_itoIntegral_sub_le S hsol.σ_mem ha hab hbT) _
  · exact mul_le_mul_right (meanSq_setIntegral_le (g := fun ω s => gen.b ω s
      (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) hsol.b_integrable ha hbT) _

/-- **The backward increment.** For a solution of (1.1) and `0 ≤ a ≤ b ≤ T`,
`𝔼|Y_b - Y_a|² ≤ 2 d 𝔼 ∫_a^b |Z|² + 2 (b - a) 𝔼 ∫_a^b |f|²`, the driver along the solution. -/
theorem meanSq_Y_sub_le (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbT : b ≤ T) :
    meanSq P (fun ω => Y b ω - Y a ω)
      ≤ 2 * ((d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖Z s ω‖ₑ ^ 2 ∂volume ∂P)
        + 2 * (ENNReal.ofReal (b - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a b,
          ‖gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))‖ₑ ^ 2
            ∂volume ∂P) := by
  have haT : a ∈ Set.Icc 0 T := ⟨ha, hab.trans hbT⟩
  have hbT' : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hbT⟩
  have heq : (fun ω => Y b ω - Y a ω) =ᵐ[P] fun ω =>
      (S.itoIntegral hsol.Z_mem b ω - S.itoIntegral hsol.Z_mem a ω)
        + -∫ s in Set.Icc a b, gen.f ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s)) := by
    filter_upwards [hsol.backward b hbT', hsol.backward a haT, hsol.f_integrable] with ω h1 h2 h3
    rw [h1, h2, setIntegral_Icc_split' hab hbT (h3.mono_set (Set.Icc_subset_Icc ha le_rfl))]
    abel
  rw [meanSq_congr_ae heq]
  refine (meanSq_add_le (((measurable_itoIntegral S hsol.Z_mem b).sub
    (measurable_itoIntegral S hsol.Z_mem a)).aestronglyMeasurable)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_right (meanSq_itoIntegral_sub_le S hsol.Z_mem ha hab hbT) _
  · have hneg : meanSq P (fun ω => -∫ s in Set.Icc a b, gen.f ω s (tripleProcess X Y Z s ω)
        (law P (tripleProcess X Y Z s)))
        = meanSq P (fun ω => ∫ s in Set.Icc a b, gen.f ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s))) := by simp [meanSq]
    rw [hneg]
    exact mul_le_mul_right (meanSq_setIntegral_le (g := fun ω s => gen.f ω s
      (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) hsol.f_integrable ha hbT) _

end MVFBSDE.PathReg
