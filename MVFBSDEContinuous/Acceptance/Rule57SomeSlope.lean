/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57SomeBridge
import MVFBSDEContinuous.Acceptance.Rule57Common
import MVFBSDEContinuous.Examples5.LQStrong
import MVFBSDEContinuous.Examples5.LQPole

/-!
# The correlation of the strong error with the events `{W_τ ∈ I}`

For a solution `(X, Y, Z)` of the linear MV-FBSDE (5.1) of Section 5.1 (arXiv v3) and
`R_r = X_r - x_0 - σ W_r`, for every small `τ > 0` there are numbers `d`, `κ`, `κ ≠ 0`, with
`𝔼[R_τ; W_τ ∈ I] = d ℙ(W_τ ∈ I) + κ 𝔼[W_τ; W_τ ∈ I]` for every Borel set `I`; moreover
`η_τ ≠ 0`.

* `volterra_eq_zero`, `volterra_pos`: a bounded solution of `H(r) = c ∫_0^r η H` vanishes, and
  a solution of `F(r) = c ∫_0^r η (F + σ v/τ) dv` has `F(v) + σ v/τ > 0` on `(0, τ]`, when
  `|c| sup|η| τ` is small.
* `lqEta_sign`: where `η` has no pole, it has a strict sign on some `(0, τ₁]`.
* `lq_slope`: the decomposition, from the forward equation, the decoupling `Y = η X + ξ`,
  Fubini and the bridge identity `bridge_integral`.
* `lq_slope_two_cells`: for two sets on either side of a point `b`, both charged by `W_τ`, the
  two values `d ℙ + κ 𝔼[W_τ; ·]` are not both zero.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

/-! ### Linear Volterra equations -/

lemma abs_integral_Ioc_le {w : ℝ → ℝ} {r m : ℝ} (hr : 0 ≤ r)
    (hm : ∀ v ∈ Ioc 0 r, |w v| ≤ m) : |∫ v in Ioc 0 r, w v| ≤ m * r := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 r)
    measure_Ioc_lt_top (fun v hv => (Real.norm_eq_abs _).le.trans (hm v hv))
  rw [Real.norm_eq_abs] at h
  simpa [Real.volume_real_Ioc_of_le hr] using h

lemma abs_le_of_integral {τ c : ℝ} {w G : ℝ → ℝ} (hw : IntegrableOn w (Ioc 0 τ))
    (hG : ∀ r ∈ Icc 0 τ, G r = c * ∫ v in Ioc 0 r, w v) :
    ∀ r ∈ Icc 0 τ, |G r| ≤ |c| * ∫ v in Ioc 0 τ, |w v| := by
  intro r hr
  rw [hG r hr, abs_mul]
  gcongr
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_mono_set hw.abs (ae_of_all _ fun _ => abs_nonneg _)
    (Ioc_subset_Ioc_right hr.2).eventuallyLE

/-- A bounded solution of `H(r) = c ∫_0^r w`, `w = η H` on `[0, τ]`, vanishes on `[0, τ]` when
`|c| sup|η| τ < 1`. -/
lemma volterra_eq_zero {τ c Hη : ℝ} (hτ : 0 < τ) {η H w : ℝ → ℝ}
    (hη : ∀ v ∈ Icc 0 τ, |η v| ≤ Hη) (hk : |c| * Hη * τ < 1) (hw : IntegrableOn w (Ioc 0 τ))
    (hH : ∀ r ∈ Icc 0 τ, H r = c * ∫ v in Ioc 0 r, w v)
    (hwH : ∀ v ∈ Icc 0 τ, w v = η v * H v) : ∀ r ∈ Icc 0 τ, H r = 0 := by
  have hHη : 0 ≤ Hη := (abs_nonneg _).trans (hη 0 ⟨le_rfl, hτ.le⟩)
  set B := |c| * ∫ v in Ioc 0 τ, |w v|
  have hB := abs_le_of_integral hw hH
  set k := |c| * Hη * τ
  have hk0 : 0 ≤ k := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hτ.le⟩)
  have hn : ∀ n : ℕ, ∀ r ∈ Icc 0 τ, |H r| ≤ B * k ^ n := by
    intro n
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      intro r hr
      rw [hH r hr, abs_mul]
      have h1 : |∫ v in Ioc 0 r, w v| ≤ (Hη * (B * k ^ n)) * r := by
        refine abs_integral_Ioc_le hr.1 fun v hv => ?_
        have hv' : v ∈ Icc 0 τ := ⟨hv.1.le, hv.2.trans hr.2⟩
        rw [hwH v hv', abs_mul]
        exact mul_le_mul (hη v hv') (ih v hv') (abs_nonneg _) hHη
      calc |c| * |∫ v in Ioc 0 r, w v| ≤ |c| * ((Hη * (B * k ^ n)) * τ) := by
            gcongr
            exact h1.trans (by gcongr; exact hr.2)
        _ = B * k ^ (n + 1) := by simp only [k]; ring
  intro r hr
  have ht : Filter.Tendsto (fun n : ℕ => B * k ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk).const_mul B
  have : |H r| ≤ 0 := ge_of_tendsto' ht fun n => hn n r hr
  exact abs_nonpos_iff.1 this

/-- A solution of `F(r) = c ∫_0^r w`, `w(v) = η_v (F(v) + σ v/τ)` on `[0, τ]`, has
`F(v) + σ v/τ > 0` on `(0, τ]` when `|c| sup|η| τ ≤ 1/4`. -/
lemma volterra_pos {τ c Hη s : ℝ} (hτ : 0 < τ) (hs : 0 < s) {η F w : ℝ → ℝ}
    (hη : ∀ v ∈ Icc 0 τ, |η v| ≤ Hη) (hk : |c| * Hη * τ ≤ 1 / 4)
    (hw : IntegrableOn w (Ioc 0 τ)) (hF : ∀ r ∈ Icc 0 τ, F r = c * ∫ v in Ioc 0 r, w v)
    (hwF : ∀ v ∈ Icc 0 τ, w v = η v * (F v + s * v / τ)) :
    ∀ v ∈ Ioc 0 τ, 0 < F v + s * v / τ := by
  have hHη : 0 ≤ Hη := (abs_nonneg _).trans (hη 0 ⟨le_rfl, hτ.le⟩)
  set B := |c| * ∫ v in Ioc 0 τ, |w v|
  have hB := abs_le_of_integral hw hF
  set k := |c| * Hη * τ
  have hk0 : 0 ≤ k := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hτ.le⟩)
  have hsv : ∀ v ∈ Icc 0 τ, |s * v / τ| ≤ s := fun v hv => by
    rw [abs_of_nonneg (by have := hv.1; positivity), div_le_iff₀ hτ]
    exact mul_le_mul_of_nonneg_left hv.2 hs.le
  have hstep : ∀ M, 0 ≤ M → (∀ v ∈ Icc 0 τ, |F v| ≤ M) →
      ∀ r ∈ Icc 0 τ, |F r| ≤ |c| * Hη * (M + s) * r := by
    intro M hM hFM r hr
    rw [hF r hr, abs_mul]
    have h1 : |∫ v in Ioc 0 r, w v| ≤ (Hη * (M + s)) * r := by
      refine abs_integral_Ioc_le hr.1 fun v hv => ?_
      have hv' : v ∈ Icc 0 τ := ⟨hv.1.le, hv.2.trans hr.2⟩
      rw [hwF v hv', abs_mul]
      exact mul_le_mul (hη v hv') ((abs_add_le _ _).trans (add_le_add (hFM v hv') (hsv v hv')))
        (abs_nonneg _) hHη
    calc |c| * |∫ v in Ioc 0 r, w v| ≤ |c| * ((Hη * (M + s)) * r) := by gcongr
      _ = _ := by ring
  have hn : ∀ n : ℕ, ∀ r ∈ Icc 0 τ, |F r| ≤ B * k ^ n + s / 3 := by
    intro n
    induction n with
    | zero => intro r hr; have := hB r hr; simp only [pow_zero, mul_one]; linarith
    | succ n ih =>
      intro r hr
      have h := hstep _ (by positivity) ih r hr
      have hr' : |c| * Hη * (B * k ^ n + s / 3 + s) * r
          ≤ |c| * Hη * (B * k ^ n + s / 3 + s) * τ := by
        gcongr; exact hr.2
      have e : |c| * Hη * (B * k ^ n + s / 3 + s) * τ = k * (B * k ^ n) + k * (4 * s / 3) := by
        simp only [k]; ring
      have h2 : k * (4 * s / 3) ≤ s / 3 := by nlinarith
      calc |F r| ≤ k * (B * k ^ n) + k * (4 * s / 3) := h.trans (hr'.trans e.le)
        _ ≤ B * k ^ (n + 1) + s / 3 := by rw [pow_succ]; nlinarith
  have hlim : ∀ r ∈ Icc 0 τ, |F r| ≤ s / 3 := by
    intro r hr
    have ht : Filter.Tendsto (fun n : ℕ => B * k ^ n + s / 3) Filter.atTop (nhds (s / 3)) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hk0 (by linarith)).const_mul
        B).add_const (s / 3)
    exact ge_of_tendsto' ht fun n => hn n r hr
  intro v hv
  have hv' : v ∈ Icc 0 τ := ⟨hv.1.le, hv.2⟩
  have h := hstep (s / 3) (by positivity) hlim v hv'
  have hcH : |c| * Hη ≤ 1 / (4 * τ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3 : |c| * Hη * (s / 3 + s) * v ≤ 1 / (4 * τ) * (s / 3 + s) * v := by
    gcongr; exact hv.1.le
  have h4 : 1 / (4 * τ) * (s / 3 + s) * v = s * v / τ / 3 := by field_simp; ring
  have h5 : 0 < s * v / τ := by have := hv.1; positivity
  have := neg_abs_le (F v)
  linarith

/-! ### The sign of `η` -/

lemma lqEta_continuousOn {cα cx cg T : ℝ} (hden : ∀ t ∈ Icc 0 T, 0 < lqEtaDen cα cx cg T t) :
    ContinuousOn (lqEta cα cx cg T) (Icc 0 T) := by
  have e : lqEta cα cx cg T = fun t => cα * √(cx / cα) * ((cα * √(cx / cα) + cg)
      * Real.exp (2 * √(cx / cα) * (T - t)) - (cα * √(cx / cα) - cg))
      / lqEtaDen cα cx cg T t := by
    funext t; rw [lqEta_eq_div]; rfl
  rw [e]
  refine ContinuousOn.div (by fun_prop) (by unfold lqEtaDen; fun_prop) fun t ht => (hden t ht).ne'

/-- Where `η` has no pole on `[0, T]`, it has a strict sign on some `(0, τ₁]`, `τ₁ ≤ T`. -/
lemma lqEta_sign {cα cx cg T : ℝ} (hcα : 0 < cα) (hcx : 0 < cx) (hT : 0 < T)
    (hden : ∀ t ∈ Icc 0 T, 0 < lqEtaDen cα cx cg T t) :
    ∃ τ₁, 0 < τ₁ ∧ τ₁ ≤ T ∧ ((∀ t ∈ Ioc 0 τ₁, 0 < lqEta cα cx cg T t) ∨
      (∀ t ∈ Ioc 0 τ₁, lqEta cα cx cg T t < 0)) := by
  set r := √(cx / cα)
  set a := cα * r
  have ha : 0 < a := mul_pos hcα (Real.sqrt_pos.2 (div_pos hcx hcα))
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hcx hcα)
  set E : ℝ → ℝ := fun t => Real.exp (2 * r * (T - t))
  set n : ℝ → ℝ := fun t => (a + cg) * E t - (a - cg)
  have heta : ∀ t ∈ Icc 0 T, lqEta cα cx cg T t = a * n t / lqEtaDen cα cx cg T t := by
    intro t _; rw [lqEta_eq_div]; rfl
  have hsgn : ∀ t ∈ Icc 0 T, (0 < n t → 0 < lqEta cα cx cg T t) ∧
      (n t < 0 → lqEta cα cx cg T t < 0) := fun t ht => by
    rw [heta t ht]
    exact ⟨fun h => div_pos (mul_pos ha h) (hden t ht),
      fun h => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha h) (hden t ht)⟩
  have hn : Continuous n := by simp only [n, E]; fun_prop
  -- a strict sign of `n` on `(0, τ₁]` gives the claim
  suffices H : ∃ τ₁, 0 < τ₁ ∧ τ₁ ≤ T ∧ ((∀ t ∈ Ioc 0 τ₁, 0 < n t) ∨ (∀ t ∈ Ioc 0 τ₁, n t < 0)) by
    obtain ⟨τ₁, h1, h2, h3 | h3⟩ := H
    · exact ⟨τ₁, h1, h2, Or.inl fun t ht => (hsgn t ⟨ht.1.le, ht.2.trans h2⟩).1 (h3 t ht)⟩
    · exact ⟨τ₁, h1, h2, Or.inr fun t ht => (hsgn t ⟨ht.1.le, ht.2.trans h2⟩).2 (h3 t ht)⟩
  rcases lt_trichotomy (n 0) 0 with h0 | h0 | h0
  · obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1
      ((hn.tendsto 0).eventually (gt_mem_nhds h0))
    refine ⟨min (δ / 2) T, by positivity, min_le_right _ _, Or.inr fun t ht => hδn ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2.trans (min_le_left _ _)]
  · have hag : a + cg ≠ 0 := by
      intro hag
      simp only [n, hag, zero_mul, zero_sub] at h0
      have : cg = -a := by linarith
      rw [this] at h0; linarith
    have hE : ∀ t, 0 < t → E t < E 0 := fun t ht =>
      Real.exp_lt_exp.2 (by nlinarith)
    have hnt : ∀ t, n t = (a + cg) * (E t - E 0) := fun t => by
      have : (a - cg) = (a + cg) * E 0 := by simp only [n] at h0; linarith
      simp only [n]; rw [this]; ring
    rcases lt_or_gt_of_ne hag with hag | hag
    · exact ⟨T, hT, le_rfl, Or.inl fun t ht => by
        rw [hnt]; exact mul_pos_of_neg_of_neg hag (by linarith [hE t ht.1])⟩
    · exact ⟨T, hT, le_rfl, Or.inr fun t ht => by
        rw [hnt]; exact mul_neg_of_pos_of_neg hag (by linarith [hE t ht.1])⟩
  · obtain ⟨δ, hδ, hδn⟩ := Metric.eventually_nhds_iff.1
      ((hn.tendsto 0).eventually (lt_mem_nhds h0))
    refine ⟨min (δ / 2) T, by positivity, min_le_right _ _, Or.inl fun t ht => hδn ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2.trans (min_le_left _ _)]

/-! ### The decomposition -/

section Slope

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (S : BrownianSetting P 1) {x0 T cα s cx h cg : ℝ} {X Y : ℝ → Ω → Vec 1}
  {Z : ℝ → Ω → Mat 1 1}

/-- The indicator `ω ↦ 𝟙_I(W_τ(ω))`. -/
def indW (I : Set ℝ) (τ : ℝ) (ω : Ω) : ℝ := I.indicator (fun _ => (1 : ℝ)) ((S.motion.W 0).W τ ω)

lemma measurable_indW {I : Set ℝ} (hI : MeasurableSet I) (τ : ℝ) : Measurable (indW S I τ) :=
  (measurable_const.indicator hI).comp ((S.motion.W 0).measurable_eval τ)

lemma abs_indW_le (I : Set ℝ) (τ : ℝ) (ω : Ω) : |indW S I τ ω| ≤ 1 := by
  unfold indW
  by_cases hx : (S.motion.W 0).W τ ω ∈ I
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

lemma indW_univ (τ : ℝ) (ω : Ω) : indW S Set.univ τ ω = 1 := by simp [indW]

lemma integrable_ext1_Ioc (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {r : ℝ} (hr : r ≤ T) :
    Integrable (ext1 T Y) (P.prod (volume.restrict (Ioc 0 r))) := by
  have hm := measurable_ext1 hsol.Y_mem
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖ext1 T Y p‖ₑ ∂(P.prod (volume.restrict (Ioc 0 r))) < ∞
  calc ∫⁻ p, ‖ext1 T Y p‖ₑ ∂(P.prod (volume.restrict (Ioc 0 r)))
      ≤ ∫⁻ p, (1 + ‖ext1 T Y p‖ₑ ^ 2) ∂(P.prod (volume.restrict (Ioc 0 r))) :=
        lintegral_mono fun p => ennreal_le_one_add_sq _
    _ = (P.prod (volume.restrict (Ioc 0 r))) Set.univ
          + ∫⁻ ω, ∫⁻ v in Ioc 0 r, ‖ext1 T Y (ω, v)‖ₑ ^ 2 ∂volume ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable]
    _ ≤ (P.prod (volume.restrict (Ioc 0 r))) Set.univ + lqQY P T Y := by
        unfold lqQY
        gcongr with ω
        intro v hv
        exact ⟨hv.1.le, hv.2.trans hr⟩
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨?_, lqQY_lt_top hsol.Y_mem⟩
        rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
          Measure.restrict_apply_univ]
        exact measure_Ioc_lt_top

lemma memLp_X (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {r : ℝ} (hr : r ∈ Icc 0 T) : MemLp (fun ω => X r ω 0) 2 P :=
  MVFBSDE.memLp_of_meanSq_lt_top (measurable_coord_of_inM2' hsol.X_mem hr).aestronglyMeasurable
    ((lq_meanSq_X_le S hsol hr).trans_lt (lqBX_lt_top hsol.Y_mem))

/-- `𝔼[φ R_r] = -(1/c_α) ∫_0^r 𝔼[φ Y_v] dv` for a bounded measurable `φ`, `R_r = X_r - x_0 - σ W_r`,
and the integrand is integrable. -/
lemma integral_mul_R (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {φ : Ω → ℝ} (hφ : Measurable φ) (hφ1 : ∀ ω, |φ ω| ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 T) :
    IntegrableOn (fun v => ∫ ω, φ ω * ext1 T Y (ω, v) ∂P) (Ioc 0 r) ∧
    ∫ ω, φ ω * (X r ω 0 - x0 - s * (S.motion.W 0).W r ω) ∂P
      = -(1 / cα) * ∫ v in Ioc 0 r, ∫ ω, φ ω * ext1 T Y (ω, v) ∂P := by
  have hI : Integrable (fun p : Ω × ℝ => φ p.1 * ext1 T Y p)
      (P.prod (volume.restrict (Ioc 0 r))) :=
    (integrable_ext1_Ioc S hsol hr.2).bdd_mul (hφ.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hφ1 _)
  refine ⟨hI.integral_prod_right, ?_⟩
  have e1 : (fun ω => φ ω * (X r ω 0 - x0 - s * (S.motion.W 0).W r ω)) =ᵐ[P]
      fun ω => -(1 / cα) * ∫ v in Ioc 0 r, φ ω * ext1 T Y (ω, v) := by
    filter_upwards [lq_forward_coord S hsol hr, contW_ae_eq S r] with ω h1 h2
    rw [h1, h2, integral_const_mul]
    ring
  rw [integral_congr_ae e1, integral_const_mul]
  congr 1
  exact integral_integral_swap (f := fun ω v => φ ω * ext1 T Y (ω, v)) hI

/-- `𝔼[φ Y_v] = η_v 𝔼[φ X_v] + ξ_v 𝔼[φ]` on `[0, T]`, from the decoupling field. -/
lemma integral_mul_Y (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hh : 0 < h)
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {φ : Ω → ℝ} (hφ : Measurable φ) (hφ1 : ∀ ω, |φ ω| ≤ 1) {v : ℝ} (hv : v ∈ Icc 0 T) :
    ∫ ω, φ ω * ext1 T Y (ω, v) ∂P
      = lqEta cα cx cg T v * ∫ ω, φ ω * X v ω 0 ∂P
        + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) v * ∫ ω, φ ω ∂P := by
  have hY := lq_decouple x0 T cα s cx h cg hx0 hT hcα hs hcx hh Ω P S X Y Z hsol v hv
  have hX1 : Integrable (fun ω => φ ω * X v ω 0) P :=
    ((memLp_X S hsol hv).integrable one_le_two).bdd_mul hφ.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφ1 ω)
  have hφi : Integrable φ P :=
    (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφ1 ω)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hX1.const_mul _)
    (hφi.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hY] with ω hω
  rw [ext1_of_mem hv, hω]
  ring

lemma integral_W_eq_zero (t : ℝ) (ht : 0 < t) : ∫ ω, (S.motion.W 0).W t ω ∂P = 0 := by
  rw [show ∫ ω, (S.motion.W 0).W t ω ∂P = ∫ x, x ∂(P.map ((S.motion.W 0).W t)) from
    (integral_map ((S.motion.W 0).measurable_eval t).aemeasurable aestronglyMeasurable_id).symm,
    map_W_eq_gaussianReal _ ht]
  exact integral_id_gaussianReal

lemma integral_indW_Ici_pos (t : ℝ) (ht : 0 < t) :
    0 < ∫ ω, indW S (Ici 0) t ω * (S.motion.W 0).W t ω ∂P := by
  have hm := (S.motion.W 0).measurable_eval t
  have e : ∀ ω, indW S (Ici 0) t ω * (S.motion.W 0).W t ω
      = (Ici (0 : ℝ)).indicator (fun x => x) ((S.motion.W 0).W t ω) := fun ω => by
    unfold indW
    by_cases hx : (S.motion.W 0).W t ω ∈ Ici (0 : ℝ)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  simp only [e]
  rw [show ∫ ω, (Ici (0 : ℝ)).indicator (fun x => x) ((S.motion.W 0).W t ω) ∂P
      = ∫ x, (Ici (0 : ℝ)).indicator (fun x => x) x ∂(P.map ((S.motion.W 0).W t)) from
    (integral_map hm.aemeasurable (measurable_id.indicator measurableSet_Ici).aestronglyMeasurable
      ).symm, map_W_eq_gaussianReal _ ht]
  exact integral_indicator_Ici_id_pos (v := ⟨t, ht.le⟩)
    (fun h => ht.ne' (congrArg NNReal.toReal h :)) 0

/-- The decomposition `𝔼[R_τ; W_τ ∈ I] = d ℙ(W_τ ∈ I) + κ 𝔼[W_τ; W_τ ∈ I]`, `κ ≠ 0`, for every
small `τ > 0`, where `R_τ = X_τ - x_0 - σ W_τ`; also `η_τ ≠ 0`. -/
theorem lq_slope (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hh : 0 < h) (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z) :
    ∃ τ₀, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → lqEta cα cx cg T τ ≠ 0 ∧ ∃ d κ : ℝ, κ ≠ 0 ∧
      ∀ I : Set ℝ, MeasurableSet I →
        ∫ ω, indW S I τ ω * (X τ ω 0 - x0 - s * (S.motion.W 0).W τ ω) ∂P
          = d * ∫ ω, indW S I τ ω ∂P + κ * ∫ ω, indW S I τ ω * (S.motion.W 0).W τ ω ∂P := by
  have hc : 0 < cα * √(cx / cα) * Real.cosh (√(cx / cα) * T)
      + cg * Real.sinh (√(cx / cα) * T) := by
    by_contra hc
    exact lq_not_solves_of_pole hT hcα hs hcx hc hsol
  have hden : ∀ t ∈ Icc 0 T, 0 < lqEtaDen cα cx cg T t := fun t ht => lqEtaDen_pos_of hcα hcx hc ht
  obtain ⟨Hη, hHη⟩ := isCompact_Icc.exists_bound_of_continuousOn (lqEta_continuousOn hden)
  obtain ⟨τ₁, hτ₁, hτ₁T, hsign⟩ := lqEta_sign hcα hcx hT hden
  set η := lqEta cα cx cg T
  set ξ := lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P)
  set W := S.motion.W 0
  refine ⟨min τ₁ (cα / (4 * (|Hη| + 1))), lt_min hτ₁ (by positivity), fun τ hτ hτ0 => ?_⟩
  have hττ₁ : τ ≤ τ₁ := hτ0.trans (min_le_left _ _)
  have hτT : τ ≤ T := hττ₁.trans hτ₁T
  have hτk : τ ≤ cα / (4 * (|Hη| + 1)) := hτ0.trans (min_le_right _ _)
  have hηsign : (∀ t ∈ Ioc 0 τ, 0 < η t) ∨ (∀ t ∈ Ioc 0 τ, η t < 0) := by
    rcases hsign with h1 | h1
    · exact Or.inl fun t ht => h1 t ⟨ht.1, ht.2.trans hττ₁⟩
    · exact Or.inr fun t ht => h1 t ⟨ht.1, ht.2.trans hττ₁⟩
  refine ⟨by
    rcases hηsign with h1 | h1
    · exact (h1 τ ⟨hτ, le_rfl⟩).ne'
    · exact (h1 τ ⟨hτ, le_rfl⟩).ne, ?_⟩
  have hsub : ∀ {v}, v ∈ Icc 0 τ → v ∈ Icc 0 T := fun hv => ⟨hv.1, hv.2.trans hτT⟩
  have hηb : ∀ v ∈ Icc 0 τ, |η v| ≤ |Hη| + 1 := fun v hv => by
    have := hHη v (hsub hv); rw [Real.norm_eq_abs] at this; linarith [le_abs_self Hη]
  set c : ℝ := -(1 / cα)
  have hk : |c| * (|Hη| + 1) * τ ≤ 1 / 4 := by
    have hc' : |c| = 1 / cα := by simp only [c, abs_neg, abs_div, abs_one, abs_of_pos hcα]
    rw [hc']
    calc 1 / cα * (|Hη| + 1) * τ ≤ 1 / cα * (|Hη| + 1) * (cα / (4 * (|Hη| + 1))) := by gcongr
      _ = 1 / 4 := by field_simp
  -- the quantities attached to a Borel set `I`
  let φ : Set ℝ → Ω → ℝ := fun I => indW S I τ
  let g : Set ℝ → ℝ → ℝ := fun I r => ∫ ω, φ I ω * (X r ω 0 - x0 - s * W.W r ω) ∂P
  let y : Set ℝ → ℝ → ℝ := fun I v => ∫ ω, φ I ω * ext1 T Y (ω, v) ∂P
  let p : Set ℝ → ℝ := fun I => ∫ ω, φ I ω ∂P
  let q : Set ℝ → ℝ := fun I => ∫ ω, φ I ω * W.W τ ω ∂P
  have hR : ∀ I, MeasurableSet I → IntegrableOn (y I) (Ioc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, g I r = c * ∫ v in Ioc 0 r, y I v := fun I hI =>
    ⟨(integral_mul_R S hsol (measurable_indW S hI τ) (abs_indW_le S I τ) ⟨hτ.le, hτT⟩).1,
      fun r hr => (integral_mul_R S hsol (measurable_indW S hI τ) (abs_indW_le S I τ)
        (hsub hr)).2⟩
  have hWm : ∀ v, MemLp (W.W v) 2 P :=
    fun v => LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2 W v
  have hy : ∀ I, MeasurableSet I → ∀ v ∈ Icc 0 τ,
      y I v = η v * (g I v + x0 * p I + s * (v / τ) * q I) + ξ v * p I := by
    intro I hI v hv
    have hφ := measurable_indW S hI τ
    have hφ1 := abs_indW_le S I τ
    have h1 := integral_mul_Y S hx0 hT hcα hs hcx hh hsol hφ hφ1 (hsub hv)
    have hφi : Integrable (φ I) P :=
      (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφ1 ω)
    have hbd : ∀ {F : Ω → ℝ}, MemLp F 2 P → Integrable (fun ω => φ I ω * F ω) P := fun hF =>
      (hF.integrable one_le_two).bdd_mul hφ.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφ1 ω)
    have hXv := hbd (memLp_X S hsol (hsub hv))
    have hWv := hbd (hWm v)
    have hbr := bridge_integral W hv.1 hv.2 (g := I.indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hI) (C := 1) (fun x => by
        by_cases hx : x ∈ I
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx])
    have hWφ : ∫ ω, φ I ω * W.W v ω ∂P = v / τ * q I := by
      have e1 : ∫ ω, φ I ω * W.W v ω ∂P
          = ∫ ω, W.W v ω * (I.indicator fun _ => (1 : ℝ)) (W.W τ ω) ∂P := by
        congr 1; funext ω; simp only [φ, indW, W]; ring
      have e2 : q I = ∫ ω, W.W τ ω * (I.indicator fun _ => (1 : ℝ)) (W.W τ ω) ∂P := by
        simp only [q, φ, indW, W]; congr 1; funext ω; ring
      rw [e1, e2, div_mul_eq_mul_div, eq_div_iff hτ.ne']
      linarith
    have hg : g I v = ∫ ω, φ I ω * X v ω 0 ∂P - x0 * p I - s * ∫ ω, φ I ω * W.W v ω ∂P := by
      simp only [g, p]
      have e : (fun ω => φ I ω * (X v ω 0 - x0 - s * W.W v ω)) = fun ω =>
          (φ I ω * X v ω 0 - x0 * φ I ω) - s * (φ I ω * W.W v ω) := by funext ω; ring
      have h1 : Integrable (fun ω => φ I ω * X v ω 0 - x0 * φ I ω) P := hXv.sub (hφi.const_mul _)
      have h2 : Integrable (fun ω => s * (φ I ω * W.W v ω)) P := hWv.const_mul _
      have h3 : Integrable (fun ω => x0 * φ I ω) P := hφi.const_mul _
      rw [e, integral_sub h1 h2, integral_sub hXv h3, integral_const_mul, integral_const_mul]
    simp only [y]
    rw [h1, hWφ] at *
    rw [hg]
    ring
  have hp_univ : p Set.univ = 1 := by simp [p, φ, indW_univ]
  have hq_univ : q Set.univ = 0 := by
    simp only [q, φ, indW_univ, one_mul]; exact integral_W_eq_zero S τ hτ
  -- `G_I = g_I - p_I g_Ω` solves the Volterra equation with forcing `σ v q_I / τ`
  let G : Set ℝ → ℝ → ℝ := fun I r => g I r - p I * g Set.univ r
  let w : Set ℝ → ℝ → ℝ := fun I v => y I v - p I * y Set.univ v
  have hG : ∀ I, MeasurableSet I → IntegrableOn (w I) (Ioc 0 τ) ∧
      (∀ r ∈ Icc 0 τ, G I r = c * ∫ v in Ioc 0 r, w I v) ∧
      ∀ v ∈ Icc 0 τ, w I v = η v * (G I v + s * v * q I / τ) := by
    intro I hI
    obtain ⟨hyI, hgI⟩ := hR I hI
    obtain ⟨hyU, hgU⟩ := hR Set.univ MeasurableSet.univ
    refine ⟨hyI.sub (hyU.const_mul _), fun r hr => ?_, fun v hv => ?_⟩
    · have hsr : Ioc 0 r ⊆ Ioc 0 τ := Ioc_subset_Ioc_right hr.2
      simp only [G, w]
      rw [hgI r hr, hgU r hr, integral_sub (hyI.mono_set hsr) ((hyU.mono_set hsr).const_mul _),
        integral_const_mul]
      ring
    · simp only [G, w]
      rw [hy I hI v hv, hy Set.univ MeasurableSet.univ v hv, hp_univ, hq_univ]
      field_simp
      ring
  -- the normalised solution `F` for `I₀ = [0, ∞)`
  have hq0 : 0 < q (Ici 0) := integral_indW_Ici_pos S τ hτ
  obtain ⟨hw0, hG0, hwG0⟩ := hG (Ici 0) measurableSet_Ici
  set q0 := q (Ici 0)
  let F : ℝ → ℝ := fun r => G (Ici 0) r / q0
  let wF : ℝ → ℝ := fun v => w (Ici 0) v / q0
  have hwF : IntegrableOn wF (Ioc 0 τ) := hw0.div_const _
  have hFeq : ∀ r ∈ Icc 0 τ, F r = c * ∫ v in Ioc 0 r, wF v := fun r hr => by
    simp only [F, wF]; rw [hG0 r hr, integral_div]; ring
  have hwFeq : ∀ v ∈ Icc 0 τ, wF v = η v * (F v + s * v / τ) := fun v hv => by
    simp only [F, wF]; rw [hwG0 v hv]; field_simp
  have hpos := volterra_pos hτ hs hηb hk hwF hFeq hwFeq
  refine ⟨g Set.univ τ, F τ, ?_, fun I hI => ?_⟩
  · rw [hFeq τ ⟨hτ.le, le_rfl⟩]
    refine mul_ne_zero (by simp only [c]; exact neg_ne_zero.2 (by positivity)) ?_
    have hii : IntervalIntegrable wF volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 hwF
    rw [← intervalIntegral.integral_of_le hτ.le]
    rcases hηsign with h1 | h1
    · refine (intervalIntegral.intervalIntegral_pos_of_pos_on hii (fun v hv => ?_) hτ).ne'
      rw [hwFeq v ⟨hv.1.le, hv.2.le⟩]
      exact mul_pos (h1 v ⟨hv.1, hv.2.le⟩) (hpos v ⟨hv.1, hv.2.le⟩)
    · have := intervalIntegral.intervalIntegral_pos_of_pos_on hii.neg (fun v hv => ?_) hτ
      · simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this; linarith
      rw [Pi.neg_apply, hwFeq v ⟨hv.1.le, hv.2.le⟩]
      exact neg_pos.2 (mul_neg_of_neg_of_pos (h1 v ⟨hv.1, hv.2.le⟩) (hpos v ⟨hv.1, hv.2.le⟩))
  · obtain ⟨hwI, hGI, hwGI⟩ := hG I hI
    have hzero := volterra_eq_zero (c := c) (H := fun r => G I r - q I * F r)
      (w := fun v => w I v - q I * wF v) hτ hηb (by linarith) (hwI.sub (hwF.const_mul _))
      (fun r hr => by
        rw [hGI r hr, hFeq r hr, integral_sub (hwI.mono_set (Ioc_subset_Ioc_right hr.2))
          ((hwF.mono_set (Ioc_subset_Ioc_right hr.2)).const_mul _), integral_const_mul]
        ring)
      (fun v hv => by
        rw [hwGI v hv, hwFeq v hv]
        ring) τ ⟨hτ.le, le_rfl⟩
    simp only [G] at hzero
    change g I τ = g Set.univ τ * p I + F τ * q I
    linarith

lemma integral_indW_eq (I : Set ℝ) (hI : MeasurableSet I) (τ : ℝ) :
    ∫ ω, indW S I τ ω ∂P = P.real {ω | (S.motion.W 0).W τ ω ∈ I} := by
  have hm : MeasurableSet {ω | (S.motion.W 0).W τ ω ∈ I} :=
    (S.motion.W 0).measurable_eval τ hI
  rw [← integral_indicator_one hm]
  congr 1

/-- For two Borel sets on either side of a point `b`, both charged by the law of `W_τ`, the two
values `d ℙ(W_τ ∈ I) + κ 𝔼[W_τ; W_τ ∈ I]` with `κ ≠ 0` are not both zero. -/
theorem slope_two_cells {d κ : ℝ} (hκ : κ ≠ 0) {τ b : ℝ} {I₁ I₂ : Set ℝ} (hI₁ : MeasurableSet I₁)
    (hI₂ : MeasurableSet I₂) (h₁ : I₁ ⊆ Iio b) (h₂ : I₂ ⊆ Ici b)
    (hp₁ : P {ω | (S.motion.W 0).W τ ω ∈ I₁} ≠ 0) (hp₂ : P {ω | (S.motion.W 0).W τ ω ∈ I₂} ≠ 0) :
    d * ∫ ω, indW S I₁ τ ω ∂P + κ * ∫ ω, indW S I₁ τ ω * (S.motion.W 0).W τ ω ∂P ≠ 0 ∨
      d * ∫ ω, indW S I₂ τ ω ∂P + κ * ∫ ω, indW S I₂ τ ω * (S.motion.W 0).W τ ω ∂P ≠ 0 := by
  set W := S.motion.W 0
  have hWm := W.measurable_eval τ
  have hpos : ∀ {I : Set ℝ}, MeasurableSet I → P {ω | W.W τ ω ∈ I} ≠ 0 →
      0 < ∫ ω, indW S I τ ω ∂P := fun hI hp => by
    rw [integral_indW_eq S _ hI]
    exact ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hp1 := hpos hI₁ hp₁
  have hp2 := hpos hI₂ hp₂
  have hint : ∀ {I : Set ℝ}, MeasurableSet I → Integrable (indW S I τ) P := fun hI =>
    (integrable_const (1 : ℝ)).mono' (measurable_indW S hI τ).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_indW_le S _ τ ω)
  have hintW : ∀ {I : Set ℝ}, MeasurableSet I → Integrable (fun ω => indW S I τ ω * W.W τ ω) P :=
    fun hI => ((LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2 W τ).integrable
      one_le_two).bdd_mul (measurable_indW S hI τ).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_indW_le S _ τ ω)
  -- `𝔼[W_τ; I₁] < b ℙ(I₁)`
  have hq1 : ∫ ω, indW S I₁ τ ω * W.W τ ω ∂P < b * ∫ ω, indW S I₁ τ ω ∂P := by
    have hnn : 0 ≤ fun ω => indW S I₁ τ ω * (b - W.W τ ω) := fun ω => by
      simp only [Pi.zero_apply, indW]
      by_cases hx : W.W τ ω ∈ I₁
      · rw [Set.indicator_of_mem hx, one_mul]; exact sub_nonneg.2 (Set.mem_Iio.1 (h₁ hx)).le
      · rw [Set.indicator_of_notMem hx, zero_mul]
    have hi : Integrable (fun ω => indW S I₁ τ ω * (b - W.W τ ω)) P :=
      ((hint hI₁).const_mul b).sub (hintW hI₁) |>.congr (ae_of_all _ fun ω => by
        simp only [Pi.sub_apply]; ring)
    have h0 : 0 < ∫ ω, indW S I₁ τ ω * (b - W.W τ ω) ∂P := by
      rw [integral_pos_iff_support_of_nonneg hnn hi]
      refine (pos_iff_ne_zero.2 hp₁).trans_le (measure_mono fun ω hω => ?_)
      have hω' : W.W τ ω ∈ I₁ := hω
      simp only [Function.mem_support, indW]
      rw [Set.indicator_of_mem hω', one_mul]
      exact (sub_pos.2 (Set.mem_Iio.1 (h₁ hω))).ne'
    have e : ∫ ω, indW S I₁ τ ω * (b - W.W τ ω) ∂P
        = b * ∫ ω, indW S I₁ τ ω ∂P - ∫ ω, indW S I₁ τ ω * W.W τ ω ∂P := by
      rw [← integral_const_mul, ← integral_sub ((hint hI₁).const_mul b) (hintW hI₁)]
      congr 1; funext ω; ring
    linarith
  -- `b ℙ(I₂) ≤ 𝔼[W_τ; I₂]`
  have hq2 : b * ∫ ω, indW S I₂ τ ω ∂P ≤ ∫ ω, indW S I₂ τ ω * W.W τ ω ∂P := by
    have h0 : 0 ≤ ∫ ω, indW S I₂ τ ω * (W.W τ ω - b) ∂P := integral_nonneg fun ω => by
      simp only [Pi.zero_apply, indW]
      by_cases hx : W.W τ ω ∈ I₂
      · rw [Set.indicator_of_mem hx, one_mul]; exact sub_nonneg.2 (Set.mem_Ici.1 (h₂ hx))
      · rw [Set.indicator_of_notMem hx, zero_mul]
    have e : ∫ ω, indW S I₂ τ ω * (W.W τ ω - b) ∂P
        = ∫ ω, indW S I₂ τ ω * W.W τ ω ∂P - b * ∫ ω, indW S I₂ τ ω ∂P := by
      rw [← integral_const_mul, ← integral_sub (hintW hI₂) ((hint hI₂).const_mul b)]
      congr 1; funext ω; ring
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨e1, e2⟩ := hcon
  set p1 := ∫ ω, indW S I₁ τ ω ∂P
  set p2 := ∫ ω, indW S I₂ τ ω ∂P
  set q1 := ∫ ω, indW S I₁ τ ω * W.W τ ω ∂P
  set q2 := ∫ ω, indW S I₂ τ ω * W.W τ ω ∂P
  have hk : κ * (q1 * p2 - q2 * p1) = 0 := by linear_combination p2 * e1 - p1 * e2
  have i1 := mul_lt_mul_of_pos_right hq1 hp2
  have i2 := mul_le_mul_of_nonneg_right hq2 hp1.le
  have hne : q1 * p2 - q2 * p1 ≠ 0 := by
    intro heq
    nlinarith
  exact mul_ne_zero hκ hne hk

end Slope

end MVFBSDE.Acceptance
