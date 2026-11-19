/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.WellPosedStability
import MVFBSDEContinuous.Acceptance.Section4Paper
import MVFBSDEContinuous.Acceptance.Section4HorizonWitnesses
import MVFBSDEContinuous.Acceptance.GeneralIncrements
import MVFBSDEContinuous.Bridges.HorizonM2Weak
import MVFBSDEContinuous.Bridges.SquareIntegrability
import MVFBSDEContinuous.Bridges.IntegrabilityReading

/-!
# Two solutions of (1.1) with (H.1)(3) read at each time

`fbsde_unique_false`: the uniqueness statement `fbsde_unique` is false.

In dimension one, on `[0, 1]`, take an `𝓕₀`-measurable `K ≥ 1` with `𝔼 K < ∞` and `𝔼 K² = ∞`,
and the drift `b(s, θ) = κ_s - y` with `κ_s = K² 1_{[1 - 1/K, 1 - 1/(2K))}(s)`. At each time `s`,
`κ_s ≤ (1 - s)⁻²`, so `b(·, s, 0, δ₀)` is bounded and (H.1)(3) holds read at each time; but
`∫_0^1 κ_s ds = K/2` is not square integrable, so `b(·, ·, 0, δ₀) ∉ ℳ²`. With `σ = -z`, `f = 0`,
the forward component of a solution with `Y ≡ c`, `Z = 0` is `X_t = ∫_0^t κ_s ds - c t`: it lies
in `ℳ²` (`𝔼 ∫_0^1 X_t² dt ≲ 𝔼 K`), while `X_1 = K/2 - c` has infinite second moment. Its law is
outside `𝒫₂`, where (H.1) constrains the terminal function `g` in nothing; the choice
`g(x, ν) = 1` for `ν` the law of `K/2 - 1` and `0` otherwise satisfies (H.1) with
`G = 1, α = 0, β₁ = 1, β₂ = 0, L = 1`, and both `c = 0` and `c = 1` give solutions.

The coefficients are adapted and jointly measurable (`fbsde_unique_false_setting`). The setting
is `ℕ × Ω'` with `K(n, ω') = √2ⁿ` under the law `2^{-(n+1)}` on `ℕ`, carried by `𝓕₀`, and a
Brownian motion on `Ω'` (`exists_heavy`).

The counterexample rests on two features of `fbsde_unique`: (H.1)(3) read at each time for the
drift, and the terminal function evaluated at a law outside `𝒫₂`, where the paper does not define
`g`. With `b(·, ·, 0, δ₀) ∈ ℳ²`, as `fbsde_unique_measurable` asks, `X_1` is square integrable for
every solution and the mechanism is gone. The measurability of `b` and `f` plays no part.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open LevyStochCalc.Brownian.Multidim
open scoped ENNReal InnerProductSpace

namespace MVFBSDE.Acceptance

namespace UniqueNoMeas

/-- The left end `1 - 1/x` of the support of the drift kernel. -/
def lo (x : ℝ) : ℝ := 1 - x⁻¹

/-- The right end `1 - 1/(2x)` of the support of the drift kernel. -/
def hi (x : ℝ) : ℝ := 1 - (2 * x)⁻¹

/-- The drift kernel `x² 1_{[1 - 1/x, 1 - 1/(2x))}(s)`. -/
def kern (x s : ℝ) : ℝ := (Set.Ico (lo x) (hi x)).indicator (fun _ => x ^ 2) s

lemma measurable_kern : Measurable fun p : ℝ × ℝ => kern p.1 p.2 := by
  have hlo : Measurable fun p : ℝ × ℝ => lo p.1 :=
    measurable_const.sub (measurable_inv.comp measurable_fst)
  have hhi : Measurable fun p : ℝ × ℝ => hi p.1 :=
    measurable_const.sub (measurable_inv.comp (measurable_const.mul measurable_fst))
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ico (lo p.1) (hi p.1)} :=
    (measurableSet_le hlo measurable_snd).inter (measurableSet_lt measurable_snd hhi)
  have h : (fun p : ℝ × ℝ => kern p.1 p.2) =
      {p : ℝ × ℝ | p.2 ∈ Set.Ico (lo p.1) (hi p.1)}.indicator fun p => p.1 ^ 2 := by
    funext p
    simp only [kern, Set.indicator_apply, Set.mem_setOf_eq]
  rw [h]
  exact (measurable_fst.pow_const 2).indicator hset

lemma kern_nonneg (x s : ℝ) : 0 ≤ kern x s := by
  unfold kern
  exact Set.indicator_nonneg (fun _ _ => sq_nonneg x) s

lemma lo_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ lo x := by
  unfold lo
  have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  linarith

lemma lo_le_hi {x : ℝ} (hx : 1 ≤ x) : lo x ≤ hi x := by
  unfold lo hi
  have hx0 : 0 < x := by linarith
  rw [mul_inv, sub_le_sub_iff_left]
  have : (2 : ℝ)⁻¹ * x⁻¹ ≤ x⁻¹ := by
    have := inv_pos.2 hx0
    nlinarith
  exact this

lemma hi_le_one (x : ℝ) (hx : 1 ≤ x) : hi x ≤ 1 := by
  unfold hi
  have : 0 ≤ (2 * x)⁻¹ := inv_nonneg.2 (by linarith)
  linarith

lemma hi_sub_lo {x : ℝ} (hx : 1 ≤ x) : hi x - lo x = (2 * x)⁻¹ := by
  have hx0 : x ≠ 0 := by positivity
  unfold lo hi
  field_simp
  ring

/-- At each time, the kernel is at most `(1 - s)⁻²`. -/
lemma kern_le (x s : ℝ) (hx : 1 ≤ x) : kern x s ≤ ((1 - s) ^ 2)⁻¹ := by
  unfold kern
  by_cases hs : s ∈ Set.Ico (lo x) (hi x)
  · rw [Set.indicator_of_mem hs]
    have hx0 : 0 < x := by linarith
    have h1 : 1 - s ≤ x⁻¹ := by have := hs.1; unfold lo at this; linarith
    have h2 : 0 < 1 - s := by
      have := hs.2
      unfold hi at this
      have : 0 < (2 * x)⁻¹ := inv_pos.2 (by linarith)
      linarith
    have h3 : x ≤ (1 - s)⁻¹ := by
      rw [le_inv_comm₀ hx0 h2]
      exact h1
    rw [← inv_pow]
    exact pow_le_pow_left₀ hx0.le h3 2
  · rw [Set.indicator_of_notMem hs]
    positivity

lemma integrable_kern (x t : ℝ) :
    Integrable (fun s => kern x s) (volume.restrict (Set.Icc 0 t)) :=
  (integrable_const (x ^ 2)).indicator measurableSet_Ico

lemma integral_kern (x t : ℝ) :
    ∫ s in Set.Icc 0 t, kern x s
      = (volume.restrict (Set.Icc 0 t)).real (Set.Ico (lo x) (hi x)) * x ^ 2 := by
  unfold kern
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]

lemma integral_kern_le {x : ℝ} (hx : 1 ≤ x) (t : ℝ) : ∫ s in Set.Icc 0 t, kern x s ≤ x / 2 := by
  rw [integral_kern]
  have hle : (volume.restrict (Set.Icc 0 t)).real (Set.Ico (lo x) (hi x))
      ≤ volume.real (Set.Ico (lo x) (hi x)) := by
    rw [measureReal_restrict_apply measurableSet_Ico]
    exact measureReal_mono Set.inter_subset_left (by simp)
  have hv : volume.real (Set.Ico (lo x) (hi x)) = (2 * x)⁻¹ := by
    rw [Real.volume_real_Ico_of_le (lo_le_hi hx), hi_sub_lo hx]
  have hx0 : 0 < x := by linarith
  calc _ ≤ volume.real (Set.Ico (lo x) (hi x)) * x ^ 2 := by gcongr
    _ = x / 2 := by rw [hv]; field_simp

lemma integral_kern_one {x : ℝ} (hx : 1 ≤ x) : ∫ s in Set.Icc 0 1, kern x s = x / 2 := by
  have hsub : Set.Ico (lo x) (hi x) ⊆ Set.Icc 0 1 := fun s hs =>
    ⟨(lo_nonneg hx).trans hs.1, hs.2.le.trans (hi_le_one x hx)⟩
  rw [integral_kern, measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_left.2 hsub,
    Real.volume_real_Ico_of_le (lo_le_hi hx), hi_sub_lo hx]
  have hx0 : 0 < x := by linarith
  field_simp

lemma integral_kern_of_lt {x t : ℝ} (ht : t < lo x) : ∫ s in Set.Icc 0 t, kern x s = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  unfold kern
  exact Set.indicator_of_notMem (fun h => absurd (hs.2.trans_lt ht) (not_lt.2 h.1)) _


/-- `t ↦ ∫_0^t F(x, s) ds` is jointly measurable in `(x, t)` for a jointly measurable `F`. -/
lemma measurable_setIntegral_Icc {F : ℝ → ℝ → Vec 1}
    (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    Measurable fun p : ℝ × ℝ => ∫ s in Set.Icc 0 p.2, F p.1 s := by
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.Icc 0 q.1.2} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hf : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) =>
      (Set.Icc 0 p.2).indicator (fun s => F p.1 s) s) := by
    have : (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) =>
        (Set.Icc 0 p.2).indicator (fun s => F p.1 s) s) =
        {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.Icc 0 q.1.2}.indicator fun q => F q.1.1 q.2 := by
      funext q
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_setOf_eq]
    rw [this]
    exact ((hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      hset).stronglyMeasurable
  have h := (hf.integral_prod_right (ν := volume)).measurable
  have heq : (fun p : ℝ × ℝ => ∫ s in Set.Icc 0 p.2, F p.1 s) =
      fun p => ∫ s, (Set.Icc 0 p.2).indicator (fun s => F p.1 s) s := by
    funext p
    exact (integral_indicator measurableSet_Icc).symm
  rw [heq]
  exact h

lemma enorm_sq_eq_ofReal (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

section Construction

set_option linter.unusedSectionVars false

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → ℝ)

/-- The law of `(K/2 - 1) e₁`, the terminal value of the second solution. -/
def badLaw : Measure (Vec 1) := law P fun ω => (K ω / 2 - 1) • unitVec

open scoped Classical in
/-- The generator `b = κ - y`, `σ = -z`, `f = 0`, with `κ_s = K² 1_{[1 - 1/K, 1 - 1/(2K))}(s)`,
and `g(x, ν) = e₁` for `ν = badLaw P K`, `g = 0` otherwise. -/
def gen : Generator Ω 1 1 1 where
  b ω s θ _ := kern (K ω) s • unitVec - θ.y
  σ _ _ θ _ := -θ.z
  f _ _ _ _ := 0
  g _ _ ν := if ν = badLaw P K then unitVec else 0

/-- The forward component `X_t = ∫_0^t (κ_s - c) ds` of the solution with `Y ≡ c`. -/
def solX (c t : ℝ) (ω : Ω) : Vec 1 := ∫ s in Set.Icc 0 t, (kern (K ω) s • unitVec - c • unitVec)

/-- The hypotheses on `K`: `K ≥ 1`, `𝓕₀`-measurable, `𝔼 K < ∞`, `𝔼 K² = ∞`, `ℙ(K < 2) > 0`. -/
structure Heavy (S : BrownianSetting P 1) (K : Ω → ℝ) : Prop where
  one_le : ∀ ω, 1 ≤ K ω
  measurable : Measurable[S.initial] K
  lintegral_lt_top : ∫⁻ ω, ENNReal.ofReal (K ω) ∂P < ∞
  lintegral_sq : ∫⁻ ω, ENNReal.ofReal (K ω ^ 2) ∂P = ∞
  small : 0 < P {ω | K ω < 2}

variable {P K}

lemma solX_eq (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    solX K c t ω = ((∫ s in Set.Icc 0 t, kern (K ω) s) - c * t) • unitVec := by
  unfold solX
  rw [integral_sub ((integrable_kern _ _).smul_const _) (integrable_const _),
    integral_smul_const, setIntegral_const, Real.volume_real_Icc_of_le ht, sub_zero, smul_smul,
    sub_smul, mul_comm t c]

lemma solX_one (c : ℝ) (hK : ∀ ω, 1 ≤ K ω) :
    solX K c 1 = fun ω => (K ω / 2 - c) • unitVec := by
  funext ω
  rw [solX_eq c zero_le_one, integral_kern_one (hK ω), mul_one]

lemma unitVec_apply (r : ℝ) : (r • unitVec) 0 = r := by
  simp [unitVec]

lemma measurable_smul_unitVec {f : Ω → ℝ} (hf : Measurable f) :
    Measurable fun ω => f ω • unitVec := hf.smul_const _

lemma badLaw_not_mem (hKm : Measurable K)
    (hsq : ∫⁻ ω, ENNReal.ofReal (K ω ^ 2) ∂P = ∞) : badLaw P K ∉ P2 (Vec 1) := by
  rintro ⟨-, hfin⟩
  have hm : Measurable fun ω => (K ω / 2 - 1) • unitVec :=
    measurable_smul_unitVec ((hKm.div_const 2).sub_const 1)
  rw [badLaw, law, lintegral_map (measurable_enorm.pow_const 2) hm] at hfin
  simp only [enorm_smul_unitVec, enorm_sq_eq_ofReal] at hfin
  have hle : ∀ ω, ENNReal.ofReal (K ω ^ 2) ≤ 8 * ENNReal.ofReal ((K ω / 2 - 1) ^ 2) + 8 := by
    intro ω
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (K ω - 4)]
  have h := lintegral_mono (μ := P) hle
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop), hsq,
    lintegral_const, measure_univ, mul_one] at h
  have : 8 * ∫⁻ ω, ENNReal.ofReal ((K ω / 2 - 1) ^ 2) ∂P + 8 < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hfin, by simp⟩
  exact absurd (top_le_iff.1 h ▸ this) (lt_irrefl _)

lemma law_ne_badLaw (hK : ∀ ω, 1 ≤ K ω) (hKm : Measurable K) (hsmall : 0 < P {ω | K ω < 2}) :
    law P (fun ω => (K ω / 2) • unitVec) ≠ badLaw P K := by
  intro h
  set A : Set (Vec 1) := {v | v 0 < 0}
  have hA : MeasurableSet A :=
    measurableSet_lt (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable measurable_const
  have h0 := congrArg (fun μ : Measure (Vec 1) => μ A) h
  simp only [badLaw, law] at h0
  rw [Measure.map_apply (measurable_smul_unitVec (hKm.div_const 2)) hA,
    Measure.map_apply (measurable_smul_unitVec ((hKm.div_const 2).sub_const 1)) hA] at h0
  have e1 : (fun ω => (K ω / 2) • unitVec) ⁻¹' A = ∅ := by
    ext ω
    simp only [A, Set.mem_preimage, Set.mem_setOf_eq, unitVec_apply, Set.mem_empty_iff_false,
      iff_false, not_lt]
    linarith [hK ω]
  have e2 : (fun ω => (K ω / 2 - 1) • unitVec) ⁻¹' A = {ω | K ω < 2} := by
    ext ω
    simp only [A, Set.mem_preimage, Set.mem_setOf_eq, unitVec_apply]
    constructor <;> intro h <;> linarith
  rw [e1, e2, measure_empty] at h0
  exact absurd h0.symm hsmall.ne'

lemma gen_g_of_mem (hKm : Measurable K)
    (hsq : ∫⁻ ω, ENNReal.ofReal (K ω ^ 2) ∂P = ∞) {ν : Measure (Vec 1)} (hν : ν ∈ P2 (Vec 1))
    (ω : Ω) (x : Vec 1) : (gen P K).g ω x ν = 0 := by
  have hne : ν ≠ badLaw P K := fun h => badLaw_not_mem hKm hsq (h ▸ hν)
  simp [gen, hne]

lemma measurable_b_at {m : MeasurableSpace Ω} (hKm : Measurable[m] K) (t : ℝ) :
    Measurable[m.prod inferInstance] fun p : Ω × Triple 1 1 1 =>
      kern (K p.1) t • unitVec - p.2.y :=
  ((measurable_kern.comp ((hKm.comp (@measurable_fst _ _ m _)).prodMk measurable_const)).smul_const
    unitVec).sub (Triple.continuous_y.measurable.comp (@measurable_snd _ _ m _))


variable {S : BrownianSetting P 1}

lemma measurable_restrict_filtration (hK : Heavy P S K) (t : ℝ) :
    Measurable[(S.restrict 1).filtration t] K :=
  hK.measurable.mono ((S.restrict 1).initial_le_filtration t) le_rfl

lemma measurable_filtration (hK : Heavy P S K) {t : ℝ} (ht : t ≤ 1) :
    Measurable[S.filtration t] K := by
  rw [← S.restrict_filtration 1 ht]
  exact measurable_restrict_filtration hK t

lemma measurable_K (hK : Heavy P S K) : Measurable K :=
  hK.measurable.mono S.initial_le le_rfl

lemma gen_monotone (hKm : Measurable K) (hsq : ∫⁻ ω, ENNReal.ofReal (K ω ^ 2) ∂P = ∞) :
    MonotonicityH1 P 1 (gen P K) 1 0 1 0 where
  constants := monotonicityConstants_terminal
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [gen, Triple.y_mk, Triple.z_mk, Matrix.transpose_one, toEuclideanLin_one_apply,
      Mat.leftMul_one, sub_sub_sub_cancel_left, neg_sub_neg]
    have hY : ∀ ω, ⟪Y₂ ω - Y₁ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hZ : ∀ ω, ⟪Z₂ ω - Z₁ ω, Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hY, hZ, integral_neg, neg_zero, zero_add, inner_zero_left, integral_zero]
    linarith
  terminal X₁ X₂ h₁ h₂ := by
    simp only [gen_g_of_mem hKm hsq (law_mem_P2 h₁), gen_g_of_mem hKm hsq (law_mem_P2 h₂),
      sub_self, inner_zero_left, integral_zero, zero_mul, le_refl]

lemma gen_lipschitz (hKm : Measurable K) (hsq : ∫⁻ ω, ENNReal.ofReal (K ω ^ 2) ∂P = ∞) :
    LipschitzH1 P 1 (gen P K) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ hν₁ ν₂ hν₂ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [gen, sub_sub_sub_cancel_left, norm_sub_rev (θ₂.y), Triple.y_sub] at *
      linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [gen, neg_sub_neg, norm_sub_rev (θ₂.z), Triple.z_sub] at *
      linarith
    · have := hW μ₁ μ₂
      simp only [gen, sub_self, norm_zero]
      positivity
    · have := hW ν₁ ν₂
      rw [gen_g_of_mem hKm hsq hν₁, gen_g_of_mem hKm hsq hν₂, sub_self, norm_zero]
      positivity

lemma memL2At_kern (hK : Heavy P S K) {t : ℝ} :
    MemL2At P ((S.restrict 1).filtration t) fun ω => kern (K ω) t • unitVec := by
  have hm : Measurable[(S.restrict 1).filtration t] fun ω => kern (K ω) t • unitVec :=
    (measurable_kern.comp ((measurable_restrict_filtration hK t).prodMk
      measurable_const)).smul_const _
  refine ⟨hm.stronglyMeasurable, MemLp.of_bound
    (hm.mono ((S.restrict 1).filtration.le t) le_rfl).aestronglyMeasurable
    ((1 - t) ^ 2)⁻¹ (ae_of_all _ fun ω => ?_)⟩
  rw [norm_smul_unitVec, abs_of_nonneg (kern_nonneg _ _)]
  exact kern_le _ _ (hK.one_le ω)

theorem gen_assumptionH1 (hK : Heavy P S K) :
    AssumptionH1 P (S.restrict 1).filtration 1 0 (gen P K) 1 0 1 0 1 where
  measurable :=
    { b := fun t _ _ _ => measurable_b_at (measurable_K hK) t
      σ := fun _ _ _ _ => (Triple.continuous_z.measurable.comp measurable_snd).neg
      f := fun _ _ _ _ => measurable_const
      g := fun _ _ => measurable_const }
  monotone := gen_monotone (measurable_K hK) hK.lintegral_sq
  lipschitz := gen_lipschitz (measurable_K hK) hK.lintegral_sq
  integrable :=
    { init := memL2At_zero
      coeff :=
        { b := fun t _ => by
            simpa [gen] using memL2At_kern hK (t := t)
          σ := fun _ _ => by simpa [gen] using (memL2At_zero (P := P) (m := _))
          f := fun _ _ => memL2At_zero
          g := by
            rw [show (fun ω => (gen P K).g ω 0 (Measure.dirac 0)) = fun _ => 0 from
              funext fun ω => gen_g_of_mem (measurable_K hK) hK.lintegral_sq
                dirac_zero_mem_P2 ω 0]
            exact memL2At_zero } }

theorem gen_isAdapted (hK : Heavy P S K) : (gen P K).IsAdapted (S.restrict 1).filtration 1 where
  b t _ _ _ := measurable_b_at (measurable_restrict_filtration hK t) t
  σ t _ _ _ := (Triple.continuous_z.measurable.comp
    (@measurable_snd _ _ ((S.restrict 1).filtration t) _)).neg
  f _ _ _ _ := measurable_const
  g _ _ := measurable_const

theorem gen_sigmaMeasurableW2 : (gen P K).SigmaMeasurableW2 1 := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 1).indicator (fun _ => -q.2.1.z) q.1.2
  have h : (fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
      (Set.Icc 0 1).indicator (fun _ => -q.2.1.z) q.1.2) =
      {q | q.1.2 ∈ Set.Icc 0 1}.indicator fun q => -q.2.1.z := by
    funext q
    simp only [Set.indicator, Set.mem_setOf_eq]
  rw [h]
  refine Measurable.indicator ?_ (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))
  exact (Triple.continuous_z.measurable.comp (measurable_fst.comp measurable_snd)).neg


theorem gen_driftMeasurableW2 (hK : Heavy P S K) : (gen P K).DriftMeasurableW2 1 := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 1).indicator (fun s => kern (K q.1.1) s • unitVec - q.2.1.y) q.1.2
  have h : (fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
      (Set.Icc 0 1).indicator (fun s => kern (K q.1.1) s • unitVec - q.2.1.y) q.1.2) =
      {q | q.1.2 ∈ Set.Icc 0 1}.indicator fun q => kern (K q.1.1) q.1.2 • unitVec - q.2.1.y := by
    funext q
    simp only [Set.indicator, Set.mem_setOf_eq]
  rw [h]
  refine Measurable.indicator ?_ (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))
  exact ((measurable_kern.comp (((measurable_K hK).comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst))).smul_const unitVec).sub
    (Triple.continuous_y.measurable.comp (measurable_fst.comp measurable_snd))

theorem gen_driverMeasurableW2 : (gen P K).DriverMeasurableW2 1 := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 1).indicator (fun _ => (0 : Vec 1)) q.1.2
  simp only [Set.indicator_zero]
  exact measurable_const

/-- The drift at the origin is not in `ℳ²(0, 1)`: `𝔼 ∫_0^1 κ_s² ds = 𝔼 K³/2 = ∞`. -/
theorem not_inM2_b_origin (hK : Heavy P S K) :
    ¬ InM2 P S.filtration 1 fun t ω => (gen P K).b ω t 0 (Measure.dirac 0) := by
  intro h
  have hpt : ∀ ω, ENNReal.ofReal (K ω ^ 2) * 2⁻¹ ≤
      ∫⁻ s in Set.Icc 0 1, ‖(gen P K).b ω s 0 (Measure.dirac 0)‖ₑ ^ 2 := by
    intro ω
    have hx := hK.one_le ω
    have hx0 : 0 < K ω := by linarith
    have e : ∀ s, ‖(gen P K).b ω s 0 (Measure.dirac 0)‖ₑ ^ 2 =
        (Set.Ico (lo (K ω)) (hi (K ω))).indicator (fun _ => ENNReal.ofReal (K ω ^ 4)) s := by
      intro s
      have hy0 : (0 : Triple 1 1 1).y = 0 := rfl
      simp only [gen, hy0, sub_zero, enorm_smul_unitVec, enorm_sq_eq_ofReal, kern]
      by_cases hs : s ∈ Set.Ico (lo (K ω)) (hi (K ω))
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, ← pow_mul]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
        simp
    have hsub : Set.Ico (lo (K ω)) (hi (K ω)) ⊆ Set.Icc 0 1 := fun s hs =>
      ⟨(lo_nonneg hx).trans hs.1, hs.2.le.trans (hi_le_one _ hx)⟩
    simp_rw [e]
    rw [lintegral_indicator_const measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.2 hsub, Real.volume_Ico, hi_sub_lo hx,
      ← ENNReal.ofReal_mul (by positivity),
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_inv, show K ω ^ 4 * (2⁻¹ * (K ω)⁻¹) = K ω ^ 3 * 2⁻¹ by field_simp]
    have : K ω ^ 2 ≤ K ω ^ 3 := pow_le_pow_right₀ hx (by norm_num)
    linarith
  have h1 := lintegral_mono (μ := P) hpt
  rw [lintegral_mul_const _ ((measurable_K hK).pow_const 2).ennreal_ofReal, hK.lintegral_sq,
    ENNReal.top_mul (by norm_num)] at h1
  exact absurd (top_le_iff.1 h1 ▸ h.sq_integrable) (lt_irrefl _)

lemma measurable_solX_uncurry (c : ℝ) :
    Measurable fun p : ℝ × ℝ => ∫ s in Set.Icc 0 p.2, (kern p.1 s • unitVec - c • unitVec) :=
  measurable_setIntegral_Icc (F := fun x s => kern x s • unitVec - c • unitVec)
    ((measurable_kern.smul_const _).sub measurable_const)

/-- Square of the norm of `X_s` at a time `s ∈ [0, 1]`: zero drift part before `1 - 1/K`. -/
lemma enorm_solX_sq_le (c : ℝ) {x : ℝ} (hx : 1 ≤ x) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖((∫ r in Set.Icc 0 s, kern x r) - c * s) • unitVec‖ₑ ^ 2 ≤
      (Set.Ici (lo x)).indicator (fun _ => ENNReal.ofReal (2 * (x / 2) ^ 2)) s
        + ENNReal.ofReal (2 * c ^ 2) := by
  rw [enorm_smul_unitVec, enorm_sq_eq_ofReal]
  set I := ∫ r in Set.Icc 0 s, kern x r
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun r _ => kern_nonneg x r
  have hIle : I ≤ x / 2 := integral_kern_le hx s
  have hcs : (c * s) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow]
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg c]
  by_cases hlo : s ∈ Set.Ici (lo x)
  · rw [Set.indicator_of_mem hlo, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (I + c * s), mul_le_mul hIle hIle hI0 (by linarith)]
  · rw [Set.indicator_of_notMem hlo, zero_add]
    have hI : I = 0 := integral_kern_of_lt (not_le.1 hlo)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hI]
    nlinarith

lemma lintegral_solX_sq_le (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖((∫ r in Set.Icc 0 s, kern x r) - c * s) • unitVec‖ₑ ^ 2
      ≤ ENNReal.ofReal x + ENNReal.ofReal (2 * c ^ 2) := by
  have hx0 : 0 < x := by linarith
  calc _ ≤ ∫⁻ s in Set.Icc (0 : ℝ) 1, ((Set.Ici (lo x)).indicator
          (fun _ => ENNReal.ofReal (2 * (x / 2) ^ 2)) s + ENNReal.ofReal (2 * c ^ 2)) :=
        setLIntegral_mono ((measurable_const.indicator measurableSet_Ici).add measurable_const)
          fun s hs => enorm_solX_sq_le c hx hs
    _ = ENNReal.ofReal (2 * (x / 2) ^ 2) * volume (Set.Ici (lo x) ∩ Set.Icc 0 1)
          + ENNReal.ofReal (2 * c ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const measurableSet_Ici,
          Measure.restrict_apply measurableSet_Ici, setLIntegral_const, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (2 * (x / 2) ^ 2) * volume (Set.Icc (lo x) 1)
          + ENNReal.ofReal (2 * c ^ 2) := by
        gcongr
        exact fun s hs => ⟨hs.1, hs.2.2⟩
    _ = ENNReal.ofReal (x / 2) + ENNReal.ofReal (2 * c ^ 2) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold lo
        field_simp
        ring
    _ ≤ _ := by gcongr; linarith

lemma inM2_solX (hK : Heavy P S K) (c : ℝ) : InM2 P S.filtration 1 (solX K c) where
  adapted t ht := by
    have h : Measurable[S.filtration t] fun ω =>
        (fun p : ℝ × ℝ => ∫ s in Set.Icc 0 p.2, (kern p.1 s • unitVec - c • unitVec)) (K ω, t) :=
      (measurable_solX_uncurry c).comp ((measurable_filtration hK ht.2).prodMk measurable_const)
    exact h.stronglyMeasurable
  measurable := by
    rw [extendByZero_eq_indicator]
    exact ((measurable_solX_uncurry c).comp (((measurable_K hK).comp measurable_fst).prodMk
      measurable_snd)).indicator (measurableSet_snd_Icc 1)
  sq_integrable := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, ‖solX K c s ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (K ω) + ENNReal.ofReal (2 * c ^ 2)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [setLIntegral_congr_fun measurableSet_Icc (g := fun s =>
            ‖((∫ r in Set.Icc 0 s, kern (K ω) r) - c * s) • unitVec‖ₑ ^ 2)
            fun s hs => by rw [solX_eq c hs.1]]
          exact lintegral_solX_sq_le c (hK.one_le ω)
      _ < ∞ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          exact ENNReal.add_lt_top.2 ⟨hK.lintegral_lt_top, ENNReal.ofReal_lt_top⟩

lemma sigma_along (c : ℝ) :
    (fun s ω => (gen P K).σ ω s (tripleProcess (solX K c) (fun _ _ => c • unitVec)
      (fun _ _ => (0 : Mat 1 1)) s ω) (law P (tripleProcess (solX K c)
        (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s))) = fun _ _ => 0 := by
  funext s ω
  simp [gen, tripleProcess]

/-- For each `c` with `g(X_1, ℙ_{X_1}) = c e₁`, `(X, c e₁, 0)` solves (1.1) on `[0, 1]`. -/
theorem solves (hK : Heavy P S K) (c : ℝ)
    (hg : ∀ ω, (gen P K).g ω (solX K c 1 ω) (law P (solX K c 1)) = c • unitVec) :
    SolvesMVFBSDE S 1 0 (gen P K) (solX K c) (fun _ _ => c • unitVec)
      (fun _ _ => (0 : Mat 1 1)) := by
  have hσmem : IsItoIntegrand P S.filtration 1 fun s ω => (gen P K).σ ω s
      (tripleProcess (solX K c) (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (solX K c) (fun _ _ => c • unitVec)
        (fun _ _ => (0 : Mat 1 1)) s)) := by
    rw [sigma_along]; exact isItoIntegrand_zero _ _
  have hZmem : IsItoIntegrand P S.filtration 1 fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1) :=
    isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_solX hK c
      Y_mem := Bridges.inM2_const _
      Z_mem := hZmem
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by
        simp only [gen, tripleProcess, Triple.y_mk]
        exact ((integrable_kern _ _).smul_const unitVec).sub (integrable_const _)
      f_integrable := ae_of_all _ fun ω => by
        simp only [gen]
        exact integrableOn_zero
      forward := fun t _ => ?_
      backward := fun t ht => ?_ }
  · filter_upwards [itoIntegral_ae_zero S hσmem
      (fun s ω => congrFun (congrFun (sigma_along c) s) ω) t] with ω hω
    rw [hω]
    simp [gen, tripleProcess, solX]
  · filter_upwards [itoIntegral_ae_zero S hZmem (fun _ _ => rfl) t,
      itoIntegral_ae_zero S hZmem (fun _ _ => rfl) 1] with ω ht' hT'
    rw [ht', hT', hg ω]
    simp [gen]


/-- Under `Heavy P S K`, `(X⁰, 0, 0)` and `(X¹, e₁, 0)` are solutions of (1.1) for `gen P K` on
`[0, 1]` in `PaperSolutionAE`. -/
theorem two_solutions (hK : Heavy P S K) :
    PaperSolutionAE (S.restrict 1) 0 (gen P K) (solX K 0) (fun _ _ => (0 : ℝ) • unitVec)
        (fun _ _ => (0 : Mat 1 1)) ∧
      PaperSolutionAE (S.restrict 1) 0 (gen P K) (solX K 1) (fun _ _ => (1 : ℝ) • unitVec)
        (fun _ _ => (0 : Mat 1 1)) := by
  have hKm := measurable_K hK
  have hsol : ∀ c : ℝ,
      (∀ ω, (gen P K).g ω (solX K c 1 ω) (law P (solX K c 1)) = c • unitVec) →
      PaperSolutionAE (S.restrict 1) 0 (gen P K) (solX K c) (fun _ _ => c • unitVec)
        (fun _ _ => (0 : Mat 1 1)) := fun c hg =>
    (paperSolution_iff.2 (solves hK c hg).restrict.solvesMVFBSDEOnM2).paperSolutionAE
  refine ⟨hsol 0 fun ω => ?_, hsol 1 fun ω => ?_⟩
  · rw [solX_one 0 hK.one_le]
    simp [gen, law_ne_badLaw hK.one_le hKm hK.small]
  · rw [solX_one 1 hK.one_le]
    simp [gen, badLaw]

/-- Under `Heavy P S K`, `fbsde_unique` fails: the two solutions of `two_solutions` have
different `Y`. -/
theorem not_fbsde_unique_of (hK : Heavy P S K) : ¬ PaperSpec.fbsde_unique := by
  obtain ⟨h0, h1⟩ := two_solutions hK
  intro h
  obtain ⟨-, hY, -⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P (S.restrict 1) 0 (gen P K)
    1 0 1 0 1 (gen_assumptionH1 hK) (gen_isAdapted hK) gen_sigmaMeasurableW2 _ _ _ _ _ _ h0 h1
  obtain ⟨ω, hω⟩ := (hY 0 ⟨le_rfl, zero_le_one⟩).exists
  have := congrArg (fun v : Vec 1 => v 0) hω
  simp [unitVec] at this

end Construction

section Setting

/-- The finite-horizon setting on `(ℕ, 2^{-(n+1)})` with horizon `0`, the zero motion and the
discrete initial σ-algebra. -/
def zeroOn : Bridges.BrownianSettingOn Bridges.halvingMeasure 0 1 where
  W _ _ _ := 0
  isBrownian _ :=
    { measurable := fun _ _ => measurable_const
      joint_measurable := measurable_const
      initial_zero := ae_of_all _ fun _ => rfl
      increment_gaussian := fun _ _ hs hst ht =>
        absurd (hs.trans_lt (hst.trans_le ht)) (lt_irrefl 0)
      continuous_paths := ae_of_all _ fun _ => continuousOn_const
      indep_increment := fun _ _ hs hst ht =>
        absurd (hs.trans_lt (hst.trans_le ht)) (lt_irrefl 0) }
  indep_components := iIndepFun.of_subsingleton
  initial := inferInstance
  initial_le := le_rfl
  indep_initial := by
    simp only [MeasurableSpace.comap_const, iSup_bot]
    exact indep_bot_right _

lemma lintegral_prod_fst {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (f : ℕ → ℝ≥0∞) :
    ∫⁻ p : ℕ × Ω', f p.1 ∂(Bridges.halvingMeasure.prod P') = ∫⁻ n, f n ∂Bridges.halvingMeasure := by
  rw [lintegral_prod (f := fun p : ℕ × Ω' => f p.1)
    (measurable_from_nat.comp measurable_fst).aemeasurable]
  simp

lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)

lemma lintegral_sqrt_two_pow_lt_top :
    ∫⁻ n, ENNReal.ofReal (Real.sqrt 2 ^ n) ∂Bridges.halvingMeasure < ∞ := by
  rw [Bridges.lintegral_halvingMeasure]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hterm : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (Real.sqrt 2 ^ n)
      = 2⁻¹ * ENNReal.ofReal (Real.sqrt 2 / 2) ^ n := fun n => by
    rw [h2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hr : ENNReal.ofReal (Real.sqrt 2 / 2) < 1 :=
    ENNReal.ofReal_lt_one.2 ((div_lt_one two_pos).2 sqrt_two_lt_two)
  exact ENNReal.mul_lt_top (by simp) (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr))

lemma lintegral_sqrt_two_pow_sq :
    ∫⁻ n, ENNReal.ofReal ((Real.sqrt 2 ^ n) ^ 2) ∂Bridges.halvingMeasure = ∞ := by
  rw [Bridges.lintegral_halvingMeasure]
  have hterm : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal ((Real.sqrt 2 ^ n) ^ 2)
      = 2⁻¹ := fun n => by
    rw [show (Real.sqrt 2 ^ n) ^ 2 = 2 ^ n by
        rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)],
      ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, pow_succ, mul_comm _ (2⁻¹ : ℝ≥0∞), mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

lemma halvingMeasure_zero_pos : 0 < Bridges.halvingMeasure {0} := by
  have h := (Measure.le_iff'.1 (Measure.le_sum (fun n : ℕ =>
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n) 0)) {0}
  refine lt_of_lt_of_le ?_ h
  simp

/-- A setting carrying a `K` as in `Heavy`: `ℕ × Ω'` with `K(n, ω') = √2ⁿ`, `n` of law
`2^{-(n+1)}` and `𝓕₀`-measurable, and a Brownian motion on `Ω'`. -/
theorem exists_heavy :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1) (K : Ω → ℝ), Heavy P S K := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} 1
  refine ⟨ℕ × Ω', inferInstance, _, inferInstance, zeroOn.extend le_rfl B,
    fun p : ℕ × Ω' => Real.sqrt 2 ^ p.1, ⟨fun p => ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact one_le_pow₀ (Real.one_le_sqrt.2 one_le_two)
  · change Measurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)]
      ((fun n : ℕ => Real.sqrt 2 ^ n) ∘ Prod.fst)
    exact measurable_from_nat.comp (comap_measurable Prod.fst)
  · rw [lintegral_prod_fst P' (fun n => ENNReal.ofReal (Real.sqrt 2 ^ n))]
    exact lintegral_sqrt_two_pow_lt_top
  · rw [lintegral_prod_fst P' (fun n => ENNReal.ofReal ((Real.sqrt 2 ^ n) ^ 2))]
    exact lintegral_sqrt_two_pow_sq
  · have hsub : ({0} : Set ℕ) ×ˢ (Set.univ : Set Ω') ⊆ {p | Real.sqrt 2 ^ p.1 < 2} := by
      rintro ⟨n, ω'⟩ ⟨hn, -⟩
      simp only [Set.mem_singleton_iff] at hn
      simp [hn]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact halvingMeasure_zero_pos

/-- **`fbsde_unique` is false.** In the setting of `exists_heavy`, the generator `gen P K`
satisfies (H.1) with (H.1)(3) read at each time, and (1.1) has two solutions in
`PaperSolutionAE` with different `Y`. -/
theorem fbsde_unique_false : ¬ PaperSpec.fbsde_unique := by
  obtain ⟨Ω, _, P, _, S, K, hK⟩ := exists_heavy
  exact not_fbsde_unique_of hK

/-- The counterexample of `fbsde_unique_false`: (H.1) with `G = 1`, `α = 0`, `β₁ = 1`, `β₂ = 0`,
`L = 1` and (H.1)(3) read at each time; adapted coefficients; `b`, `σ`, `f` jointly measurable;
`b(·, ·, 0, δ₀) ∉ ℳ²`; two solutions of (1.1) in `PaperSolutionAE` whose `Y` differ at every
time. -/
theorem fbsde_unique_false_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1) (gen : Generator Ω 1 1 1) (X X' : ℝ → Ω → Vec 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 gen 1 0 1 0 1 ∧
      gen.IsAdapted (S.restrict 1).filtration 1 ∧ gen.SigmaMeasurableW2 1 ∧
      gen.DriftMeasurableW2 1 ∧ gen.DriverMeasurableW2 1 ∧
      ¬ InM2 P (S.restrict 1).filtration 1 (fun t ω => gen.b ω t 0 (Measure.dirac 0)) ∧
      PaperSolutionAE (S.restrict 1) 0 gen X (fun _ _ => 0) (fun _ _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 gen X' (fun _ _ => unitVec) (fun _ _ => 0) := by
  obtain ⟨Ω, _, P, _, S, K, hK⟩ := exists_heavy
  obtain ⟨h0, h1⟩ := two_solutions hK
  simp only [zero_smul, one_smul] at h0 h1
  refine ⟨Ω, _, P, _, S, gen P K, solX K 0, solX K 1, gen_assumptionH1 hK, gen_isAdapted hK,
    gen_sigmaMeasurableW2, gen_driftMeasurableW2 hK, gen_driverMeasurableW2, fun h => ?_, h0, h1⟩
  exact not_inM2_b_origin hK (h.congr_filtration fun t ht => (S.restrict_filtration 1 ht).symm)

end Setting

end UniqueNoMeas

end MVFBSDE.Acceptance
