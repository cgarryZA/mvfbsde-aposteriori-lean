/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Proposition41Printed
import MVFBSDEContinuous.Examples.DriftClip
import MVFBSDEContinuous.PaperSpec.AppendixA3

/-!
# Lemma A.3 as printed

Lemma A.3 bounds, for a solution of (1.1) and a solution of the scheme (2.1) on `π_N`, a
monotonicity expression in the differences by small multiples of the differences, a multiple of
`ω̄(τ_N)² + R_π` and a multiple of `τ_N^{1/2}` times the differences. Its constant comes before
the space, the generator, the modulus and `N`, and (H.1) does not ask the coefficients to be
adapted. This file refutes the statement as printed, `PaperSpec.a_prior_time_error`, on the
completed Wiener space with its augmented filtration.

For a level `K ≥ 1` and `N = 64^K` the generator is `a3Gen S K = driftClip (S.levelPart K)
(gridDrive K)` in dimension one: `b = gridDrive K (t)`, `σ = -z + c(ω, t) κ(x)`, `f = g = x`,
with `c` the field of level `K` alone and `κ` the clip to `[-1, 1]`, from `x = -1`.

* `gridDrive K` is `4 sin²(π 64^{K+1} t / 2)` on `[0, 1/2]` and `0` elsewhere: its integral over
  `[0, 1/2]` is `1`, and it vanishes at the grid times of `π_N`.
* The solution of (1.1) is deterministic: `X_t = -1 + ∫_0^t gridDrive K`, which is `0` from `1/2`
  on, `Y_t = ∫_t^1 X`, `Z = 0`; the diffusion coefficient vanishes along it (`a3Gen_solves`).
* On `π_N` the scheme has the solution `X_i = -1 - S_i`, `S_i = ∑_{l<i} e_l |ΔB_l|`,
  `Y_i = A_i X_i + B_i`, `Z = 0`, `M_i = -∑_{l<i} A_{l+1} e_l (|ΔB_l| - 𝔼|ΔB_l|)`
  (`a3Tuple_isSolution`): the drift vanishes at the grid times, `κ(X_i) = -1`, and the field reads
  the increment of the current step in the window of level `K` and vanishes outside it.

The left side of the inequality is at least `𝔼|X_1 - X_N|² ≥ (2^{K-2} 𝔼|G|)²`; for `ε₁, ε₂` small
against `(𝔼|G|)²` the right side is below it for large `K`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The drift of level `K` -/

/-- The drift of level `K`: `4 sin²(π 64^{K+1} t / 2)` on `[0, 1/2]`, and `0` elsewhere. -/
def gridDrive (K : ℕ) (t : ℝ) : ℝ := 4 * tri (K + 1) (max 0 (min t (1 / 2))) ^ 2

lemma tri_succ_zero (K : ℕ) : tri (K + 1) 0 = 0 := tri_eq_zero_of_int 0 (by simp)

lemma tri_succ_half (K : ℕ) : tri (K + 1) (1 / 2) = 0 :=
  tri_eq_zero_of_int (16 * 64 ^ K) (by unfold lvlN; rw [pow_succ]; push_cast; ring)

lemma tri_succ_grid (K i : ℕ) : tri (K + 1) (i / lvlN K) = 0 :=
  tri_eq_zero_of_int (32 * i) (by
    unfold lvlN
    rw [pow_succ]
    field_simp
    push_cast
    ring)

lemma gridDrive_nonneg (K : ℕ) (t : ℝ) : 0 ≤ gridDrive K t := by
  unfold gridDrive; positivity

lemma gridDrive_le_four (K : ℕ) (t : ℝ) : gridDrive K t ≤ 4 := by
  unfold gridDrive
  linarith [tri_sq_le_one (K + 1) (max 0 (min t (1 / 2)))]

lemma continuous_gridDrive (K : ℕ) : Continuous (gridDrive K) :=
  continuous_const.mul (((continuous_tri _).comp
    (continuous_const.max (continuous_id.min continuous_const))).pow 2)

lemma gridDrive_of_mem (K : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    gridDrive K t = 4 * tri (K + 1) t ^ 2 := by
  unfold gridDrive; rw [min_eq_left h1, max_eq_right h0]

lemma gridDrive_of_half_le (K : ℕ) {t : ℝ} (h : 1 / 2 ≤ t) : gridDrive K t = 0 := by
  unfold gridDrive
  rw [min_eq_right h, max_eq_right (by norm_num), tri_succ_half]
  ring

/-- The drift vanishes at the grid times of `π_{N_K}`. -/
lemma gridDrive_grid (K i : ℕ) : gridDrive K (i / lvlN K) = 0 := by
  rcases le_total ((i : ℝ) / lvlN K) (1 / 2) with h | h
  · rw [gridDrive_of_mem K (by have := lvlN_pos K; positivity) h, tri_succ_grid]; ring
  · exact gridDrive_of_half_le K h

/-- The modulus `min(4, 4π 64^{K+1} h)` of the drift of level `K`. -/
def gridModulus (K : ℕ) (h : ℝ≥0∞) : ℝ≥0∞ :=
  min 4 (ENNReal.ofReal (4 * Real.pi * lvlN (K + 1)) * h)

lemma abs_clamp_sub_le (t s : ℝ) :
    |max 0 (min t (1 / 2)) - max 0 (min s (1 / 2))| ≤ |t - s| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

lemma ofReal_abs_gridDrive_sub_le (K : ℕ) (t s : ℝ) :
    ENNReal.ofReal |gridDrive K t - gridDrive K s| ≤ gridModulus K (ENNReal.ofReal |t - s|) := by
  unfold gridModulus
  have hN := lvlN_pos (K + 1)
  have hpi := Real.pi_pos
  refine le_min ?_ ?_
  · rw [← ENNReal.ofReal_ofNat 4]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    constructor <;>
      linarith [gridDrive_nonneg K t, gridDrive_nonneg K s, gridDrive_le_four K t,
        gridDrive_le_four K s]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gridDrive
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := abs_tri_sq_sub_le (K + 1) (max 0 (min t (1 / 2))) (max 0 (min s (1 / 2)))
    have h2 := mul_le_mul_of_nonneg_left (abs_clamp_sub_le t s)
      (by positivity : (0 : ℝ) ≤ Real.pi * lvlN (K + 1))
    linarith

lemma gridModulus_mono (K : ℕ) : Monotone (gridModulus K) :=
  fun _ _ h => min_le_min_left _ (mul_le_mul_right h _)

lemma gridModulus_zero (K : ℕ) : gridModulus K 0 = 0 := by simp [gridModulus]

lemma gridModulus_le_four (K : ℕ) (h : ℝ≥0∞) : gridModulus K h ≤ 4 := min_le_left _ _

lemma gridModulus_continuousAt_zero (K : ℕ) : ContinuousAt (gridModulus K) 0 := by
  rw [ContinuousAt, gridModulus_zero]
  have h1 : Filter.Tendsto (fun h : ℝ≥0∞ => ENNReal.ofReal (4 * Real.pi * lvlN (K + 1)) * h)
      (nhds 0) (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * Real.pi * lvlN (K + 1)))
      (Filter.tendsto_id (α := ℝ≥0∞) (x := nhds 0)) (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    (fun _ => min_le_right _ _)

/-- The primitive `∫_{[0, t]} gridDrive K`. -/
def gridPrim (K : ℕ) (t : ℝ) : ℝ := ∫ s in Set.Icc 0 t, gridDrive K s

lemma integrableOn_gridDrive (K : ℕ) (a b : ℝ) : IntegrableOn (gridDrive K) (Set.Icc a b) :=
  (continuous_gridDrive K).integrableOn_Icc

lemma gridPrim_nonneg (K : ℕ) (t : ℝ) : 0 ≤ gridPrim K t :=
  setIntegral_nonneg measurableSet_Icc fun x _ => gridDrive_nonneg K x

lemma gridPrim_mono (K : ℕ) : Monotone (gridPrim K) := by
  intro s t hst
  exact setIntegral_mono_set (integrableOn_gridDrive K 0 t)
    (ae_of_all _ fun x => gridDrive_nonneg K x)
    (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hst))

/-- The primitive of the drift is `1` from `1/2` on. -/
lemma gridPrim_of_half_le (K : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) : gridPrim K t = 1 := by
  have h0 : (0 : ℝ) ≤ t := by linarith
  rw [gridPrim, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      ((continuous_gridDrive K).intervalIntegrable _ _)
      ((continuous_gridDrive K).intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..(1 / 2), gridDrive K x = 1 := by
    rw [intervalIntegral.integral_congr (g := fun x => 4 * tri (K + 1) x ^ 2) (fun x hx => by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact gridDrive_of_mem K hx.1 hx.2),
      intervalIntegral.integral_const_mul,
      integral_tri_sq (K + 1) 0 (16 * 64 ^ K) (by simp)
        (by unfold lvlN; rw [pow_succ]; push_cast; ring)]
    norm_num
  have e2 : ∫ x in (1 / 2 : ℝ)..t, gridDrive K x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
      rw [Set.uIcc_of_le ht] at hx
      exact gridDrive_of_half_le K hx.1)]
    simp
  rw [e1, e2, add_zero]

lemma gridPrim_le_one (K : ℕ) (t : ℝ) : gridPrim K t ≤ 1 := by
  rcases le_total t (1 / 2) with h | h
  · exact (gridPrim_mono K h).trans (gridPrim_of_half_le K le_rfl).le
  · exact (gridPrim_of_half_le K h).le

/-! ### The field of level `K` -/

section Field

variable (S : BrownianSetting P 1)

lemma abs_levelPart_le_one (K : ℕ) (ω : Ω) (t : ℝ) : |S.levelPart K ω t| ≤ 1 :=
  (S.abs_levelPart_le K ω t).trans (lvlAmp_le_one K)

lemma measurable_levelPart_fix (K : ℕ) (t : ℝ) : Measurable fun ω => S.levelPart K ω t :=
  (S.measurable_levelPart K).comp (measurable_id.prodMk measurable_const)

lemma ofReal_abs_levelPart_sub_le (K : ℕ) (ω : Ω) (t s : ℝ) :
    ENNReal.ofReal |S.levelPart K ω t - S.levelPart K ω s|
      ≤ levelModulus (ENNReal.ofReal |t - s|) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_two_lvlBound_le K |t - s|)
  have := S.abs_levelPart_sub_le_lvlBound K ω t s
  have := lvlBound_nonneg K (abs_nonneg (t - s))
  linarith

lemma inLevel_of_window {K j : ℕ} (hK : 1 ≤ K) (hj : j0 K ≤ j)
    (hwin : 2 * j < 2 * 64 ^ K - 32 ^ K) : InLevel K (j / lvlN K) := by
  have hN := lvlN_pos K
  have h32n : 32 ^ K ≤ 64 ^ K := Nat.pow_le_pow_left (by norm_num) K
  refine ⟨hK, ?_, ?_⟩
  · rw [le_div_iff₀ hN, ← j0_cast]
    exact_mod_cast hj
  · rw [div_lt_iff₀ hN, lvlLo_succ_mul_lvlN]
    have h' : 32 ^ K ≤ 2 * 64 ^ K := by omega
    have : ((2 * j : ℕ) : ℝ) < ((2 * 64 ^ K - 32 ^ K : ℕ) : ℝ) := by exact_mod_cast hwin
    rw [Nat.cast_sub h'] at this
    push_cast at this
    linarith

/-- On the grid `π_{N_K}` the field of level `K` times the increment of the current step is
`e_j |ΔB_j|` at every grid time. -/
lemma levelPart_mul_dB {K : ℕ} (hK : 1 ≤ K) (j : ℕ) (ω : Ω) :
    S.levelPart K ω (j / lvlN K) * dB S K j ω = detW K j * |dB S K j ω| := by
  have hN := lvlN_pos K
  by_cases hlev : level ((j : ℝ) / lvlN K) = K
  · have hin := (level_eq_iff hK).1 hlev
    have hj : j0 K ≤ j := by
      have := hin.2.1
      rw [le_div_iff₀ hN, ← j0_cast] at this
      exact_mod_cast this
    have hmul := S.levelSign_mul_increment hK (j := j) (by unfold j0 at hj; exact hj) ω
    have hs : S.levelSign ω (j / lvlN K) = S.levelPart K ω (j / lvlN K) := by
      unfold BrownianSetting.levelSign; rw [hlev]
    unfold detW dB
    rw [if_pos hj, ← hs]
    exact hmul
  · rw [S.levelPart_of_not_level hlev, zero_mul]
    have hw : detW K j = 0 := by
      unfold detW
      split_ifs with hj
      · unfold levelWeight
        rw [if_neg]
        rintro ⟨hwin, -⟩
        exact hlev (level_eq (inLevel_of_window hK hj hwin))
      · rfl
    rw [hw, zero_mul]

end Field

/-! ### The instance and the solution of (1.1) -/

section Instance

variable (S : BrownianSetting P 1)

/-- The generator of the counterexample of level `K`: `driftClip` with the field of level `K`
and the drift of level `K`. -/
abbrev a3Gen (K : ℕ) : Generator Ω 1 1 1 := driftClip (S.levelPart K) (gridDrive K)

/-- The initial value `-1`. -/
def a3X0 : Vec 1 := (-1 : ℝ) • dcE

/-- `a3Gen S K` satisfies (H.1) with the initial value `-1`, `G = I_1`, `α = 1`, `β₁ = 0`,
`β₂ = 3/4`, `L = 2`. -/
theorem a3Gen_assumptionH1 (K : ℕ) :
    AssumptionH1 P S.filtration 1 (fun _ => a3X0) (a3Gen S K) 1 1 0 (3 / 4) 2 :=
  driftClip_assumptionH1 (measurable_levelPart_fix S K) (abs_levelPart_le_one S K) P _ 1 a3X0

/-- The modulus of `a3Gen S K`: that of the field plus that of the drift. -/
def a3Modulus (K : ℕ) (h : ℝ≥0∞) : ℝ≥0∞ := levelModulus h + gridModulus K h

lemma a3Modulus_le (K : ℕ) (h : ℝ≥0∞) : a3Modulus K h ≤ 8 := by
  unfold a3Modulus
  calc levelModulus h + gridModulus K h ≤ 4 + 4 :=
        add_le_add (levelModulus_le_four h) (gridModulus_le_four K h)
    _ = 8 := by norm_num

/-- `a3Gen S K` satisfies (H.2) with the modulus `a3Modulus K`. -/
theorem a3Gen_timeRegularity (K : ℕ) : TimeRegularity P 1 (a3Gen S K) (a3Modulus K) := by
  refine driftClip_timeRegularity
    (fun _ _ h => add_le_add (levelModulus_mono h) (gridModulus_mono K h))
    (by simp [levelModulus_zero, gridModulus_zero]) ?_
    (fun ω t s => (ofReal_abs_levelPart_sub_le S K ω t s).trans le_self_add)
    (fun t s => (ofReal_abs_gridDrive_sub_le K t s).trans le_add_self) P 1
  have h1 := levelModulus_continuousAt_zero
  have h2 := gridModulus_continuousAt_zero K
  unfold ContinuousAt at h1 h2 ⊢
  rw [levelModulus_zero] at h1
  rw [gridModulus_zero] at h2
  have h3 := h1.add h2
  simp only [add_zero] at h3
  change Filter.Tendsto _ _ (nhds (levelModulus 0 + gridModulus K 0))
  rw [levelModulus_zero, gridModulus_zero, add_zero]
  exact h3

/-- The forward value `-1 + ∫_0^t gridDrive K` of the solution. -/
def a3h (K : ℕ) (t : ℝ) : ℝ := -1 + gridPrim K t

lemma a3h_nonpos (K : ℕ) (t : ℝ) : a3h K t ≤ 0 := by
  unfold a3h; linarith [gridPrim_le_one K t]

lemma neg_one_le_a3h (K : ℕ) (t : ℝ) : -1 ≤ a3h K t := by
  unfold a3h; linarith [gridPrim_nonneg K t]

lemma a3h_of_half_le (K : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) : a3h K t = 0 := by
  unfold a3h; rw [gridPrim_of_half_le K ht]; ring

lemma a3h_mono (K : ℕ) : Monotone (a3h K) := fun _ _ h => by
  unfold a3h; linarith [gridPrim_mono K h]

lemma integrableOn_a3h (K : ℕ) (a b : ℝ) : IntegrableOn (a3h K) (Set.Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (a3h_mono K).measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_one_le_a3h K x, (a3h_nonpos K x).trans zero_le_one⟩

/-- The backward value `∫_t^1 X` of the solution. -/
def a3Yc (K : ℕ) (t : ℝ) : ℝ := ∫ s in Set.Icc t 1, a3h K s

lemma a3Yc_mono (K : ℕ) : Monotone (a3Yc K) := by
  intro s t hst
  have h := setIntegral_mono_set (s := Set.Icc t 1) (t := Set.Icc s 1)
    (f := fun x => -a3h K x) (integrableOn_a3h K s 1).neg
    (ae_of_all _ fun x => neg_nonneg.2 (a3h_nonpos K x))
    (Set.Icc_subset_Icc_left hst).eventuallyLE
  simp only [integral_neg] at h
  unfold a3Yc
  linarith

lemma abs_a3Yc_le (K : ℕ) {t : ℝ} (ht : 0 ≤ t) : |a3Yc K t| ≤ 1 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc t 1)
    (f := a3h K) (C := 1) (by simp) fun x _ => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_one_le_a3h K x, (a3h_nonpos K x).trans zero_le_one⟩
  have hv : (volume (Set.Icc t 1)).toReal ≤ 1 := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal']
    exact max_le (by linarith) zero_le_one
  rw [Real.norm_eq_abs] at h
  simp only [Measure.real] at h
  unfold a3Yc
  linarith

/-- The forward component of the solution, the same for every sample point. -/
def a3X (K : ℕ) (t : ℝ) (_ : Ω) : Vec 1 := a3h K t • dcE

/-- The backward component of the solution, the same for every sample point. -/
def a3Y (K : ℕ) (t : ℝ) (_ : Ω) : Vec 1 := a3Yc K t • dcE


omit [MeasurableSpace Ω] in
lemma a3X_apply (K : ℕ) (t : ℝ) (ω : Ω) : a3X K t ω 0 = a3h K t := by
  simp [a3X, dcE]

lemma a3Yc_nonpos (K : ℕ) (t : ℝ) : a3Yc K t ≤ 0 :=
  setIntegral_nonpos measurableSet_Icc fun x _ => a3h_nonpos K x

/-- Along the solution the field times the clipped state vanishes: the field of level `K` lives
in `[1/2, 1)`, where the forward value is `0`. -/
lemma levelPart_mul_clip_a3h (K : ℕ) (ω : Ω) (s : ℝ) :
    S.levelPart K ω s * clip (a3h K s) = 0 := by
  by_cases h : level s = K ∧ 1 ≤ K
  · have hin := (level_eq_iff h.2).1 h.1
    rw [a3h_of_half_le K (half_le_of_inLevel hin), clip_zero, mul_zero]
  · have h0 : S.levelPart K ω s = 0 := by
      unfold BrownianSetting.levelPart; rw [if_neg h]
    rw [h0, zero_mul]

lemma a3Gen_σ_sol (K : ℕ) (ω : Ω) (s : ℝ) (μ : Measure (Triple 1 1 1)) :
    (a3Gen S K).σ ω s (tripleProcess (a3X K) (a3Y K)
      (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω) μ = 0 := by
  simp only [driftClip, tripleProcess, Triple.x_mk, Triple.z_mk, a3X_apply]
  rw [levelPart_mul_clip_a3h, zero_smul, neg_zero, add_zero]

lemma enorm_smul_dcE (a : ℝ) : ‖a • dcE‖ₑ = ENNReal.ofReal |a| := by
  rw [enorm_smul, ← ofReal_norm (x := dcE), norm_dcE, ENNReal.ofReal_one, mul_one,
    Real.enorm_eq_ofReal_abs]

/-- A deterministic process `φ(t) e₁` with `φ` measurable and bounded by `1` on `[0, 1]` lies in
`ℳ²`. -/
lemma inM2_det (φ : ℝ → ℝ) (hm : Measurable φ) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ 1) :
    InM2 P S.filtration 1 (fun t (_ : Ω) => φ t • dcE) where
  adapted _ _ := stronglyMeasurable_const
  measurable := by
    rw [extendByZero_eq_indicator]
    exact ((hm.comp measurable_snd).smul_const _).indicator (measurableSet_snd_Icc 1)
  sq_integrable := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, ‖(fun t (_ : Ω) => φ t • dcE) s ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ _ : Ω, ∫⁻ _ in Set.Icc (0 : ℝ) 1, 1 ∂volume ∂P := by
          refine lintegral_mono fun ω => setLIntegral_mono measurable_const fun s hs => ?_
          rw [enorm_smul_dcE]
          exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (hb s hs))
      _ < ∞ := by
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul,
            measure_univ, mul_one]
          exact ENNReal.ofReal_lt_top

lemma abs_a3h_le (K : ℕ) (t : ℝ) : |a3h K t| ≤ 1 := by
  rw [abs_le]
  exact ⟨neg_one_le_a3h K t, (a3h_nonpos K t).trans zero_le_one⟩

/-- The deterministic triple `X_t = -1 + ∫_0^t gridDrive K`, `Y_t = ∫_t^1 X`, `Z = 0` solves
(1.1) for `a3Gen S K` with the initial value `-1`. -/
theorem a3Gen_solves (K : ℕ) :
    SolvesMVFBSDE S 1 (fun _ => a3X0) (a3Gen S K) (a3X K) (a3Y K) (fun _ _ => 0) := by
  have hσ0 : (fun s ω => (a3Gen S K).σ ω s
      (tripleProcess (a3X K) (a3Y K) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (a3X K) (a3Y K) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s)))
      = fun _ _ => 0 := by
    funext s ω; exact a3Gen_σ_sol S K ω s _
  have hσmem : IsItoIntegrand P S.filtration 1 fun s ω => (a3Gen S K).σ ω s
      (tripleProcess (a3X K) (a3Y K) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (a3X K) (a3Y K) (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s)) := by
    rw [hσ0]; exact isItoIntegrand_zero _ _
  have hZ : IsItoIntegrand P S.filtration 1 fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1) :=
    isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_det S (a3h K) (a3h_mono K).measurable fun t _ => abs_a3h_le K t
      Y_mem := inM2_det S (a3Yc K) (a3Yc_mono K).measurable fun t ht => abs_a3Yc_le K ht.1
      Z_mem := hZ
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => ?_
      f_integrable := ae_of_all _ fun ω => ?_
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · simp only [driftClip]
    exact (integrableOn_gridDrive K 0 1).smul_const _
  · simp only [driftClip, tripleProcess, Triple.x_mk]
    exact (integrableOn_a3h K 0 1).smul_const _
  · filter_upwards [itoIntegral_ae_zero S hσmem (fun s ω => congrFun (congrFun hσ0 s) ω) t]
      with ω hω
    rw [hω]
    simp only [driftClip]
    rw [integral_smul_const]
    simp only [a3X, a3X0, a3h, gridPrim, Pi.zero_apply, add_zero]
    module
  · filter_upwards [itoIntegral_ae_zero S hZ (fun _ _ => rfl) t,
      itoIntegral_ae_zero S hZ (fun _ _ => rfl) 1] with ω h1 h2
    rw [h1, h2]
    simp only [driftClip, tripleProcess, Triple.x_mk, a3X, a3Y, a3Yc]
    rw [integral_smul_const, a3h_of_half_le K (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    simp

/-- The path regularity of the solution is at most `2` on every grid. -/
lemma pathRegularity_a3_le (K N : ℕ) :
    pathRegularity P S.filtration 1 N (a3X K) (a3Y K) (fun _ _ => (0 : Mat 1 1)) ≤ 2 := by
  unfold pathRegularity
  have hZ : ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime 1 N i) (gridTime 1 N (i + 1)),
      ‖(fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) t ω
        - zBar P S.filtration 1 N (fun _ _ => (0 : Mat 1 1)) i ω‖ₑ ^ 2 ∂volume ∂P = 0 := by
    simp [zBar_zero]
  rw [hZ, add_zero]
  refine iSup_le fun i => iSup₂_le fun t ht => ?_
  have h0 : 0 ≤ gridTime 1 N i := gridTime_one_nonneg N i
  have hX : meanSq P (fun ω : Ω => a3X K t ω - a3X K (gridTime 1 N i) ω) ≤ 1 := by
    have e : (fun ω : Ω => a3X K t ω - a3X K (gridTime 1 N i) ω)
        = fun _ => (a3h K t - a3h K (gridTime 1 N i)) • dcE := by
      funext ω; simp only [a3X]; rw [← sub_smul]
    rw [e, meanSq_fun_const, enorm_smul_dcE]
    refine pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 ?_)
    rw [abs_le]
    constructor <;>
      linarith [a3h_nonpos K t, neg_one_le_a3h K t, a3h_nonpos K (gridTime 1 N i),
        neg_one_le_a3h K (gridTime 1 N i)]
  have hY : meanSq P (fun ω : Ω => a3Y K t ω - a3Y K (gridTime 1 N i) ω) ≤ 1 := by
    have e : (fun ω : Ω => a3Y K t ω - a3Y K (gridTime 1 N i) ω)
        = fun _ => (a3Yc K t - a3Yc K (gridTime 1 N i)) • dcE := by
      funext ω; simp only [a3Y]; rw [← sub_smul]
    rw [e, meanSq_fun_const, enorm_smul_dcE]
    refine pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 ?_)
    have h1 := abs_le.1 (abs_a3Yc_le K (h0.trans ht.1))
    have h2 := abs_le.1 (abs_a3Yc_le K h0)
    rw [abs_le]
    constructor <;>
      linarith [a3Yc_nonpos K t, a3Yc_nonpos K (gridTime 1 N i)]
  calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add hX hY
    _ = 2 := by norm_num

end Instance

/-! ### The solution of the scheme on the grid of level `K` -/

section Scheme

variable (S : BrownianSetting P 1)

/-- The sum `S_i = ∑_{l<i} e_l |ΔB_l|` of the kicks before the step `i` of `π_{N_K}`. -/
def a3S (K i : ℕ) (ω : Ω) : ℝ := ∑ l ∈ Finset.range i, detW K l * |dB S K l ω|

/-- The mean `𝔼|ΔB_l|` of the absolute increment of the step `l` of `π_{N_K}`. -/
def a3m (K l : ℕ) : ℝ := ∫ ω, |dB S K l ω| ∂P

/-- The slope `A_i = 1 + (N - i) τ_N` of the decoupling field at the step `i`. -/
def a3A (K i : ℕ) : ℝ := 1 + (lvlN K - i) / lvlN K

/-- The intercept `B_i = -∑_{i ≤ l < N} A_{l+1} e_l 𝔼|ΔB_l|` of the decoupling field. -/
def a3B (K i : ℕ) : ℝ := -∑ l ∈ Finset.Ico i (64 ^ K), a3A K (l + 1) * detW K l * a3m S K l

/-- The martingale `M_i = -∑_{l<i} A_{l+1} e_l (|ΔB_l| - 𝔼|ΔB_l|)`. -/
def a3Mc (K i : ℕ) (ω : Ω) : ℝ :=
  -∑ l ∈ Finset.range i, a3A K (l + 1) * detW K l * (|dB S K l ω| - a3m S K l)

lemma a3S_succ (K i : ℕ) (ω : Ω) :
    a3S S K (i + 1) ω = a3S S K i ω + detW K i * |dB S K i ω| := Finset.sum_range_succ _ _

lemma a3S_nonneg (K i : ℕ) (ω : Ω) : 0 ≤ a3S S K i ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (detW_nonneg _ _) (abs_nonneg _)

lemma a3S_mono (K : ℕ) {i j : ℕ} (h : i ≤ j) (ω : Ω) : a3S S K i ω ≤ a3S S K j ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => mul_nonneg (detW_nonneg _ _) (abs_nonneg _)

lemma a3A_succ (K i : ℕ) : a3A K i = a3A K (i + 1) + 1 / lvlN K := by
  unfold a3A
  have := (lvlN_pos K).ne'
  push_cast
  field_simp
  ring

lemma a3A_last (K : ℕ) : a3A K (64 ^ K) = 1 := by
  unfold a3A; rw [lvlN_cast, sub_self, zero_div, add_zero]

lemma one_le_a3A (K : ℕ) {i : ℕ} (hi : i ≤ 64 ^ K) : 1 ≤ a3A K i := by
  unfold a3A
  have hN := lvlN_pos K
  have : (i : ℝ) ≤ lvlN K := by rw [← lvlN_cast]; exact_mod_cast hi
  have : 0 ≤ (lvlN K - i) / lvlN K := div_nonneg (by linarith) hN.le
  linarith

lemma a3A_le_two (K i : ℕ) : a3A K i ≤ 2 := by
  unfold a3A
  have hN := lvlN_pos K
  have : (lvlN K - i) / lvlN K ≤ 1 := by
    rw [div_le_one hN]; linarith [Nat.cast_nonneg (α := ℝ) i]
  linarith

lemma a3B_succ (K : ℕ) {i : ℕ} (hi : i < 64 ^ K) :
    a3B S K i = a3B S K (i + 1) - a3A K (i + 1) * detW K i * a3m S K i := by
  unfold a3B
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

lemma a3B_last (K : ℕ) : a3B S K (64 ^ K) = 0 := by simp [a3B]

lemma a3Mc_succ (K i : ℕ) (ω : Ω) :
    a3Mc S K (i + 1) ω
      = a3Mc S K i ω - a3A K (i + 1) * detW K i * (|dB S K i ω| - a3m S K i) := by
  unfold a3Mc
  rw [Finset.sum_range_succ]
  ring

lemma measurable_abs_dB {K l i : ℕ} (h : l + 1 ≤ i) :
    Measurable[S.filtration (i / lvlN K)] (fun ω => |dB S K l ω|) := by
  have h1 : ((l : ℝ) + 1) / lvlN K ≤ i / lvlN K := by
    have := div_lvlN_le (K := K) h; push_cast at this; exact this
  have h2 : (l : ℝ) / lvlN K ≤ i / lvlN K := div_lvlN_le (K := K) (by omega)
  exact measurable_abs.comp ((measurable_B_filtration S h1).sub (measurable_B_filtration S h2))

lemma measurable_a3S (K i : ℕ) : Measurable[S.filtration (i / lvlN K)] (a3S S K i) :=
  Finset.measurable_sum _ fun _ hl =>
    (measurable_abs_dB S (Finset.mem_range.1 hl)).const_mul _

lemma measurable_a3Mc (K i : ℕ) : Measurable[S.filtration (i / lvlN K)] (a3Mc S K i) :=
  (Finset.measurable_sum _ fun _ hl =>
    ((measurable_abs_dB S (Finset.mem_range.1 hl)).sub_const _).const_mul _).neg

lemma memLp_a3S (K i : ℕ) : MemLp (a3S S K i) 2 P :=
  memLp_finsetSum (f := fun l ω => detW K l * |dB S K l ω|) _
    fun l _ => ((memLp_dB S K l).abs).const_mul _

lemma memLp_a3Mc (K i : ℕ) : MemLp (a3Mc S K i) 2 P :=
  (memLp_finsetSum (f := fun l ω => a3A K (l + 1) * detW K l * (|dB S K l ω| - a3m S K l)) _
    fun l _ => (((memLp_dB S K l).abs).sub (memLp_const _)).const_mul _).neg

lemma integrable_abs_dB (K l : ℕ) : Integrable (fun ω => |dB S K l ω|) P :=
  ((memLp_dB S K l).abs).integrable one_le_two

lemma dB_times (K l : ℕ) :
    (0 : ℝ) ≤ l / lvlN K ∧ (l : ℝ) / lvlN K < (l + 1) / lvlN K := by
  have hN := lvlN_pos K
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff_of_pos_right hN]
  linarith

lemma measurable_dB (K l : ℕ) : Measurable (dB S K l) :=
  (S.measurable_B _).sub (S.measurable_B _)

/-- A function of the increment of the step `l` is independent of `𝔽_{t_l}`:
`𝔼[h(ΔB_l) | 𝔽_{t_l}] = 𝔼 h(ΔB_l)`. -/
lemma condExp_comp_dB (K l : ℕ) {h : ℝ → ℝ} (hh : Measurable h) :
    P[fun ω => h (dB S K l ω) | S.filtration (l / lvlN K)]
      =ᵐ[P] fun _ => ∫ ω, h (dB S K l ω) ∂P := by
  obtain ⟨hs, hst⟩ := dB_times K l
  have hsm : StronglyMeasurable[MeasurableSpace.comap (dB S K l) inferInstance]
      (fun ω => h (dB S K l ω)) := (hh.comp (comap_measurable _)).stronglyMeasurable
  exact condExp_indep_eq (measurable_dB S K l).comap_le (S.filtration.le _) hsm
    ((S.isBrownianFiltration 0).indep hs hst).symm

lemma integral_dB (K l : ℕ) : ∫ ω, dB S K l ω ∂P = 0 := by
  obtain ⟨hs, hst⟩ := dB_times K l
  exact S.integral_increment 0 hs hst

/-- `𝔼[|ΔB_l| ΔB_l] = 0`: the law of the increment is symmetric. -/
lemma integral_abs_mul_dB (K l : ℕ) : ∫ ω, |dB S K l ω| * dB S K l ω ∂P = 0 := by
  obtain ⟨hs, hst⟩ := dB_times K l
  have hg : Continuous fun x : ℝ => |x| * x := continuous_abs.mul continuous_id
  have e1 : ∫ ω, |dB S K l ω| * dB S K l ω ∂P = ∫ x, |x| * x ∂(P.map (dB S K l)) :=
    (integral_map (measurable_dB S K l).aemeasurable hg.aestronglyMeasurable).symm
  have hmap : P.map (dB S K l)
      = gaussianReal 0 ⟨(l + 1) / lvlN K - l / lvlN K, by linarith⟩ := S.map_increment hs hst
  rw [e1, hmap]
  generalize (⟨(l + 1) / lvlN K - l / lvlN K, by linarith⟩ : NNReal) = v
  have hneg : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have e2 : ∫ x, |x| * x ∂(gaussianReal 0 v) = ∫ x, |(-x)| * (-x) ∂(gaussianReal 0 v) := by
    conv_lhs => rw [← hneg]
    exact integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable
  have e3 : ∫ x, |(-x)| * (-x) ∂(gaussianReal 0 v) = -∫ x, |x| * x ∂(gaussianReal 0 v) := by
    rw [← integral_neg]
    congr 1
    funext x
    rw [abs_neg]
    ring
  linarith

lemma condExp_abs_dB_sub (K l : ℕ) :
    P[fun ω => |dB S K l ω| - a3m S K l | S.filtration (l / lvlN K)] =ᵐ[P] 0 := by
  have h := condExp_comp_dB S K l (h := fun x => |x| - a3m S K l)
    (measurable_abs.sub_const _)
  filter_upwards [h] with ω hω
  rw [hω, integral_sub (integrable_abs_dB S K l) (integrable_const _), integral_const]
  simp [a3m]

lemma condExp_dB (K l : ℕ) : P[dB S K l | S.filtration (l / lvlN K)] =ᵐ[P] 0 := by
  have h := condExp_comp_dB S K l (h := fun x => x) measurable_id
  filter_upwards [h] with ω hω
  rw [hω, integral_dB]
  rfl

lemma integrable_abs_sub_mul_dB (K l : ℕ) :
    Integrable (fun ω => (|dB S K l ω| - a3m S K l) * dB S K l ω) P :=
  (((memLp_dB S K l).abs).sub (memLp_const _)).integrable_mul (memLp_dB S K l)

lemma condExp_abs_dB_sub_mul (K l : ℕ) :
    P[fun ω => (|dB S K l ω| - a3m S K l) * dB S K l ω | S.filtration (l / lvlN K)]
      =ᵐ[P] 0 := by
  have h := condExp_comp_dB S K l (h := fun x => (|x| - a3m S K l) * x)
    ((measurable_abs.sub_const _).mul measurable_id)
  filter_upwards [h] with ω hω
  rw [hω]
  have e : (fun ω => (|dB S K l ω| - a3m S K l) * dB S K l ω)
      = fun ω => |dB S K l ω| * dB S K l ω - a3m S K l * dB S K l ω := by
    funext ω; ring
  have i1 : Integrable (fun ω => |dB S K l ω| * dB S K l ω) P :=
    ((memLp_dB S K l).abs).integrable_mul (memLp_dB S K l)
  have i2 : Integrable (fun ω => a3m S K l * dB S K l ω) P :=
    ((memLp_dB S K l).integrable one_le_two).const_mul _
  rw [e, integral_sub i1 i2, integral_abs_mul_dB, integral_const_mul, integral_dB]
  simp

/-- `𝔼[M_{i+1} | 𝔽_{t_i}] = M_i`. -/
lemma a3Mc_condExp (K i : ℕ) :
    P[a3Mc S K (i + 1) | S.filtration (i / lvlN K)] =ᵐ[P] a3Mc S K i := by
  have hle := S.filtration.le ((i : ℝ) / lvlN K)
  have hint : Integrable (a3Mc S K i) P := (memLp_a3Mc S K i).integrable one_le_two
  have hinc : Integrable (fun ω => (-(a3A K (i + 1) * detW K i))
      * (|dB S K i ω| - a3m S K i)) P :=
    ((integrable_abs_dB S K i).sub (integrable_const _)).const_mul _
  have heq : a3Mc S K (i + 1) = a3Mc S K i + fun ω => (-(a3A K (i + 1) * detW K i))
      * (|dB S K i ω| - a3m S K i) := by
    funext ω
    rw [Pi.add_apply, a3Mc_succ]
    ring
  have h1 := condExp_add hint hinc (S.filtration ((i : ℝ) / lvlN K))
  have h2 : P[a3Mc S K i | S.filtration (i / lvlN K)] = a3Mc S K i :=
    condExp_of_stronglyMeasurable hle (measurable_a3Mc S K i).stronglyMeasurable hint
  have h3 : P[fun ω => (-(a3A K (i + 1) * detW K i)) * (|dB S K i ω| - a3m S K i)
      | S.filtration (i / lvlN K)] =ᵐ[P] 0 := by
    have hc := condExp_smul (μ := P) (-(a3A K (i + 1) * detW K i))
      (fun ω => |dB S K i ω| - a3m S K i) (S.filtration ((i : ℝ) / lvlN K))
    filter_upwards [hc, condExp_abs_dB_sub S K i] with ω hω h0
    have e : (fun ω => (-(a3A K (i + 1) * detW K i)) * (|dB S K i ω| - a3m S K i))
        = (-(a3A K (i + 1) * detW K i)) • fun ω => |dB S K i ω| - a3m S K i := rfl
    rw [e, hω, Pi.smul_apply, h0]
    simp
  rw [heq]
  filter_upwards [h1, h3] with ω hω1 hω3
  rw [hω1, Pi.add_apply, h2, hω3]
  simp


lemma memLp_B (t : ℝ) : MemLp (S.B t) 2 P :=
  LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2 (S.motion.W 0) t

/-- The product `M_i B_{t_i}`. -/
def a3P (K i : ℕ) (ω : Ω) : ℝ := a3Mc S K i ω * S.B (i / lvlN K) ω

lemma integrable_a3P (K i : ℕ) : Integrable (a3P S K i) P :=
  (memLp_a3Mc S K i).integrable_mul (memLp_B S _)

lemma B_succ (K i : ℕ) (ω : Ω) :
    S.B (((i + 1 : ℕ) : ℝ) / lvlN K) ω = S.B (i / lvlN K) ω + dB S K i ω := by
  unfold dB
  push_cast
  ring

/-- `𝔼[M_{i+1} B_{t_{i+1}} | 𝔽_{t_i}] = M_i B_{t_i}`: the martingale is strongly orthogonal to the
Brownian grid. -/
lemma a3P_condExp (K i : ℕ) :
    P[a3P S K (i + 1) | S.filtration (i / lvlN K)] =ᵐ[P] a3P S K i := by
  have hle := S.filtration.le ((i : ℝ) / lvlN K)
  set c : ℝ := -(a3A K (i + 1) * detW K i) with hc
  have hMc : MemLp (a3Mc S K i) 2 P := memLp_a3Mc S K i
  have hBi : MemLp (S.B (i / lvlN K)) 2 P := memLp_B S _
  have hd : MemLp (dB S K i) 2 P := memLp_dB S K i
  have hq : MemLp (fun ω => |dB S K i ω| - a3m S K i) 2 P := (hd.abs).sub (memLp_const _)
  have mMc : StronglyMeasurable[S.filtration ((i : ℝ) / lvlN K)] (a3Mc S K i) :=
    (measurable_a3Mc S K i).stronglyMeasurable
  have mBi : StronglyMeasurable[S.filtration ((i : ℝ) / lvlN K)]
      (fun ω => c * S.B (i / lvlN K) ω) :=
    ((measurable_B_filtration S le_rfl).const_mul c).stronglyMeasurable
  -- the four terms
  have iT1 : Integrable (a3P S K i) P := integrable_a3P S K i
  have iT2 : Integrable (a3Mc S K i * dB S K i) P := hMc.integrable_mul hd
  have iT3 : Integrable ((fun ω => c * S.B (i / lvlN K) ω)
      * fun ω => |dB S K i ω| - a3m S K i) P := (hBi.const_mul c).integrable_mul hq
  have iT4 : Integrable (c • fun ω => (|dB S K i ω| - a3m S K i) * dB S K i ω) P :=
    (integrable_abs_sub_mul_dB S K i).smul c
  have heq : a3P S K (i + 1) = a3P S K i + (a3Mc S K i * dB S K i
      + ((fun ω => c * S.B (i / lvlN K) ω) * (fun ω => |dB S K i ω| - a3m S K i)
        + c • fun ω => (|dB S K i ω| - a3m S K i) * dB S K i ω)) := by
    funext ω
    simp only [a3P, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [a3Mc_succ, B_succ, hc]
    ring
  have hA := condExp_add iT1 (iT2.add (iT3.add iT4)) (S.filtration ((i : ℝ) / lvlN K))
  have hB := condExp_add iT2 (iT3.add iT4) (S.filtration ((i : ℝ) / lvlN K))
  have hC := condExp_add iT3 iT4 (S.filtration ((i : ℝ) / lvlN K))
  have e1 : P[a3P S K i | S.filtration ((i : ℝ) / lvlN K)] = a3P S K i :=
    condExp_of_stronglyMeasurable hle
      ((measurable_a3Mc S K i).mul (measurable_B_filtration S le_rfl)).stronglyMeasurable iT1
  have e2 := condExp_mul_of_stronglyMeasurable_left mMc iT2 (hd.integrable one_le_two)
  have e3 := condExp_mul_of_stronglyMeasurable_left mBi iT3 (hq.integrable one_le_two)
  have e4 := condExp_smul (μ := P) c
    (fun ω => (|dB S K i ω| - a3m S K i) * dB S K i ω)
    (S.filtration ((i : ℝ) / lvlN K))
  rw [heq]
  filter_upwards [hA, hB, hC, e2, e3, e4, condExp_dB S K i, condExp_abs_dB_sub S K i,
    condExp_abs_dB_sub_mul S K i] with ω hA hB hC e2 e3 e4 z1 z2 z3
  rw [hA, Pi.add_apply, hB, Pi.add_apply, hC, Pi.add_apply, e1, e2, e3, e4, Pi.mul_apply,
    Pi.mul_apply, Pi.smul_apply, z1, z2, z3]
  simp

/-- The forward component `X_i = -1 - S_i` of the solution of the scheme on `π_{N_K}`. -/
def a3TX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 1 := fun i ω => (-1 - a3S S K i ω) • dcE

/-- The backward component `Y_i = A_i X_i + B_i`. -/
def a3TY (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 1 :=
  fun i ω => (a3A K i * (-1 - a3S S K i ω) + a3B S K i) • dcE

/-- The martingale component `M_i`. -/
def a3TM (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 1 := fun i ω => a3Mc S K i ω • dcE

/-- The solution `(X, Y, 0, M)` of the scheme on `π_{N_K}`. -/
def a3Tuple (K : ℕ) : Tuple Ω 1 1 1 (64 ^ K) :=
  ⟨a3TX S K, a3TY S K, fun _ _ => 0, a3TM S K⟩

lemma smul_dcE_apply (a : ℝ) (k : Fin 1) : (a • dcE) k = a := by
  fin_cases k; simp [dcE]

lemma smul_E00_apply (a : ℝ) (k : Fin 1 × Fin 1) : (a • E00) k = a := by
  obtain ⟨i, j⟩ := k
  fin_cases i; fin_cases j; simp [E00]

lemma outer_smul_dcE (a : ℝ) (w : Vec 1) : Mat.outer (a • dcE) w = (a * w 0) • E00 := by
  ext ⟨i, j⟩
  fin_cases i; fin_cases j
  simp [Mat.outer_apply, dcE, E00]

lemma a3TM_martingale (K : ℕ) : IsGridMartingale P S.filtration 1 (64 ^ K) (a3TM S K) where
  adapted i := by
    rw [gridTime_lvl]
    exact ((measurable_a3Mc S K i).smul_const dcE).stronglyMeasurable
  integrable i := ((memLp_a3Mc S K i).integrable one_le_two).smul_const dcE
  condExp_succ i := by
    rw [gridTime_lvl]
    refine condExp_euclidean_ae_eq
      (((memLp_a3Mc S K i.succ).integrable one_le_two).smul_const dcE) fun k => ?_
    have e1 : (fun ω => a3TM S K i.succ ω k) = a3Mc S K (i + 1) := by
      funext ω; simp only [a3TM, smul_dcE_apply, Fin.val_succ]
    have e2 : (fun ω => a3TM S K i.castSucc ω k) = a3Mc S K i := by
      funext ω; simp only [a3TM, smul_dcE_apply, Fin.val_castSucc]
    rw [e1, e2]
    exact a3Mc_condExp S K i

lemma a3_outer (K : ℕ) (i : Fin (64 ^ K + 1)) :
    (fun ω => Mat.outer (a3TM S K i ω) (S.gridW 1 (64 ^ K) i ω))
      = fun ω => a3P S K i ω • E00 := by
  funext ω
  change Mat.outer (a3Mc S K i ω • dcE) (S.W (gridTime 1 (64 ^ K) i) ω) = _
  rw [outer_smul_dcE, gridTime_lvl]
  rfl

lemma a3TM_orthogonal (K : ℕ) :
    StronglyOrthogonal P S.filtration 1 (64 ^ K) (a3TM S K) (S.gridW 1 (64 ^ K)) where
  adapted i := by
    rw [a3_outer, gridTime_lvl]
    exact (((measurable_a3Mc S K i).mul (measurable_B_filtration S le_rfl)).smul_const
      E00).stronglyMeasurable
  integrable i := by
    rw [a3_outer]
    exact (integrable_a3P S K i).smul_const E00
  condExp_succ i := by
    rw [a3_outer, a3_outer, gridTime_lvl]
    refine condExp_euclidean_ae_eq ((integrable_a3P S K i.succ).smul_const E00) fun k => ?_
    have e1 : (fun ω => (a3P S K i.succ ω • E00) k) = a3P S K (i + 1) := by
      funext ω; simp only [smul_E00_apply, Fin.val_succ]
    have e2 : (fun ω => (a3P S K i.castSucc ω • E00) k) = a3P S K i := by
      funext ω; simp only [smul_E00_apply, Fin.val_castSucc]
    rw [e1, e2]
    exact a3P_condExp S K i

lemma mulVec_smul_identity (a : ℝ) (w : Vec 1) :
    Mat.mulVec (a • Mat.identity 1) w = (a * w 0) • dcE := by
  ext k
  fin_cases k
  simp [Mat.mulVec_apply, Mat.identity, dcE]

lemma clip_of_le_neg_one {x : ℝ} (h : x ≤ -1) : clip x = -1 := by
  unfold clip
  rw [min_eq_right (by linarith), max_eq_left h]

lemma a3Gen_σ_mk (K : ℕ) (ω : Ω) (t : ℝ) (x y : Vec 1) (μ : Measure (Triple 1 1 1)) :
    (a3Gen S K).σ ω t (Triple.mk x y 0) μ
      = (S.levelPart K ω t * clip (x 0)) • Mat.identity 1 := by
  simp [driftClip]

lemma a3Gen_f_mk (K : ℕ) (ω : Ω) (t : ℝ) (x y : Vec 1) (z : Mat 1 1)
    (μ : Measure (Triple 1 1 1)) : (a3Gen S K).f ω t (Triple.mk x y z) μ = x := by
  simp [driftClip]

/-- On the grid `π_{N_K}`, `K ≥ 1`, the tuple `(X, Y, 0, M)` is a solution of the scheme (2.1)
for `a3Gen S K`, the initial value `-1` and the Brownian driver. -/
theorem a3Tuple_isSolution {K : ℕ} (hK : 1 ≤ K) :
    IsSolution P S.filtration 1 (64 ^ K) (fun _ => a3X0) (a3Gen S K) (S.gridW 1 (64 ^ K))
      (a3Tuple S K) := by
  have hc : ∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] (U : Fin k → E),
      GridAdaptedL2 P S.filtration 1 (64 ^ K) (fun i (_ : Ω) => U i) :=
    fun U i => ⟨stronglyMeasurable_const, memLp_const (U i)⟩
  refine ⟨⟨fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, hc (fun _ => 0), fun i => ⟨?_, ?_⟩,
    ae_of_all _ fun ω => ?_, a3TM_martingale S K, a3TM_orthogonal S K⟩, ?_⟩
  · rw [gridTime_lvl]
    exact ((measurable_const.sub (measurable_a3S S K i)).smul_const dcE).stronglyMeasurable
  · exact (memLp_top_const dcE).smul ((memLp_const (-1)).sub (memLp_a3S S K i))
  · rw [gridTime_lvl]
    exact ((((measurable_const.sub (measurable_a3S S K i)).const_mul _).add_const
      _).smul_const dcE).stronglyMeasurable
  · exact (memLp_top_const dcE).smul
      ((((memLp_const (-1)).sub (memLp_a3S S K i)).const_mul _).add (memLp_const _))
  · rw [gridTime_lvl]
    exact ((measurable_a3Mc S K i).smul_const dcE).stronglyMeasurable
  · exact (memLp_top_const dcE).smul (memLp_a3Mc S K i)
  · simp [a3Tuple, a3TM, a3Mc]
  · have hΘ : ∀ (i : Fin (64 ^ K)) (ω : Ω), (a3Tuple S K).Θ i ω
        = Triple.mk ((-1 - a3S S K i ω) • dcE)
          ((a3A K i * (-1 - a3S S K i ω) + a3B S K i) • dcE) 0 := fun _ _ => rfl
    have hτ : stepSize 1 (64 ^ K) = 1 / lvlN K := by unfold stepSize; rw [lvlN_cast]
    refine
      { forward := fun i => ae_of_all _ fun ω => ?_
        backward := fun i => ae_of_all _ fun ω => ?_
        initial := ae_of_all _ fun ω => ?_
        terminal := ae_of_all _ fun ω => ?_ }
    · have hinc : increment (a3Tuple S K).X i ω
          = (-(detW K i * |dB S K i ω|)) • dcE := by
        rw [increment_apply]
        change (-1 - a3S S K (i + 1) ω) • dcE - (-1 - a3S S K i ω) • dcE = _
        rw [a3S_succ, ← sub_smul]
        congr 1
        ring
      have hb : (a3Gen S K).b ω (gridTime 1 (64 ^ K) i) ((a3Tuple S K).Θ i ω)
          (law P ((a3Tuple S K).Θ i)) = 0 := by
        change gridDrive K (gridTime 1 (64 ^ K) i) • dcE = 0
        rw [gridTime_lvl, gridDrive_grid, zero_smul]
      rw [hb, hΘ, a3Gen_σ_mk, mulVec_smul_identity, increment_gridW_lvl, hinc, smul_zero,
        zero_add, smul_dcE_apply, clip_of_le_neg_one (by linarith [a3S_nonneg S K i ω]),
        gridTime_lvl]
      congr 1
      have := levelPart_mul_dB S hK i ω
      linarith
    · have hinc : increment (a3Tuple S K).Y i ω
          = (a3A K (i + 1) * (-1 - a3S S K (i + 1) ω) + a3B S K (i + 1)) • dcE
            - (a3A K i * (-1 - a3S S K i ω) + a3B S K i) • dcE := by
        rw [increment_apply]; rfl
      have hincM : increment (a3Tuple S K).M i ω
          = a3Mc S K (i + 1) ω • dcE - a3Mc S K i ω • dcE := by
        rw [increment_apply]; rfl
      have hZ : (a3Tuple S K).Z i ω = 0 := rfl
      rw [hinc, hincM, hΘ, a3Gen_f_mk, hZ, Mat.mulVec_zero_left, hτ, a3S_succ, a3Mc_succ,
        a3A_succ K i, a3B_succ S K i.isLt]
      module
    · simp [a3Tuple, a3TX, a3S, a3X0]
    · change (a3A K (64 ^ K) * (-1 - a3S S K (64 ^ K) ω) + a3B S K (64 ^ K)) • dcE
        = (-1 - a3S S K (64 ^ K) ω) • dcE
      rw [a3A_last, a3B_last]
      congr 1
      ring

end Scheme

/-! ### Bounds on the differences -/

section Bounds

variable (S : BrownianSetting P 1)

/-- The mean `∑_l e_l 𝔼|ΔB_l|` of the sum of all kicks. -/
def a3mu (K : ℕ) : ℝ := ∑ l ∈ Finset.range (64 ^ K), detW K l * a3m S K l

/-- The sum `∑_l e_l` of the weights. -/
def a3Wt (K : ℕ) : ℝ := ∑ l ∈ Finset.range (64 ^ K), detW K l

/-- The square `(1 + S_N)²`, which dominates the squared differences. -/
def a3v (K : ℕ) (ω : Ω) : ℝ := (1 + a3S S K (64 ^ K) ω) ^ 2

/-- The mean `𝔼(1 + S_N)²`. -/
def a3q (K : ℕ) : ℝ := ∫ ω, a3v S K ω ∂P

lemma a3m_nonneg (K l : ℕ) : 0 ≤ a3m S K l := integral_nonneg fun _ => abs_nonneg _

lemma a3mu_nonneg (K : ℕ) : 0 ≤ a3mu S K :=
  Finset.sum_nonneg fun l _ => mul_nonneg (detW_nonneg _ _) (a3m_nonneg S K l)

lemma a3Wt_nonneg (K : ℕ) : 0 ≤ a3Wt K := Finset.sum_nonneg fun _ _ => detW_nonneg _ _

lemma a3v_nonneg (K : ℕ) (ω : Ω) : 0 ≤ a3v S K ω := sq_nonneg _

/-- `0 ≤ ∑_{l<N} A_{l+1} c_l ≤ 2 ∑_{l<N} c_l` for nonnegative `c`. -/
lemma sum_a3A_bounds (K : ℕ) (c : ℕ → ℝ) (hc : ∀ l, 0 ≤ c l) :
    0 ≤ ∑ l ∈ Finset.range (64 ^ K), a3A K (l + 1) * c l ∧
      ∑ l ∈ Finset.range (64 ^ K), a3A K (l + 1) * c l
        ≤ 2 * ∑ l ∈ Finset.range (64 ^ K), c l := by
  constructor
  · refine Finset.sum_nonneg fun l hl => mul_nonneg ?_ (hc l)
    linarith [one_le_a3A K (show l + 1 ≤ 64 ^ K from Finset.mem_range.1 hl)]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (a3A_le_two K (l + 1)) (hc l)

lemma a3B_bounds (K i : ℕ) : -(2 * a3mu S K) ≤ a3B S K i ∧ a3B S K i ≤ 0 := by
  unfold a3B
  have h0 : 0 ≤ ∑ l ∈ Finset.Ico i (64 ^ K), a3A K (l + 1) * detW K l * a3m S K l :=
    Finset.sum_nonneg fun l hl => mul_nonneg (mul_nonneg
      (by linarith [one_le_a3A K (show l + 1 ≤ 64 ^ K from (Finset.mem_Ico.1 hl).2)])
      (detW_nonneg _ _)) (a3m_nonneg S K l)
  have h1 : ∑ l ∈ Finset.Ico i (64 ^ K), a3A K (l + 1) * detW K l * a3m S K l
      ≤ 2 * a3mu S K := by
    unfold a3mu
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_range.2 (Finset.mem_Ico.1 hl).2) fun l _ _ => by
          have := detW_nonneg K l
          have := a3m_nonneg S K l
          positivity)
    have hA := a3A_le_two K (l + 1)
    have hw := mul_nonneg (detW_nonneg K l) (a3m_nonneg S K l)
    nlinarith
  constructor <;> linarith

lemma a3Mc_bounds (K : ℕ) (ω : Ω) :
    -(2 * a3S S K (64 ^ K) ω) ≤ a3Mc S K (64 ^ K) ω ∧
      a3Mc S K (64 ^ K) ω ≤ 2 * a3mu S K := by
  have e : a3Mc S K (64 ^ K) ω
      = -(∑ l ∈ Finset.range (64 ^ K), a3A K (l + 1) * (detW K l * |dB S K l ω|))
        + ∑ l ∈ Finset.range (64 ^ K), a3A K (l + 1) * (detW K l * a3m S K l) := by
    unfold a3Mc
    rw [neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨a1, a2⟩ := sum_a3A_bounds K (fun l => detW K l * |dB S K l ω|)
    fun l => mul_nonneg (detW_nonneg _ _) (abs_nonneg _)
  obtain ⟨b1, b2⟩ := sum_a3A_bounds K (fun l => detW K l * a3m S K l)
    fun l => mul_nonneg (detW_nonneg _ _) (a3m_nonneg S K l)
  rw [e]
  constructor
  · have : ∑ l ∈ Finset.range (64 ^ K), detW K l * |dB S K l ω| = a3S S K (64 ^ K) ω := rfl
    linarith
  · have : ∑ l ∈ Finset.range (64 ^ K), detW K l * a3m S K l = a3mu S K := rfl
    linarith

lemma a3_δX (K : ℕ) (i : Fin (64 ^ K + 1)) (ω : Ω) :
    a3X K (gridTime 1 (64 ^ K) i) ω - (a3Tuple S K).X i ω
      = (a3h K (gridTime 1 (64 ^ K) i) + 1 + a3S S K i ω) • dcE := by
  change a3h K _ • dcE - (-1 - a3S S K i ω) • dcE = _
  rw [← sub_smul]
  congr 1
  ring

lemma a3_δY (K : ℕ) (i : Fin (64 ^ K + 1)) (ω : Ω) :
    a3Y K (gridTime 1 (64 ^ K) i) ω - (a3Tuple S K).Y i ω
      = (a3Yc K (gridTime 1 (64 ^ K) i)
        - (a3A K i * (-1 - a3S S K i ω) + a3B S K i)) • dcE := by
  change a3Yc K _ • dcE - (a3A K i * (-1 - a3S S K i ω) + a3B S K i) • dcE = _
  rw [← sub_smul]

lemma enorm_sq_smul_dcE (a : ℝ) : ‖a • dcE‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [enorm_smul_dcE, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

lemma a3_δX_le (K : ℕ) (i : Fin (64 ^ K + 1)) (ω : Ω) :
    ‖a3X K (gridTime 1 (64 ^ K) i) ω - (a3Tuple S K).X i ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (a3v S K ω) := by
  rw [a3_δX, enorm_sq_smul_dcE]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold a3v
  have h1 := a3h_nonpos K (gridTime 1 (64 ^ K) i)
  have h2 := neg_one_le_a3h K (gridTime 1 (64 ^ K) i)
  have h3 := a3S_nonneg S K i ω
  have h4 := a3S_mono S K (show (i : ℕ) ≤ 64 ^ K from Nat.lt_succ_iff.1 i.isLt) ω
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

lemma a3_δY_le (K : ℕ) (i : Fin (64 ^ K + 1)) (ω : Ω) :
    ‖a3Y K (gridTime 1 (64 ^ K) i) ω - (a3Tuple S K).Y i ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (18 * a3v S K ω + 8 * a3mu S K ^ 2) := by
  rw [a3_δY, enorm_sq_smul_dcE]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold a3v
  have hi : (i : ℕ) ≤ 64 ^ K := Nat.lt_succ_iff.1 i.isLt
  have hY := abs_le.1 (abs_a3Yc_le K (gridTime_one_nonneg (64 ^ K) i))
  have hA1 := one_le_a3A K hi
  have hA2 := a3A_le_two K i
  have hS0 := a3S_nonneg S K i ω
  have hS1 := a3S_mono S K hi ω
  obtain ⟨hB1, hB2⟩ := a3B_bounds S K i
  have hμ := a3mu_nonneg S K
  have hAS : a3A K i * (1 + a3S S K i ω) ≤ 2 * (1 + a3S S K (64 ^ K) ω) := by nlinarith
  have hAS0 : 0 ≤ a3A K i * (1 + a3S S K i ω) := mul_nonneg (by linarith) (by linarith)
  have e : a3Yc K (gridTime 1 (64 ^ K) i) - (a3A K i * (-1 - a3S S K i ω) + a3B S K i)
      = a3Yc K (gridTime 1 (64 ^ K) i) + a3A K i * (1 + a3S S K i ω) - a3B S K i := by ring
  rw [e]
  have hsq := sq_le_sq' (a := a3Yc K (gridTime 1 (64 ^ K) i) + a3A K i * (1 + a3S S K i ω)
      - a3B S K i) (b := 3 * (1 + a3S S K (64 ^ K) ω) + 2 * a3mu S K)
    (by linarith [hY.1]) (by linarith [hY.2])
  nlinarith [sq_nonneg (3 * (1 + a3S S K (64 ^ K) ω) - 2 * a3mu S K)]

lemma a3_M_le (K : ℕ) (ω : Ω) :
    ‖(a3Tuple S K).M (Fin.last (64 ^ K)) ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (8 * a3v S K ω + 8 * a3mu S K ^ 2) := by
  change ‖a3Mc S K (64 ^ K) ω • dcE‖ₑ ^ 2 ≤ _
  rw [enorm_sq_smul_dcE]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold a3v
  obtain ⟨h1, h2⟩ := a3Mc_bounds S K ω
  have hS := a3S_nonneg S K (64 ^ K) ω
  have hμ := a3mu_nonneg S K
  have hsq := sq_le_sq' (a := a3Mc S K (64 ^ K) ω)
    (b := 2 * a3S S K (64 ^ K) ω + 2 * a3mu S K) (by linarith) (by linarith)
  nlinarith [sq_nonneg (2 * a3S S K (64 ^ K) ω - 2 * a3mu S K)]

lemma integrable_a3v (K : ℕ) : Integrable (a3v S K) P :=
  ((memLp_const (1 : ℝ)).add (memLp_a3S S K (64 ^ K))).integrable_sq

lemma lintegral_affine_a3v (K : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (a * a3v S K ω + b) ∂P = ENNReal.ofReal (a * a3q S K + b) := by
  have i1 : Integrable (fun ω => a * a3v S K ω) P := (integrable_a3v S K).const_mul a
  have i2 : Integrable (fun _ : Ω => b) P := integrable_const b
  have i3 : Integrable (fun ω => a * a3v S K ω + b) P := i1.add i2
  rw [← ofReal_integral_eq_lintegral_ofReal i3
    (ae_of_all _ fun ω => add_nonneg (mul_nonneg ha (a3v_nonneg S K ω)) hb)]
  congr 1
  rw [integral_add i1 i2, integral_const_mul, integral_const]
  simp [a3q]

lemma integral_dB_sq (K l : ℕ) : ∫ ω, dB S K l ω ^ 2 ∂P = 1 / lvlN K := by
  obtain ⟨hs, hst⟩ := dB_times K l
  have h := S.integral_increment_sq 0 hs hst
  unfold dB BrownianSetting.B
  rw [h]
  ring

/-- `𝔼|ΔB_l| ≤ τ_N^{1/2}`. -/
lemma a3m_le (K l : ℕ) : a3m S K l ≤ Real.sqrt (1 / lvlN K) := by
  have hnn : 0 ≤ ∫ ω, (|dB S K l ω| - a3m S K l) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  have i1 : Integrable (fun ω => dB S K l ω ^ 2) P := (memLp_dB S K l).integrable_sq
  have i2 : Integrable (fun ω => 2 * a3m S K l * |dB S K l ω|) P :=
    (integrable_abs_dB S K l).const_mul _
  have e1 : (fun ω => (|dB S K l ω| - a3m S K l) ^ 2)
      = fun ω => dB S K l ω ^ 2 - 2 * a3m S K l * |dB S K l ω| + a3m S K l ^ 2 := by
    funext ω
    rw [sub_sq, sq_abs]
    ring
  have hm : ∫ ω, |dB S K l ω| ∂P = a3m S K l := rfl
  have i3 : Integrable (fun ω => dB S K l ω ^ 2 - 2 * a3m S K l * |dB S K l ω|) P := i1.sub i2
  rw [e1, integral_add i3 (integrable_const _), integral_sub i1 i2, integral_dB_sq,
    integral_const_mul, integral_const, hm] at hnn
  simp only [probReal_univ, one_smul] at hnn
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma a3Wt_le (K' : ℕ) : a3Wt (K' + 1) ≤ ((16 * 32 ^ K' : ℕ) : ℝ) * lvlAmp (K' + 1) := by
  unfold a3Wt
  have hle : ∀ l, detW (K' + 1) l
      ≤ if l ∈ Finset.Ico (j0 (K' + 1)) (j0 (K' + 1) + 16 * 32 ^ K') then lvlAmp (K' + 1)
        else 0 := by
    intro l
    by_cases hmem : l ∈ Finset.Ico (j0 (K' + 1)) (j0 (K' + 1) + 16 * 32 ^ K')
    · rw [if_pos hmem]
      unfold detW levelWeight
      split_ifs <;> first | exact le_rfl | exact (lvlAmp_pos _).le
    · rw [if_neg hmem]
      unfold detW
      split_ifs with h1
      · unfold levelWeight
        split_ifs with h2
        · exfalso
          apply hmem
          rw [Finset.mem_Ico]
          refine ⟨h1, ?_⟩
          have e32 : 32 ^ (K' + 1) = 32 * 32 ^ K' := by ring
          have h32 : 32 ^ (K' + 1) ≤ 64 ^ (K' + 1) := Nat.pow_le_pow_left (by norm_num) _
          have := h2.1
          unfold j0
          omega
        · exact le_rfl
      · exact le_rfl
  refine (Finset.sum_le_sum fun l _ => hle l).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (lvlAmp_pos _).le
  have hcard : ((Finset.range (64 ^ (K' + 1))).filter
      (· ∈ Finset.Ico (j0 (K' + 1)) (j0 (K' + 1) + 16 * 32 ^ K'))).card
      ≤ (Finset.Ico (j0 (K' + 1)) (j0 (K' + 1) + 16 * 32 ^ K')).card :=
    Finset.card_le_card fun l hl => (Finset.mem_filter.1 hl).2
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  exact_mod_cast hcard

lemma a3Wt_mul_sqrt_le (K' : ℕ) :
    a3Wt (K' + 1) * Real.sqrt (1 / lvlN (K' + 1)) ≤ 2 ^ K' := by
  have h := mul_le_mul_of_nonneg_right (a3Wt_le K') (Real.sqrt_nonneg (1 / lvlN (K' + 1)))
  have hc := window_count K'
  have e : ((16 * 32 ^ K' : ℕ) : ℝ) * lvlAmp (K' + 1) * Real.sqrt (1 / lvlN (K' + 1))
      = 2 * (((8 * 32 ^ K' : ℕ) : ℝ) * lvlAmp (K' + 1) * Real.sqrt (1 / lvlN (K' + 1))) := by
    push_cast; ring
  rw [e, hc] at h
  linarith

lemma a3mu_le (K' : ℕ) : a3mu S (K' + 1) ≤ 2 ^ K' := by
  refine le_trans ?_ (a3Wt_mul_sqrt_le K')
  unfold a3mu a3Wt
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (a3m_le S (K' + 1) l) (detW_nonneg _ _)

lemma integral_a3S_sq_le (K' : ℕ) :
    ∫ ω, a3S S (K' + 1) (64 ^ (K' + 1)) ω ^ 2 ∂P ≤ (2 ^ K') ^ 2 := by
  have hpt : ∀ ω, a3S S (K' + 1) (64 ^ (K' + 1)) ω ^ 2
      ≤ a3Wt (K' + 1) * ∑ l ∈ Finset.range (64 ^ (K' + 1)),
          detW (K' + 1) l * dB S (K' + 1) l ω ^ 2 := by
    intro ω
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (64 ^ (K' + 1)))
      (fun l => Real.sqrt (detW (K' + 1) l))
      (fun l => Real.sqrt (detW (K' + 1) l) * |dB S (K' + 1) l ω|)
    have e1 : ∀ l, Real.sqrt (detW (K' + 1) l)
        * (Real.sqrt (detW (K' + 1) l) * |dB S (K' + 1) l ω|)
        = detW (K' + 1) l * |dB S (K' + 1) l ω| := fun l => by
      rw [← mul_assoc, Real.mul_self_sqrt (detW_nonneg _ l)]
    have e2 : ∀ l, Real.sqrt (detW (K' + 1) l) ^ 2 = detW (K' + 1) l :=
      fun l => Real.sq_sqrt (detW_nonneg _ l)
    have e3 : ∀ l, (Real.sqrt (detW (K' + 1) l) * |dB S (K' + 1) l ω|) ^ 2
        = detW (K' + 1) l * dB S (K' + 1) l ω ^ 2 := fun l => by
      rw [mul_pow, e2, sq_abs]
    simp only [e1, e2, e3] at h
    exact h
  have iterm : ∀ l ∈ Finset.range (64 ^ (K' + 1)),
      Integrable (fun ω => detW (K' + 1) l * dB S (K' + 1) l ω ^ 2) P :=
    fun l _ => ((memLp_dB S (K' + 1) l).integrable_sq).const_mul _
  have hN := lvlN_pos (K' + 1)
  calc ∫ ω, a3S S (K' + 1) (64 ^ (K' + 1)) ω ^ 2 ∂P
      ≤ ∫ ω, a3Wt (K' + 1) * ∑ l ∈ Finset.range (64 ^ (K' + 1)),
          detW (K' + 1) l * dB S (K' + 1) l ω ^ 2 ∂P :=
        integral_mono (memLp_a3S S (K' + 1) _).integrable_sq
          ((integrable_finsetSum _ iterm).const_mul _) hpt
    _ = a3Wt (K' + 1) * (a3Wt (K' + 1) * (1 / lvlN (K' + 1))) := by
        rw [integral_const_mul, integral_finsetSum _ iterm]
        simp only [integral_const_mul, integral_dB_sq]
        rw [← Finset.sum_mul]
        rfl
    _ = (a3Wt (K' + 1) * Real.sqrt (1 / lvlN (K' + 1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
    _ ≤ (2 ^ K') ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (a3Wt_nonneg _) (Real.sqrt_nonneg _))
          (a3Wt_mul_sqrt_le K') 2

lemma a3q_le (K' : ℕ) : a3q S (K' + 1) ≤ 2 + 2 * (2 ^ K') ^ 2 := by
  have iS : Integrable (fun ω => a3S S (K' + 1) (64 ^ (K' + 1)) ω ^ 2) P :=
    (memLp_a3S S (K' + 1) _).integrable_sq
  have i2 : Integrable (fun ω => 2 * a3S S (K' + 1) (64 ^ (K' + 1)) ω ^ 2) P := iS.const_mul 2
  have i3 : Integrable (fun ω => 2 + 2 * a3S S (K' + 1) (64 ^ (K' + 1)) ω ^ 2) P :=
    (integrable_const (2 : ℝ)).add i2
  have h := integral_mono (integrable_a3v S (K' + 1)) i3 (fun ω => by
      simp only [a3v]
      nlinarith [sq_nonneg (1 - a3S S (K' + 1) (64 ^ (K' + 1)) ω)])
  rw [integral_add (integrable_const _) i2, integral_const_mul, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  have := integral_a3S_sq_le S K'
  unfold a3q
  linarith

lemma a3q_nonneg (K : ℕ) : 0 ≤ a3q S K := integral_nonneg fun ω => a3v_nonneg S K ω

end Bounds

/-! ### The inequality fails -/

section Refutation

variable (S : BrownianSetting P 1)

include S in
/-- `𝔼|G| ≤ 1` for a standard Gaussian `G`. -/
lemma gaussAbs_le_one : gaussAbs ≤ 1 := by
  obtain ⟨hs, hst⟩ := dB_times 0 0
  have h1 : ∫⁻ ω, ENNReal.ofReal |dB S 0 0 ω| ∂P = gaussAbs := by
    unfold dB
    rw [S.lintegral_abs_increment hs hst]
    have e : ((0 : ℕ) + 1 : ℝ) / lvlN 0 - ((0 : ℕ) : ℝ) / lvlN 0 = 1 := by
      unfold lvlN; norm_num
    rw [e, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
  have h2 := lintegral_sq_le P (f := fun ω => ENNReal.ofReal |dB S 0 0 ω|)
    ((ENNReal.measurable_ofReal.comp (measurable_abs.comp (measurable_dB S 0 0))).aemeasurable)
  rw [measure_univ, one_mul, h1] at h2
  have h3 : ∫⁻ ω, ENNReal.ofReal |dB S 0 0 ω| ^ 2 ∂P = 1 := by
    have e : ∀ ω, ENNReal.ofReal |dB S 0 0 ω| ^ 2 = ENNReal.ofReal (dB S 0 0 ω ^ 2) := fun ω => by
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp only [e]
    rw [lintegral_dB_sq]
    unfold lvlN
    norm_num
  rw [h3] at h2
  by_contra hlt
  rw [not_le] at hlt
  have h4 : gaussAbs ≤ gaussAbs ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left' hlt.le
  exact absurd (h4.trans h2) (not_le.2 hlt)

omit [IsProbabilityMeasure P] in
lemma sum_mul_stepSize_le {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ i, f i ≤ b) : ∑ i : Fin N, f i * ENNReal.ofReal (stepSize 1 N) ≤ b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ i : Fin N, f i * ENNReal.ofReal (stepSize 1 N)
      ≤ ∑ _i : Fin N, b * ENNReal.ofReal (stepSize 1 N) :=
        Finset.sum_le_sum fun i _ => mul_le_mul' (h i) le_rfl
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
          ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        unfold stepSize
        rw [mul_one_div_cancel hN'.ne', ENNReal.ofReal_one, mul_one]

/-- On the grid of level `K' + 1`, the mean square of the difference of the forward components
at the terminal time is at least `(2^{K'-1} 𝔼|G|)²`. -/
lemma a3_meanSq_last_ge (K' : ℕ) :
    (ENNReal.ofReal (2 ^ K' / 2) * gaussAbs) ^ 2
      ≤ meanSq P (fun ω => a3X (K' + 1)
          (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1)))) ω
          - (a3Tuple S (K' + 1)).X (Fin.last (64 ^ (K' + 1))) ω) := by
  have hpos : ∀ ω, 0 ≤ a3h (K' + 1) (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1))))
      + 1 + a3S S (K' + 1) (64 ^ (K' + 1)) ω := fun ω => by
    linarith [neg_one_le_a3h (K' + 1) (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1)))),
      a3S_nonneg S (K' + 1) (64 ^ (K' + 1)) ω]
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ K'), (1 : ℝ≥0∞)
      * ENNReal.ofReal (lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal (a3h (K' + 1) (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1))))
        + 1 + a3S S (K' + 1) (64 ^ (K' + 1)) ω) := fun ω => by
    simp only [one_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (lvlAmp_pos _).le (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := window_sum_le_detW S K' ω
    have h2 : ∑ l ∈ Finset.Ico (j0 (K' + 1)) (64 ^ (K' + 1)),
        detW (K' + 1) l * |dB S (K' + 1) l ω| ≤ a3S S (K' + 1) (64 ^ (K' + 1)) ω :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_range.2 (Finset.mem_Ico.1 hl).2)
        fun _ _ _ => mul_nonneg (detW_nonneg _ _) (abs_nonneg _)
    linarith [neg_one_le_a3h (K' + 1) (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1))))]
  have h1 := (lintegral_window S K' (F := fun _ => 1) measurable_const).symm.trans_le
    (lintegral_mono hpt)
  rw [lintegral_const, measure_univ, mul_one, mul_one] at h1
  have hmeas : Measurable fun ω => ENNReal.ofReal
      (a3h (K' + 1) (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1))))
        + 1 + a3S S (K' + 1) (64 ^ (K' + 1)) ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_a3S S _ _).mono (S.filtration.le _) le_rfl))
  have h2 := lintegral_sq_le P hmeas.aemeasurable
  rw [measure_univ, one_mul] at h2
  refine (pow_le_pow_left₀ bot_le h1 2).trans (h2.trans (le_of_eq ?_))
  unfold meanSq
  refine lintegral_congr fun ω => ?_
  change _ = ‖a3X (K' + 1) (gridTime 1 (64 ^ (K' + 1)) (Fin.last (64 ^ (K' + 1)))) ω
    - (a3Tuple S (K' + 1)).X (Fin.last (64 ^ (K' + 1))) ω‖ₑ ^ 2
  rw [a3_δX, enorm_smul_dcE, Fin.val_last, abs_of_nonneg]
  simpa using hpos ω

/-- The inequality of Lemma A.3 fails for the solution of (1.1) and the solution of the scheme
of level `K' + 1`, for `ε₁ = g²/704`, `ε₂ = g²/32` with `g = 𝔼|G|`, once `K'` is large against
the constant `C`. -/
lemma a3_bound_fails (K' : ℕ) {C g : ℝ} (hC : 0 < C) (hg : 0 < g)
    (hg_eq : gaussAbs = ENNReal.ofReal g)
    (h1 : 70 * C * (1 / 8) ^ (K' + 1) ≤ g ^ 2 / 16)
    (h2 : 36 * (g ^ 2 / 704) + 2 * (g ^ 2 / 32) + 120 * C < g ^ 2 * (2 ^ K') ^ 2 / 16) :
    ¬ PaperSpec.AprioriTimeErrorBound P S.filtration 1 (64 ^ (K' + 1))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 4) (g ^ 2 / 704) (g ^ 2 / 32) C
      (a3Modulus (K' + 1)) (a3X (K' + 1)) (a3Y (K' + 1)) (fun _ _ => (0 : Mat 1 1))
      (a3Tuple S (K' + 1)) := by
  intro key
  unfold PaperSpec.AprioriTimeErrorBound at key
  dsimp only at key
  have hN1 : 1 ≤ 64 ^ (K' + 1) := Nat.one_le_pow _ _ (by norm_num)
  -- the real quantities
  set q := a3q S (K' + 1) with hq
  set μ := a3mu S (K' + 1) with hμ
  have hτ : stepSize 1 (64 ^ (K' + 1)) = 1 / lvlN (K' + 1) := by unfold stepSize; rw [lvlN_cast]
  have hs : Real.sqrt (stepSize 1 (64 ^ (K' + 1))) = (1 / 8) ^ (K' + 1) := by
    rw [hτ, sqrt_inv_lvlN]
  have hq0 : 0 ≤ q := a3q_nonneg S _
  have hμ0 : 0 ≤ μ := a3mu_nonneg S _
  have hqle : q ≤ 2 + 2 * (2 ^ K') ^ 2 := a3q_le S K'
  have hμle : μ ≤ 2 ^ K' := a3mu_le S K'
  have hμ2 : μ ^ 2 ≤ (2 ^ K') ^ 2 := pow_le_pow_left₀ hμ0 hμle 2
  have hg2 : 0 < g ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ (1 / 8) ^ (K' + 1) := by positivity
  have hs1 : (1 / 8 : ℝ) ^ (K' + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- the three bounds on the right side, as real numbers
  set r1 : ℝ := (18 * (g ^ 2 / 704) + g ^ 2 / 32) * q + 8 * (g ^ 2 / 704) * μ ^ 2 with hr1
  set r3 : ℝ := C * (1 / 8) ^ (K' + 1) * (27 * q + 16 * μ ^ 2) with hr3
  have hr1' : r1 ≤ 36 * (g ^ 2 / 704) + 2 * (g ^ 2 / 32) + g ^ 2 * (2 ^ K') ^ 2 / 8 := by
    have a1 := mul_le_mul_of_nonneg_left hqle
      (by positivity : (0 : ℝ) ≤ 18 * (g ^ 2 / 704) + g ^ 2 / 32)
    have a2 := mul_le_mul_of_nonneg_left hμ2 (by positivity : (0 : ℝ) ≤ 8 * (g ^ 2 / 704))
    rw [hr1]
    linarith
  have hr3' : r3 ≤ 54 * C + g ^ 2 / 16 * (2 ^ K') ^ 2 := by
    have a1 : C * (1 / 8) ^ (K' + 1) * (27 * q + 16 * μ ^ 2)
        ≤ C * (1 / 8) ^ (K' + 1) * (54 + 70 * (2 ^ K') ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((2 : ℝ) ^ K'))
    have a3 : C * (1 / 8) ^ (K' + 1) ≤ C := by nlinarith
    rw [hr3]
    linarith
  have hr1nn : 0 ≤ r1 := by rw [hr1]; positivity
  have hr3nn : 0 ≤ r3 := by rw [hr3]; positivity
  have hreal : r1 + 66 * C + r3 < (2 ^ K' / 2 * g) ^ 2 := by
    have e : ((2 : ℝ) ^ K' / 2 * g) ^ 2 = g ^ 2 * (2 ^ K') ^ 2 / 4 := by ring
    rw [e]
    linarith
  have hDU : ENNReal.ofReal (r1 + 66 * C + r3)
      < (ENNReal.ofReal (2 ^ K' / 2) * gaussAbs) ^ 2 := by
    rw [hg_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
  have hsum : ENNReal.ofReal r1 + ENNReal.ofReal (66 * C) + ENNReal.ofReal r3
      = ENNReal.ofReal (r1 + 66 * C + r3) := by
    rw [← ENNReal.ofReal_add hr1nn (by positivity), ← ENNReal.ofReal_add (by positivity) hr3nn]
  have hZ : ∀ (i : Fin (64 ^ (K' + 1))) (ω : Ω),
      ‖zBar P S.filtration 1 (64 ^ (K' + 1)) (fun _ _ => (0 : Mat 1 1)) i ω
        - (a3Tuple S (K' + 1)).Z i ω‖ₑ ^ 2 = 0 := fun i ω => by
    simp [zBar_zero, a3Tuple]
  refine absurd (le_trans ?_ (key.trans (le_trans (add_le_add (add_le_add
    (?_ : _ ≤ ENNReal.ofReal r1) (?_ : _ ≤ ENNReal.ofReal (66 * C)))
    (?_ : _ ≤ ENNReal.ofReal r3)) (le_of_eq hsum)))) (not_le.2 hDU)
  · -- the left side
    refine le_trans ?_ le_self_add
    rw [ENNReal.ofReal_one, one_mul]
    simp only [toEuclideanLin_one_apply]
    exact a3_meanSq_last_ge S K'
  · -- the terms with `ε₁`, `ε₂`
    refine sum_mul_stepSize_le hN1 _ fun i => ?_
    refine le_trans (lintegral_mono fun ω => ?_) (le_of_eq (lintegral_affine_a3v S (K' + 1)
      (a := 18 * (g ^ 2 / 704) + g ^ 2 / 32) (b := 8 * (g ^ 2 / 704) * μ ^ 2)
      (by positivity) (by positivity)))
    rw [hZ, add_zero]
    refine le_trans (add_le_add (mul_le_mul' le_rfl (a3_δY_le S (K' + 1) i.castSucc ω))
      (mul_le_mul' le_rfl (a3_δX_le S (K' + 1) i.castSucc ω))) (le_of_eq ?_)
    have hv := a3v_nonneg S (K' + 1) ω
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · -- the term with `ω̄(τ)² + R_π`
    have hρ : a3Modulus (K' + 1) (ENNReal.ofReal (stepSize 1 (64 ^ (K' + 1)))) ^ 2 ≤ 64 := by
      calc a3Modulus (K' + 1) (ENNReal.ofReal (stepSize 1 (64 ^ (K' + 1)))) ^ 2 ≤ 8 ^ 2 := by
            gcongr; exact a3Modulus_le _ _
        _ = 64 := by norm_num
    rw [show (66 : ℝ) * C = C * 66 by ring, ENNReal.ofReal_mul hC.le]
    refine mul_le_mul_right ((add_le_add hρ (pathRegularity_a3_le S (K' + 1) _)).trans
      (le_of_eq ?_)) _
    rw [ENNReal.ofReal_ofNat]; norm_num
  · -- the term with `τ^{1/2}`
    have e : ENNReal.ofReal r3 = ENNReal.ofReal C
        * ENNReal.ofReal (Real.sqrt (stepSize 1 (64 ^ (K' + 1))))
        * (ENNReal.ofReal (19 * q + 8 * μ ^ 2) + ENNReal.ofReal (8 * q + 8 * μ ^ 2)) := by
      rw [hs, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity), hr3]
      congr 1
      ring
    rw [e]
    refine mul_le_mul_right (add_le_add ?_ ?_) _
    · refine sum_mul_stepSize_le hN1 _ fun i => ?_
      refine le_trans (lintegral_mono fun ω => ?_) (le_of_eq (lintegral_affine_a3v S (K' + 1)
        (a := 19) (b := 8 * μ ^ 2) (by norm_num) (by positivity)))
      rw [hZ, add_zero]
      refine le_trans (add_le_add (a3_δX_le S (K' + 1) i.castSucc ω)
        (a3_δY_le S (K' + 1) i.castSucc ω)) (le_of_eq ?_)
      have hv := a3v_nonneg S (K' + 1) ω
      rw [← ENNReal.ofReal_add hv (by positivity)]
      congr 1
      ring
    · unfold meanSq
      refine le_trans (lintegral_mono fun ω => a3_M_le S (K' + 1) ω)
        (le_of_eq (lintegral_affine_a3v S (K' + 1) (a := 8) (b := 8 * μ ^ 2)
          (by norm_num) (by positivity)))

/-- For `g > 0`, `C` and `c₀` there is `K'` with `70 C 8^{-(K'+1)} ≤ g²/16` and
`c₀ + 120 C < g² 4^{K'} / 16`. -/
lemma exists_a3_level {g : ℝ} (hg : 0 < g) (C c₀ : ℝ) :
    ∃ K' : ℕ, 70 * C * (1 / 8) ^ (K' + 1) ≤ g ^ 2 / 16 ∧
      c₀ + 120 * C < g ^ 2 * (2 ^ K') ^ 2 / 16 := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < g ^ 2 / (16 * (70 * (|C| + 1)))) (by norm_num : (1 / 8 : ℝ) < 1)
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (16 * (|c₀| + 120 * |C| + 1) / g ^ 2)
    (by norm_num : (1 : ℝ) < 4)
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · have hp : (1 / 8 : ℝ) ^ (max n₁ n₂ + 1) ≤ (1 / 8) ^ n₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp0 : (0 : ℝ) ≤ (1 / 8) ^ (max n₁ n₂ + 1) := by positivity
    have hC : C ≤ |C| := le_abs_self C
    have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * (70 * (|C| + 1)))).1 hn₁
    have habs := abs_nonneg C
    nlinarith
  · have h4 : (4 : ℝ) ^ n₂ ≤ 4 ^ max n₁ n₂ := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have e : ((2 : ℝ) ^ max n₁ n₂) ^ 2 = 4 ^ max n₁ n₂ := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    have h5 := (div_lt_iff₀ hg2).1 (hn₂.trans_le h4)
    have hc : c₀ ≤ |c₀| := le_abs_self c₀
    have hC : C ≤ |C| := le_abs_self C
    nlinarith

/-- Lemma A.3 as printed fails on the completed Wiener space with its augmented filtration. For
`ε₁ = g²/704`, `ε₂ = g²/32`, `g = 𝔼|G|`, and every `C`, there is a level `K` such that the
generator `a3Gen S K` satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2` and
(H.2), a deterministic triple solves (1.1), the scheme (2.1) has a solution on `π_{64^K}`, and
the inequality of the lemma fails for them. -/
theorem a_prior_time_error_admissible : ¬ PaperSpec.a_prior_time_error := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hg1 : gaussAbs ≤ 1 := gaussAbs_le_one S
  have hgtop : gaussAbs ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  have hg_eq : gaussAbs = ENNReal.ofReal gaussAbs.toReal := (ENNReal.ofReal_toReal hgtop).symm
  have hg : 0 < gaussAbs.toReal := ENNReal.toReal_pos gaussAbs_pos.ne' hgtop
  obtain ⟨C, hC, hall⟩ := h 1 1 one_pos one_pos 1 one_pos 1 1 0 (3 / 4) 2
    (gaussAbs.toReal ^ 2 / 704) (gaussAbs.toReal ^ 2 / 32) (by positivity) (by positivity)
  obtain ⟨K', hK1, hK2⟩ := exists_a3_level hg C
    (36 * (gaussAbs.toReal ^ 2 / 704) + 2 * (gaussAbs.toReal ^ 2 / 32))
  have key := hall 1 one_pos Ω P S (fun _ => a3X0) (a3Gen S (K' + 1))
    (a3Gen_assumptionH1 S (K' + 1)) (a3Modulus (K' + 1)) (a3Gen_timeRegularity S (K' + 1))
    (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) _ _ _ (a3Gen_solves S (K' + 1))
    (a3Tuple S (K' + 1)) (a3Tuple_isSolution S (by omega))
  exact a3_bound_fails S K' hC hg hg_eq hK1 hK2 key

end Refutation

/-! ### The setting -/

section Setting

variable (S : BrownianSetting P 1)

/-- The coefficients of `a3Gen S 1` are not adapted: `σ(·, 33/64, x = -1, y = z = 0, δ₀)` is
`-sgn⁺(B_{34/64} - B_{33/64}) / 2`, which no function measurable for `𝔽_{33/64}` equals almost
surely. -/
theorem not_a3Gen_isAdapted : ¬ (a3Gen S 1).IsAdapted S.filtration 1 := by
  intro h
  set t : ℝ := 33 / 64
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hm := (h.σ t ht (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := S.filtration t) (y := Triple.mk ((-1 : ℝ) • dcE) 0 0))
  have hF : Measurable[S.filtration t] fun ω =>
      -2 * ((a3Gen S 1).σ ω t (Triple.mk ((-1 : ℝ) • dcE) 0 0) (Measure.dirac 0)) (0, 0) :=
    (((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) :
      Mat 1 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hm.stronglyMeasurable).measurable).const_mul (-2)
  refine S.not_aeEq_incSign (s := t) (t := 34 / 64) (u := t) (by norm_num [t]) (by norm_num [t])
    le_rfl hF (ae_of_all _ fun ω => ?_)
  have hin : InLevel 1 t := ⟨le_rfl, by norm_num [lvlLo, t], by norm_num [lvlLo, t]⟩
  have hpart : S.levelPart 1 ω t = S.levelSign ω t := by
    unfold BrownianSetting.levelSign; rw [level_eq hin]
  have hσ : ((a3Gen S 1).σ ω t (Triple.mk ((-1 : ℝ) • dcE) 0 0) (Measure.dirac 0)) (0, 0)
      = -S.levelSign ω t := by
    rw [a3Gen_σ_mk, smul_dcE_apply, clip_of_le_neg_one le_rfl, hpart]
    simp [Mat.identity]
  simp only [hσ, t, levelSign_33]
  ring

/-- The counterexamples of this file lie in the paper's class. The space is complete, every `𝔽_t`
contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; for
every level `K ≥ 1` the coefficients of `a3Gen S K` are measurable jointly in `(ω, t, θ, μ)` and
satisfy (H.1) with the initial value `-1` and (H.2), a deterministic triple solves (1.1), the
Brownian grid is a driving martingale and the scheme (2.1) has a solution in `𝒮_N` on
`π_{64^K}`; the coefficients of level `1` are not adapted. The generator depends on the level:
the constant of Lemma A.3 comes before it. -/
theorem lemmaA3_printed_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ¬ (a3Gen S 1).IsAdapted S.filtration 1 ∧
      ∀ K : ℕ, 1 ≤ K →
        ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (a3Gen S K).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (a3Gen S K).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
            (a3Gen S K).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
          (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => (a3Gen S K).g p.1 p.2.1 p.2.2)) ∧
        AssumptionH1 P S.filtration 1 (fun _ => a3X0) (a3Gen S K) 1 1 0 (3 / 4) 2 ∧
        TimeRegularity P 1 (a3Gen S K) (a3Modulus K) ∧
        SolvesMVFBSDE S 1 (fun _ => a3X0) (a3Gen S K) (a3X K) (a3Y K) (fun _ _ => 0) ∧
        IsDrivingMartingale P S.filtration 1 (64 ^ K) (S.gridW 1 (64 ^ K)) ∧
        IsSolution P S.filtration 1 (64 ^ K) (fun _ => a3X0) (a3Gen S K)
          (S.gridW 1 (64 ^ K)) (a3Tuple S K) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    not_a3Gen_isAdapted S, fun K hK =>
      ⟨driftClip_jointlyMeasurable (S.measurable_levelPart K)
        (continuous_gridDrive K).measurable,
      a3Gen_assumptionH1 S K, a3Gen_timeRegularity S K, a3Gen_solves S K,
      S.isDrivingMartingale_gridW one_pos _, a3Tuple_isSolution S hK⟩⟩

end Setting

end MVFBSDE.Acceptance
