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

end MVFBSDE.Acceptance
