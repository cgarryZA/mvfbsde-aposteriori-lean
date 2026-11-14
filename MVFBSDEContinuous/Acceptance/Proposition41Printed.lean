/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4Printed
import MVFBSDEContinuous.Examples.DetectorDrive
import MVFBSDEContinuous.Examples.GatedGrowth

/-!
# Proposition 4.1 as printed

Proposition 4.1 (Proposition 4.2 of the journal version) bounds the distance between a solution
of (1.1) and every solution of the scheme (2.1) on `π_N`, for all large `N`, under (H.1) and
(H.2). (H.1) does not ask the coefficients to be adapted. This file refutes the statement as
printed, `PaperSpec.time_error`, on the completed Wiener space with its augmented filtration.

The generator is `detGen S = gatedGrowth S.levelSign detDrive detThrAt` in dimensions `n = 2`,
`m = d = 1`: the second forward component has the deterministic drift `detDrive` and the
diffusion coefficient `-c(ω, t) γ(θ_k - x₂)`, with `c = S.levelSign`, `k` the level of `t` and
`θ_k = -1 + detSum (⌊(k+1)/3⌋ + 2)`.

* The solution of (1.1) from `x₂ = -1` is deterministic, `x₂(t) = -1 + ∫_0^t detDrive`, with
  `Y = Z = 0`. For `t ≥ 1/2` it lies above every threshold, so the diffusion coefficient
  vanishes along it (`detGen_solves`).
* On the grid of `N = 64^{3J+2}` steps the Euler sums of `detDrive` stop at `detSum (J + 2)`, so
  the scheme reaches the window of level `3J + 2` at `x₂ = -1 + detSum (J + 2)`: above the
  thresholds of the earlier windows, where the field reads increments beyond the current step,
  and below the threshold of its own window by `4^{-(J+2)} / 4`. There the field reads the
  increment of the current step, the scheme has an adapted solution (`detTuple_isSolution`), and
  its second component moves down by at least `4^{-(J+2)} / 4` times `∑ 2^{-K} |ΔB|` over the odd
  steps of the window, whose mean is of order `2^J`.

So the left side of the bound is unbounded along these grids while the right side stays bounded.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The thresholds -/

/-- The threshold `θ_k = -1 + detSum (⌊(k+1)/3⌋ + 2)` of level `k`. -/
def detThr (k : ℕ) : ℝ := -1 + detSum ((k + 1) / 3 + 2)

/-- The threshold at time `t`: that of the level of `t`. -/
def detThrAt (t : ℝ) : ℝ := detThr (level t)

lemma detThrAt_nonpos (t : ℝ) : detThrAt t ≤ 0 := by
  unfold detThrAt detThr
  linarith [detSum_le ((level t + 1) / 3 + 2)]

lemma measurable_detThrAt : Measurable detThrAt :=
  (measurable_from_nat (f := detThr)).comp measurable_level

lemma hgV_one : hgV 1 = 1 := by simp [hgV]

lemma half_le_of_inLevel {k : ℕ} {t : ℝ} (h : InLevel k t) : 1 / 2 ≤ t := by
  have := lvlLo_strictMono.monotone h.1
  have e : lvlLo 1 = 1 / 2 := by norm_num [lvlLo]
  linarith [h.2.1]

section Instance

variable (S : BrownianSetting P 1)

/-- The generator of the counterexample: `gatedGrowth` with the field `S.levelSign`, the drift
`detDrive` and the thresholds `detThrAt`. -/
abbrev detGen : Generator Ω 2 1 1 := gatedGrowth S.levelSign detDrive detThrAt

/-- The initial value `(0, -1)`. -/
def detX0 : Vec 2 := (-1 : ℝ) • hgV

/-- `detGen S` satisfies (H.1) with the initial value `(0, -1)`, `G = (1 0)`, `α = 0`, `β₁ = 1`,
`β₂ = 0`, `L = 3`. -/
theorem detGen_assumptionH1 :
    AssumptionH1 P S.filtration 1 (fun _ => detX0) (detGen S) hgG 0 1 0 3 :=
  gatedGrowth_assumptionH1 S.measurable_levelSign (abs_levelSign_le_one S) detThrAt_nonpos P _ 1
    detX0

/-! ### (H.2) -/

/-- The modulus of `detGen S`: twice that of the field plus that of the drift. -/
def detGenModulus (h : ℝ≥0∞) : ℝ≥0∞ := levelModulus h + levelModulus h + detModulus h

lemma detGenModulus_mono : Monotone detGenModulus := fun _ _ h =>
  add_le_add (add_le_add (levelModulus_mono h) (levelModulus_mono h)) (detModulus_mono h)

lemma detGenModulus_zero : detGenModulus 0 = 0 := by
  simp [detGenModulus, levelModulus_zero, detModulus_zero]

lemma detGenModulus_continuousAt_zero : ContinuousAt detGenModulus 0 := by
  have h1 := levelModulus_continuousAt_zero
  have h2 := detModulus_continuousAt_zero
  unfold ContinuousAt at h1 h2 ⊢
  rw [detGenModulus_zero]
  rw [levelModulus_zero] at h1
  rw [detModulus_zero] at h2
  have h3 := (h1.add h1).add h2
  simp only [add_zero] at h3
  exact h3

lemma detGenModulus_le (h : ℝ≥0∞) : detGenModulus h ≤ 12 := by
  unfold detGenModulus
  calc levelModulus h + levelModulus h + detModulus h ≤ 4 + 4 + 4 :=
        add_le_add (add_le_add (levelModulus_le_four h) (levelModulus_le_four h))
          (detModulus_le_four h)
    _ = 12 := by norm_num

lemma levelSign_of_level_zero {ω : Ω} {t : ℝ} (h : level t = 0) : S.levelSign ω t = 0 := by
  unfold BrownianSetting.levelSign BrownianSetting.levelPart
  simp [h]

/-- Between two times of different levels the field vanishes somewhere. -/
lemma exists_levelSign_zero_between (ω : Ω) {t s : ℝ} (hts : t < s) (h : level t ≠ level s) :
    ∃ z, S.levelSign ω z = 0 ∧ t ≤ z ∧ z ≤ s := by
  by_cases h0 : level t = 0
  · exact ⟨t, levelSign_of_level_zero S h0, le_rfl, hts.le⟩
  · have hin := inLevel_level h0
    have hs : lvlLo (level t + 1) ≤ s := by
      by_contra hc
      exact h (level_eq ⟨hin.1, by linarith [hin.2.1], not_le.1 hc⟩).symm
    have hz : InLevel (level t + 1) (lvlLo (level t + 1)) :=
      ⟨by omega, le_rfl, lvlLo_strictMono (Nat.lt_succ_self _)⟩
    refine ⟨lvlLo (level t + 1), ?_, hin.2.2.le, hs⟩
    apply S.levelSign_eq_zero_of_tri
    rw [level_eq hz]
    exact tri_lvlLo (by omega)

/-- The oscillation in time of the gated field is at most twice the modulus of the field. -/
lemma ofReal_abs_gated_sub_le (ω : Ω) (t s x : ℝ) :
    ENNReal.ofReal |S.levelSign ω t * gate (detThrAt t) x - S.levelSign ω s * gate (detThrAt s) x|
      ≤ detGenModulus (ENNReal.ofReal |t - s|) := by
  have hle : levelModulus (ENNReal.ofReal |t - s|) + levelModulus (ENNReal.ofReal |t - s|)
      ≤ detGenModulus (ENNReal.ofReal |t - s|) := le_self_add
  refine le_trans ?_ hle
  have key : ∀ {t s : ℝ}, t < s → level t ≠ level s → ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      ENNReal.ofReal |S.levelSign ω t * a - S.levelSign ω s * b|
        ≤ levelModulus (ENNReal.ofReal |t - s|) + levelModulus (ENNReal.ofReal |t - s|) := by
    intro t s hts h a b ha hb
    obtain ⟨z, hz, h1, h2⟩ := exists_levelSign_zero_between S ω hts h
    have b1 : |S.levelSign ω t * a| ≤ |S.levelSign ω t - S.levelSign ω z| := by
      rw [hz, sub_zero, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ha
    have b2 : |S.levelSign ω s * b| ≤ |S.levelSign ω z - S.levelSign ω s| := by
      rw [hz, zero_sub, abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
    have d1 : |t - z| ≤ |t - s| := by
      rw [abs_sub_comm t z, abs_sub_comm t s, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    have d2 : |z - s| ≤ |t - s| := by
      rw [abs_sub_comm z s, abs_sub_comm t s, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    calc ENNReal.ofReal |S.levelSign ω t * a - S.levelSign ω s * b|
        ≤ ENNReal.ofReal (|S.levelSign ω t - S.levelSign ω z|
            + |S.levelSign ω z - S.levelSign ω s|) :=
          ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add b1 b2))
      _ = ENNReal.ofReal |S.levelSign ω t - S.levelSign ω z|
            + ENNReal.ofReal |S.levelSign ω z - S.levelSign ω s| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ levelModulus (ENNReal.ofReal |t - z|) + levelModulus (ENNReal.ofReal |z - s|) :=
          add_le_add (S.ofReal_abs_levelSign_sub_le ω t z) (S.ofReal_abs_levelSign_sub_le ω z s)
      _ ≤ _ := add_le_add (levelModulus_mono (ENNReal.ofReal_le_ofReal d1))
          (levelModulus_mono (ENNReal.ofReal_le_ofReal d2))
  by_cases h : level t = level s
  · have e : detThrAt t = detThrAt s := by unfold detThrAt; rw [h]
    rw [e, ← sub_mul, abs_mul]
    refine le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (abs_nonneg _) (abs_gate_le_one _ _))) ?_
    exact (S.ofReal_abs_levelSign_sub_le ω t s).trans le_self_add
  · have hne : t ≠ s := fun e => h (by rw [e])
    rcases lt_or_gt_of_ne hne with hts | hst
    · exact key hts h _ _ (abs_gate_le_one _ _) (abs_gate_le_one _ _)
    · have := key hst (Ne.symm h) _ _ (abs_gate_le_one (detThrAt s) x)
        (abs_gate_le_one (detThrAt t) x)
      rwa [abs_sub_comm, abs_sub_comm s t] at this

/-- `detGen S` satisfies (H.2) with the modulus `detGenModulus`. -/
theorem detGen_timeRegularity : TimeRegularity P 1 (detGen S) detGenModulus :=
  gatedGrowth_timeRegularity detGenModulus_mono detGenModulus_zero
    detGenModulus_continuousAt_zero
    (fun t s => (ofReal_abs_detDrive_sub_le t s).trans le_add_self)
    (fun ω t s x => ofReal_abs_gated_sub_le S ω t s x) P 1

/-! ### The solution of (1.1) -/

/-- The forward component `(0, -1 + ∫_0^t detDrive)` of the solution, the same for every sample
point. -/
def detX (t : ℝ) (_ : Ω) : Vec 2 := (-1 + detPrim t) • hgV

omit [MeasurableSpace Ω] in
lemma detX_apply_one (t : ℝ) (ω : Ω) : detX t ω 1 = -1 + detPrim t := by
  simp [detX, hgV]

/-- Along the solution the gated field vanishes: before `1/2` the field does, and from `1/2` on
the solution lies above every threshold. -/
lemma levelSign_mul_gate_detX (ω : Ω) (s : ℝ) :
    S.levelSign ω s * gate (detThrAt s) (-1 + detPrim s) = 0 := by
  by_cases h0 : level s = 0
  · rw [levelSign_of_level_zero S h0, zero_mul]
  · have hin := inLevel_level h0
    have := detSum_le_detPrim (j := (level s + 1) / 3 + 2) (by omega) (half_le_of_inLevel hin)
    rw [gate_eq_zero (by unfold detThrAt detThr; linarith), mul_zero]

lemma detGen_σ_sol (ω : Ω) (s : ℝ) (μ : Measure (Triple 2 1 1)) :
    (detGen S).σ ω s (tripleProcess detX (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
      (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω) μ = 0 := by
  simp only [gatedGrowth, tripleProcess, Triple.x_mk, Triple.z_mk, detX_apply_one]
  rw [levelSign_mul_gate_detX, neg_zero, zero_smul, leftMul_hgGt_zero, neg_zero, add_zero]

lemma abs_detX_coeff_le {t : ℝ} (ht : t ≤ 1) : |-1 + detPrim t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [detPrim_nonneg t, detPrim_le_one ht]

lemma inM2_detX : InM2 P S.filtration 1 (detX (Ω := Ω)) where
  adapted _ _ := stronglyMeasurable_const
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (((measurable_const.add detPrim_mono.measurable).comp measurable_snd).smul_const
      _).indicator (measurableSet_snd_Icc 1)
  sq_integrable := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, ‖detX (Ω := Ω) s ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ _ : Ω, ∫⁻ _ in Set.Icc (0 : ℝ) 1, 1 ∂volume ∂P := by
          refine lintegral_mono fun ω => setLIntegral_mono measurable_const fun s hs => ?_
          rw [detX, show hgV = e2 from rfl, enorm_smul_e2]
          exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (abs_detX_coeff_le hs.2))
      _ < ∞ := by
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul,
            measure_univ, mul_one]
          exact ENNReal.ofReal_lt_top

/-- The deterministic triple `X_t = (0, -1 + ∫_0^t detDrive)`, `Y = Z = 0` solves (1.1) for
`detGen S` with the initial value `(0, -1)`. -/
theorem detGen_solves :
    SolvesMVFBSDE S 1 (fun _ => detX0) (detGen S) detX (fun _ _ => 0) (fun _ _ => 0) := by
  have hσ0 : (fun s ω => (detGen S).σ ω s
      (tripleProcess detX (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess detX (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s))) = fun _ _ => 0 := by
    funext s ω; exact detGen_σ_sol S ω s _
  have hσmem : IsItoIntegrand P S.filtration 1 fun s ω => (detGen S).σ ω s
      (tripleProcess detX (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess detX (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s)) := by
    rw [hσ0]; exact isItoIntegrand_zero _ _
  have hZ : IsItoIntegrand P S.filtration 1 fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1) :=
    isItoIntegrand_zero _ _
  have hb : ∀ (ω : Ω) (s : ℝ) (μ : Measure (Triple 2 1 1)), (detGen S).b ω s
      (tripleProcess detX (fun (_ : ℝ) (_ : Ω) => (0 : Vec 1))
        (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) s ω) μ = detDrive s • hgV := by
    intro ω s μ
    simp [gatedGrowth, tripleProcess]
  refine
    { X_mem := inM2_detX S
      Y_mem := inM2_zero _ _
      Z_mem := hZ
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => ?_
      f_integrable := ae_of_all _ fun ω => ?_
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · simp only [hb]
    exact (integrableOn_detDrive_Icc 0 1).smul_const _
  · simp only [gatedGrowth]
    exact integrableOn_zero
  · filter_upwards [itoIntegral_ae_zero S hσmem (fun s ω => congrFun (congrFun hσ0 s) ω) t]
      with ω hω
    rw [hω]
    simp only [hb]
    rw [integral_smul_const]
    simp only [detX, detX0, detPrim, Pi.zero_apply, add_zero]
    module
  · filter_upwards [itoIntegral_ae_zero S hZ (fun _ _ => rfl) t,
      itoIntegral_ae_zero S hZ (fun _ _ => rfl) 1] with ω h1 h2
    rw [h1, h2]
    simp [gatedGrowth]

end Instance

/-! ### The solution of the scheme on the grid of level `3J + 2` -/

section Scheme

variable (S : BrownianSetting P 1)

/-- The weight of the step `i` of `π_{N_K}`: `levelWeight K i` from the window of level `K` on,
`0` before. -/
def detW (K i : ℕ) : ℝ := if j0 K ≤ i then levelWeight K i else 0

lemma detW_nonneg (K i : ℕ) : 0 ≤ detW K i := by
  unfold detW
  split_ifs
  · exact levelWeight_nonneg K i
  · exact le_rfl

/-- The second forward component of the solution of the scheme on `π_{N_K}`: the Euler recursion
with the drift `detDrive` and, from the window of level `K` on, the kick
`-e_i |ΔB_i| γ(θ_K - x_i)`. -/
def detPx (K : ℕ) : ℕ → Ω → ℝ
  | 0, _ => -1
  | i + 1, ω => detPx K i ω + detDrive (i / lvlN K) / lvlN K
      - detW K i * |dB S K i ω| * gate (detThr K) (detPx K i ω)

lemma detPx_succ (K i : ℕ) (ω : Ω) :
    detPx S K (i + 1) ω = detPx S K i ω + detDrive (i / lvlN K) / lvlN K
      - detW K i * |dB S K i ω| * gate (detThr K) (detPx S K i ω) := rfl

lemma measurable_detPx (K i : ℕ) : Measurable[S.filtration (i / lvlN K)] (detPx S K i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hle : (i : ℝ) / lvlN K ≤ ((i + 1 : ℕ) : ℝ) / lvlN K := div_lvlN_le (by omega)
    have hpx : Measurable[S.filtration (((i + 1 : ℕ) : ℝ) / lvlN K)] (detPx S K i) :=
      ih.mono (S.filtration.mono hle) le_rfl
    have h1 : ((i : ℝ) + 1) / lvlN K ≤ ((i + 1 : ℕ) : ℝ) / lvlN K := by
      push_cast; exact le_rfl
    have hdB : Measurable[S.filtration (((i + 1 : ℕ) : ℝ) / lvlN K)] (dB S K i) :=
      (measurable_B_filtration S h1).sub (measurable_B_filtration S hle)
    have hg : Measurable[S.filtration (((i + 1 : ℕ) : ℝ) / lvlN K)]
        (fun ω => gate (detThr K) (detPx S K i ω)) :=
      continuous_gate.measurable.comp (measurable_const.prodMk hpx)
    exact (hpx.add_const _).sub (((measurable_abs.comp hdB).const_mul _).mul hg)

lemma memLp_detPx (K i : ℕ) : MemLp (detPx S K i) 2 P := by
  induction i with
  | zero => exact memLp_const _
  | succ i ih =>
    have hm : Measurable (detPx S K i) :=
      (measurable_detPx S K i).mono (S.filtration.le _) le_rfl
    have hg : MemLp (fun ω => detW K i * |dB S K i ω|) 2 P :=
      ((memLp_dB S K i).abs).const_mul _
    have hT : MemLp (fun ω => detW K i * |dB S K i ω| * gate (detThr K) (detPx S K i ω)) 2 P := by
      refine hg.mono (hg.aestronglyMeasurable.mul (continuous_gate.measurable.comp
        (measurable_const.prodMk hm)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (by rw [Real.norm_eq_abs]; exact abs_gate_le_one _ _)
    exact (ih.add (memLp_const _)).sub hT

/-- Before the window of level `K` the component follows the Euler sums of `detDrive`. -/
lemma detPx_before (K : ℕ) (ω : Ω) : ∀ i, i ≤ j0 K →
    detPx S K i ω = -1 + (∑ l ∈ Finset.range i, detDrive (l / lvlN K)) / lvlN K := by
  intro i
  induction i with
  | zero => intro _; simp [detPx]
  | succ i ih =>
    intro hi
    have hw : detW K i = 0 := by unfold detW; rw [if_neg (by omega)]
    rw [detPx_succ, ih (by omega), hw, Finset.sum_range_succ]
    ring

lemma j0_cast (K : ℕ) : ((j0 K : ℕ) : ℝ) = lvlLo K * lvlN K := by
  have h32n : 32 ^ K ≤ 64 ^ K := Nat.pow_le_pow_left (by norm_num) K
  rw [lvlLo_mul_lvlN]
  unfold j0
  rw [Nat.cast_sub h32n]
  push_cast
  rfl

lemma half_le_lvlLo {K : ℕ} (hK : 1 ≤ K) : 1 / 2 ≤ lvlLo K := by
  have := lvlLo_strictMono.monotone hK
  have e : lvlLo 1 = 1 / 2 := by norm_num [lvlLo]
  linarith

/-- From `1/2` to the window of level `3J + 2`, on the grid of that level, the component rests at
`-1 + detSum (J + 2)`. -/
lemma detPx_plateau (J : ℕ) (ω : Ω) {i : ℕ} (hi : i ≤ j0 (3 * J + 2))
    (hhalf : lvlN (3 * J + 2) / 2 ≤ i) :
    detPx S (3 * J + 2) i ω = -1 + detSum (J + 2) := by
  have hN := lvlN_pos (3 * J + 2)
  have hn : lvlN (3 * J + 2) * (lvlLo (J + 2) - 1 / 2) ≤ i := by
    have := lvlLo_lt_one (J + 2)
    nlinarith
  rw [detPx_before S _ ω i hi, sum_detDrive_grid J i hn, mul_div_cancel_left₀ _ hN.ne']

/-- On the grid of level `3J + 2` the kick of the recursion is the diffusion term of `detGen S`:
before the window the gate is closed where the field does not vanish, and from the window on the
field reads the increment of the current step. -/
lemma detPx_kick (J i : ℕ) (ω : Ω) :
    detW (3 * J + 2) i * |dB S (3 * J + 2) i ω|
        * gate (detThr (3 * J + 2)) (detPx S (3 * J + 2) i ω)
      = S.levelSign ω (i / lvlN (3 * J + 2))
        * gate (detThrAt (i / lvlN (3 * J + 2))) (detPx S (3 * J + 2) i ω)
        * dB S (3 * J + 2) i ω := by
  have hK : 1 ≤ 3 * J + 2 := by omega
  have hN := lvlN_pos (3 * J + 2)
  have hj0 := j0_cast (3 * J + 2)
  rcases lt_or_ge i (j0 (3 * J + 2)) with hi | hi
  · have hw : detW (3 * J + 2) i = 0 := by unfold detW; rw [if_neg (by omega)]
    rw [hw, zero_mul, zero_mul]
    by_cases h0 : level (i / lvlN (3 * J + 2)) = 0
    · rw [levelSign_of_level_zero S h0, zero_mul, zero_mul]
    · have hin := inLevel_level h0
      have hlt : (i : ℝ) / lvlN (3 * J + 2) < lvlLo (3 * J + 2) := by
        rw [div_lt_iff₀ hN, ← hj0]
        exact_mod_cast hi
      have hkK : level (i / lvlN (3 * J + 2)) < 3 * J + 2 :=
        lvlLo_strictMono.lt_iff_lt.1 (lt_of_le_of_lt hin.2.1 hlt)
      have hhalf : lvlN (3 * J + 2) / 2 ≤ i := by
        have := half_le_of_inLevel hin
        rw [le_div_iff₀ hN] at this
        linarith
      have hpx := detPx_plateau S J ω hi.le hhalf
      have hthr : detThrAt (i / lvlN (3 * J + 2)) ≤ detPx S (3 * J + 2) i ω := by
        rw [hpx]
        unfold detThrAt detThr
        have := detSum_mono
          (show (level (i / lvlN (3 * J + 2)) + 1) / 3 + 2 ≤ J + 2 by omega)
        linarith
      rw [gate_eq_zero hthr, mul_zero, zero_mul]
  · have hw : detW (3 * J + 2) i = levelWeight (3 * J + 2) i := by unfold detW; rw [if_pos hi]
    have hmul := S.levelSign_mul_increment hK (j := i) (by unfold j0 at hi; exact hi) ω
    rw [hw]
    by_cases hz : levelWeight (3 * J + 2) i = 0
    · rw [hz, zero_mul] at hmul
      rw [hz, zero_mul, zero_mul]
      unfold dB
      rw [mul_right_comm, hmul, zero_mul]
    · have hcond : 2 * i < 2 * 64 ^ (3 * J + 2) - 32 ^ (3 * J + 2) := by
        by_contra hc
        apply hz
        unfold levelWeight
        rw [if_neg (fun h => hc h.1)]
      have h32n : 32 ^ (3 * J + 2) ≤ 64 ^ (3 * J + 2) := Nat.pow_le_pow_left (by norm_num) _
      have hin : InLevel (3 * J + 2) (i / lvlN (3 * J + 2)) := by
        refine ⟨hK, ?_, ?_⟩
        · rw [le_div_iff₀ hN, ← hj0]
          exact_mod_cast hi
        · rw [div_lt_iff₀ hN, lvlLo_succ_mul_lvlN]
          have h' : 32 ^ (3 * J + 2) ≤ 2 * 64 ^ (3 * J + 2) := by omega
          have : ((2 * i : ℕ) : ℝ) < ((2 * 64 ^ (3 * J + 2) - 32 ^ (3 * J + 2) : ℕ) : ℝ) := by
            exact_mod_cast hcond
          rw [Nat.cast_sub h'] at this
          push_cast at this
          linarith
      have hthr : detThrAt (i / lvlN (3 * J + 2)) = detThr (3 * J + 2) := by
        unfold detThrAt; rw [level_eq hin]
      rw [hthr]
      unfold dB at hmul ⊢
      rw [mul_right_comm (S.levelSign ω _), hmul]

/-- The opening `4^{-(J+2)} / 4` of the gate in the window of level `3J + 2`. -/
def detEta (J : ℕ) : ℝ := (1 / 4) ^ (J + 2) / 4

lemma detEta_pos (J : ℕ) : 0 < detEta J := by unfold detEta; positivity

lemma detEta_le_one (J : ℕ) : detEta J ≤ 1 := by
  unfold detEta
  have : (1 / 4 : ℝ) ^ (J + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma detDrive_grid_window {K i : ℕ} (hK : 1 ≤ K) (hi : j0 K ≤ i) :
    detDrive (i / lvlN K) = 0 := by
  refine detDrive_eq_zero_of_half_le ((half_le_lvlLo hK).trans ?_)
  rw [le_div_iff₀ (lvlN_pos K), ← j0_cast]
  exact_mod_cast hi

lemma half_le_j0 {K : ℕ} (hK : 1 ≤ K) : lvlN K / 2 ≤ ((j0 K : ℕ) : ℝ) := by
  rw [j0_cast]
  have := half_le_lvlLo hK
  have := lvlN_pos K
  nlinarith

/-- From the window of level `3J + 2` on, the component lies below `-1 + detSum (J + 2)` by at
least the opening of the gate times the sum of the kicks. -/
lemma detPx_window (J : ℕ) (ω : Ω) : ∀ n, j0 (3 * J + 2) ≤ n →
    detPx S (3 * J + 2) n ω ≤ -1 + detSum (J + 2)
      - detEta J * ∑ l ∈ Finset.Ico (j0 (3 * J + 2)) n,
          detW (3 * J + 2) l * |dB S (3 * J + 2) l ω| := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    exact (detPx_plateau S J ω le_rfl (half_le_j0 (by omega))).le
  | succ n hn ih =>
    have hs : 0 ≤ ∑ l ∈ Finset.Ico (j0 (3 * J + 2)) n,
        detW (3 * J + 2) l * |dB S (3 * J + 2) l ω| :=
      Finset.sum_nonneg fun l _ => mul_nonneg (detW_nonneg _ _) (abs_nonneg _)
    have hη := detEta_pos J
    have hpx : detPx S (3 * J + 2) n ω ≤ -1 + detSum (J + 2) := by nlinarith
    have hgate : detEta J ≤ gate (detThr (3 * J + 2)) (detPx S (3 * J + 2) n ω) := by
      refine le_gate (detEta_le_one J) ?_
      unfold detThr
      rw [show (3 * J + 2 + 1) / 3 + 2 = J + 2 + 1 by omega, detSum_succ (J + 2)]
      unfold detEta
      linarith
    have h0 : 0 ≤ detW (3 * J + 2) n * |dB S (3 * J + 2) n ω| :=
      mul_nonneg (detW_nonneg _ _) (abs_nonneg _)
    rw [detPx_succ, detDrive_grid_window (by omega) hn, zero_div, add_zero,
      Finset.sum_Ico_succ_top hn, mul_add]
    nlinarith

/-- The forward component `(0, x_i)` of the solution of the scheme on `π_{N_K}`. -/
def detTupleX (K : ℕ) : Fin (64 ^ K + 1) → Ω → Vec 2 := fun i ω => detPx S K i ω • e2

lemma detGen_b_y0 (ω : Ω) (t : ℝ) (x : Vec 2) (μ : Measure (Triple 2 1 1)) :
    (detGen S).b ω t (Triple.mk x 0 0) μ = detDrive t • e2 := by
  simp [gatedGrowth, hgV, e2]

lemma detGen_σ_y0 (ω : Ω) (t : ℝ) (x : Vec 2) (μ : Measure (Triple 2 1 1)) :
    (detGen S).σ ω t (Triple.mk x 0 0) μ
      = (-(S.levelSign ω t * gate (detThrAt t) (x 1))) • hgE := by
  simp [gatedGrowth, leftMul_hgGt_zero]

/-- On the grid of level `3J + 2` the tuple `((0, x_i), 0, 0, 0)` is a solution of the scheme
(2.1) for `detGen S`, the initial value `(0, -1)` and the Brownian driver. -/
theorem detTuple_isSolution (J : ℕ) :
    IsSolution P S.filtration 1 (64 ^ (3 * J + 2)) (fun _ => detX0) (detGen S)
      (S.gridW 1 (64 ^ (3 * J + 2)))
      (Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))) := by
  have hc : ∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] (U : Fin k → E),
      GridAdaptedL2 P S.filtration 1 (64 ^ (3 * J + 2)) (fun i (_ : Ω) => U i) :=
    fun U i => ⟨stronglyMeasurable_const, memLp_const (U i)⟩
  have h0 := MVFBSDE.zero_inSN (n := 2) (m := 1) (d := 1) P S.filtration 1 (64 ^ (3 * J + 2))
    (S.gridW 1 (64 ^ (3 * J + 2)))
  refine ⟨⟨fun i => ⟨?_, ?_⟩, hc (fun _ => 0), hc (fun _ => 0), h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩, ?_⟩
  · rw [gridTime_lvl]
    exact ((measurable_detPx S (3 * J + 2) i).smul_const e2).stronglyMeasurable
  · exact (memLp_top_const e2).smul (memLp_detPx S (3 * J + 2) i)
  · refine
      { forward := fun i => ae_of_all _ fun ω => ?_
        backward := fun i => ae_of_all _ fun ω => ?_
        initial := ae_of_all _ fun ω => ?_
        terminal := ae_of_all _ fun ω => rfl }
    · have hΘ : (Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0)
          (fun _ _ => (0 : Mat 1 1))).Θ i ω
          = Triple.mk (detPx S (3 * J + 2) i ω • e2) 0 0 := rfl
      have hkick := detPx_kick S J i ω
      have hstep := detPx_succ S (3 * J + 2) i ω
      have hx1 : (detPx S (3 * J + 2) i ω • e2) 1 = detPx S (3 * J + 2) i ω := by
        simp [e2_one]
      have hinc : increment (Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0)
          (fun _ _ => (0 : Mat 1 1))).X i ω
          = (detPx S (3 * J + 2) (i + 1) ω - detPx S (3 * J + 2) i ω) • e2 := by
        rw [increment_apply, sub_smul]
        rfl
      have hτ : stepSize 1 (64 ^ (3 * J + 2)) = 1 / lvlN (3 * J + 2) := by
        unfold stepSize; rw [lvlN_cast]
      rw [hΘ, detGen_b_y0, detGen_σ_y0, mulVec_smul_hgE, increment_gridW_lvl, hinc, hx1,
        gridTime_lvl, hτ, smul_smul, ← add_smul]
      congr 1
      rw [hstep, hkick]
      ring
    · simp [gatedGrowth, Tuple.ofTriple, increment]
    · simp [Tuple.ofTriple, detTupleX, detPx, detX0, hgV, e2]

end Scheme

/-! ### The two sides of the bound -/

section Refutation

variable (S : BrownianSetting P 1)

/-- The path regularity of the solution is at most `1` on every grid. -/
lemma pathRegularity_detX_le (N : ℕ) :
    pathRegularity P S.filtration 1 N detX (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1)) ≤ 1 := by
  unfold pathRegularity
  have hZ : ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime 1 N i) (gridTime 1 N (i + 1)),
      ‖(fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) t ω
        - zBar P S.filtration 1 N (fun _ _ => (0 : Mat 1 1)) i ω‖ₑ ^ 2 ∂volume ∂P = 0 := by
    simp [zBar_zero]
  rw [hZ, add_zero]
  refine iSup_le fun i => iSup₂_le fun t ht => ?_
  beta_reduce
  have h2 : meanSq P (fun ω : Ω => (0 : Vec 1) - 0) = 0 := by simp [meanSq]
  have ht1 : t ≤ 1 := by
    refine ht.2.trans ?_
    rw [gridTime_one_eq_div]
    have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hN : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    rw [div_le_one hN]
    exact_mod_cast hi
  have e : (fun ω : Ω => detX t ω - detX (gridTime 1 N i) ω)
      = fun _ => (detPrim t - detPrim (gridTime 1 N i)) • e2 := by
    funext ω
    simp only [detX]
    rw [← sub_smul, show -1 + detPrim t - (-1 + detPrim (gridTime 1 N i))
      = detPrim t - detPrim (gridTime 1 N i) by ring]
    rfl
  rw [h2, add_zero, e, meanSq_fun_const, enorm_smul_e2]
  refine pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 ?_)
  have hm := detPrim_mono ht.1
  rw [abs_of_nonneg (by linarith)]
  linarith [detPrim_nonneg (gridTime 1 N i), detPrim_le_one ht1]

lemma window_sum_le_detW (K' : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (8 * 32 ^ K'),
        lvlAmp (K' + 1) * |dB S (K' + 1) (j0 (K' + 1) + 2 * i + 1) ω|
      ≤ ∑ l ∈ Finset.Ico (j0 (K' + 1)) (64 ^ (K' + 1)),
          detW (K' + 1) l * |dB S (K' + 1) l ω| := by
  refine (window_sum_le_gen K' (fun l => |dB S (K' + 1) l ω|) (fun l => abs_nonneg _)).trans ?_
  have hsub : Finset.Ico (j0 (K' + 1) + 1) (64 ^ (K' + 1) - 1)
      ⊆ Finset.Ico (j0 (K' + 1)) (64 ^ (K' + 1)) := by
    intro l hl
    rw [Finset.mem_Ico] at hl ⊢
    omega
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
      mul_nonneg (detW_nonneg _ _) (abs_nonneg _))
  have : j0 (K' + 1) ≤ l := by have := (Finset.mem_Ico.1 hl).1; omega
  unfold detW
  rw [if_pos this]

/-- On the grid of level `3J + 2`, the mean square of the difference of the forward components at
the terminal time is at least `(2^{3J} 4^{-(J+2)} / 4 · 𝔼|G|)²`. -/
lemma meanSq_detTuple_ge (J : ℕ) :
    (ENNReal.ofReal (2 ^ (3 * J + 1) / 2) * ENNReal.ofReal (detEta J) * gaussAbs) ^ 2
      ≤ meanSq P (fun ω => detX 1 ω
          - detTupleX S (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω) := by
  have e : 3 * J + 1 + 1 = 3 * J + 2 := rfl
  have hN : j0 (3 * J + 2) ≤ 64 ^ (3 * J + 2) := Nat.sub_le _ _
  have hdiff : ∀ ω, detEta J * ∑ i ∈ Finset.range (8 * 32 ^ (3 * J + 1)),
      lvlAmp (3 * J + 2) * |dB S (3 * J + 2) (j0 (3 * J + 2) + 2 * i + 1) ω|
      ≤ -1 + detPrim 1 - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω := fun ω => by
    have h1 := window_sum_le_detW S (3 * J + 1) ω
    rw [e] at h1
    have h2 := detPx_window S J ω (64 ^ (3 * J + 2)) hN
    have h3 := detSum_le_detPrim (j := J + 2) (by omega) (t := 1) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h1 (detEta_pos J).le
    linarith
  have hnn : ∀ ω, 0 ≤ -1 + detPrim 1 - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω := fun ω =>
    le_trans (mul_nonneg (detEta_pos J).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (lvlAmp_pos _).le (abs_nonneg _))) (hdiff ω)
  have hpt : ∀ ω, ∑ i ∈ Finset.range (8 * 32 ^ (3 * J + 1)), ENNReal.ofReal (detEta J)
      * ENNReal.ofReal (lvlAmp (3 * J + 2) * |dB S (3 * J + 2) (j0 (3 * J + 2) + 2 * i + 1) ω|)
      ≤ ENNReal.ofReal (-1 + detPrim 1 - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω) := fun ω => by
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (lvlAmp_pos _).le (abs_nonneg _), ← ENNReal.ofReal_mul (detEta_pos J).le]
    exact ENNReal.ofReal_le_ofReal (hdiff ω)
  have hw := lintegral_window S (3 * J + 1) (F := fun _ => ENNReal.ofReal (detEta J))
    measurable_const
  rw [e] at hw
  have h1 := hw.symm.trans_le (lintegral_mono hpt)
  rw [lintegral_const, measure_univ, mul_one] at h1
  have hmeas : Measurable fun ω =>
      ENNReal.ofReal (-1 + detPrim 1 - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub
      ((measurable_detPx S _ _).mono (S.filtration.le _) le_rfl))
  have h2 := lintegral_sq_le P hmeas.aemeasurable
  rw [measure_univ, one_mul] at h2
  refine (pow_le_pow_left₀ bot_le h1 2).trans (h2.trans (le_of_eq ?_))
  unfold meanSq
  refine lintegral_congr fun ω => ?_
  have ex : detX (1 : ℝ) ω - detTupleX S (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω
      = (-1 + detPrim 1 - detPx S (3 * J + 2) (64 ^ (3 * J + 2)) ω) • e2 := by
    simp only [detX, detTupleX, Fin.val_last]
    rw [sub_smul]
    rfl
  change _ = ‖detX (1 : ℝ) ω
    - detTupleX S (3 * J + 2) (Fin.last (64 ^ (3 * J + 2))) ω‖ₑ ^ 2
  rw [ex, enorm_smul_e2, abs_of_nonneg (hnn ω)]

/-- For every `C` and `N₀` there is `J` with `N₀ ≤ 64^{3J+2}` and `145 C` below the lower bound
of `meanSq_detTuple_ge`. -/
lemma exists_detLevel (C : ℝ) (N₀ : ℕ) :
    ∃ J : ℕ, N₀ ≤ 64 ^ (3 * J + 2) ∧ ENNReal.ofReal (145 * C)
      < (ENNReal.ofReal (2 ^ (3 * J + 1) / 2) * ENNReal.ofReal (detEta J) * gaussAbs) ^ 2 := by
  have hg : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 32) * gaussAbs :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne' gaussAbs_pos.ne'
  obtain ⟨J, hN, hbig⟩ := exists_level hg (145 * C / 17) N₀
  refine ⟨J, hN.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), ?_⟩
  have h8 : ((2 : ℝ) ^ 3) ^ J * (1 / 4) ^ J = 2 ^ J := by rw [← mul_pow]; norm_num
  have hreal : (2 : ℝ) ^ (3 * J + 1) / 2 * detEta J = 2 ^ J / 2 * (1 / 32) := by
    unfold detEta
    rw [pow_succ, pow_mul, pow_add]
    linear_combination (1 / 64 : ℝ) * h8
  have he : ENNReal.ofReal (2 ^ (3 * J + 1) / 2) * ENNReal.ofReal (detEta J) * gaussAbs
      = ENNReal.ofReal (2 ^ J / 2) * (ENNReal.ofReal (1 / 32) * gaussAbs) := by
    rw [← ENNReal.ofReal_mul (by positivity), hreal, ENNReal.ofReal_mul (by positivity),
      mul_assoc]
  rw [he]
  rwa [show 17 * (145 * C / 17) = 145 * C by ring] at hbig

lemma gridTime_lvl_last (K : ℕ) :
    gridTime 1 (64 ^ K) ((Fin.last (64 ^ K) : Fin (64 ^ K + 1)) : ℕ) = 1 := by
  rw [Fin.val_last, gridTime_lvl, ← lvlN_cast, div_self (by positivity)]

/-- For every `C` and `N₀` there are a grid `π_N`, `N ≥ N₀`, and a solution of the scheme (2.1)
on it for `detGen S` whose distance to the solution of (1.1) exceeds
`C (ω̄(τ_N)² + R_π(X, Y, Z))`. -/
theorem detGen_exceeds (C : ℝ) (N₀ : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ N₀ ≤ N ∧ ∃ u : Tuple Ω 2 1 1 N,
      IsSolution P S.filtration 1 N (fun _ => detX0) (detGen S) (S.gridW 1 N) u ∧
      ENNReal.ofReal C * (detGenModulus (ENNReal.ofReal (stepSize 1 N)) ^ 2
          + pathRegularity P S.filtration 1 N detX (fun _ _ => (0 : Vec 1))
            (fun _ _ => (0 : Mat 1 1)))
        < errGrid P S.filtration 1 N detX (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Mat 1 1))
            u.X u.Y u.Z
          + meanSq P (u.M (Fin.last N)) := by
  obtain ⟨J, hN, hbig⟩ := exists_detLevel C N₀
  refine ⟨64 ^ (3 * J + 2), Nat.one_le_pow _ _ (by norm_num), hN, _,
    detTuple_isSolution S J, ?_⟩
  have hup : ENNReal.ofReal C * (detGenModulus (ENNReal.ofReal (stepSize 1 (64 ^ (3 * J + 2)))) ^ 2
      + pathRegularity P S.filtration 1 (64 ^ (3 * J + 2)) detX (fun _ _ => (0 : Vec 1))
        (fun _ _ => (0 : Mat 1 1)))
      ≤ ENNReal.ofReal (145 * C) := by
    have hρ : detGenModulus (ENNReal.ofReal (stepSize 1 (64 ^ (3 * J + 2)))) ^ 2 ≤ 144 := by
      calc detGenModulus (ENNReal.ofReal (stepSize 1 (64 ^ (3 * J + 2)))) ^ 2 ≤ 12 ^ 2 := by
            gcongr; exact detGenModulus_le _
        _ = 144 := by norm_num
    rcases le_or_gt C 0 with hC | hC
    · rw [ENNReal.ofReal_of_nonpos hC, zero_mul]; exact bot_le
    rw [show (145 : ℝ) * C = C * 145 by ring, ENNReal.ofReal_mul hC.le]
    refine mul_le_mul_right ((add_le_add hρ (pathRegularity_detX_le S _)).trans
      (le_of_eq ?_)) _
    rw [ENNReal.ofReal_ofNat]; norm_num
  refine hup.trans_lt (hbig.trans_le ((meanSq_detTuple_ge S J).trans ?_))
  refine le_add_right ?_
  unfold errGrid
  refine le_add_right (le_iSup_of_le (Fin.last _) (le_add_right (le_of_eq ?_)))
  rw [gridTime_lvl_last]
  rfl

/-- Proposition 4.1 (Proposition 4.2 of the journal version) as printed fails on the completed
Wiener space with its augmented filtration. The generator `detGen S` satisfies (H.1) with the
initial value `(0, -1)` and (H.2) with the modulus `detGenModulus`, and a deterministic triple
solves (1.1); for every `C` and `N₀` the scheme (2.1) has, on a grid `π_N` with `N ≥ N₀`, a
solution whose distance to that triple exceeds `C (ω̄(τ_N)² + R_π)`. -/
theorem time_error_admissible : ¬ PaperSpec.time_error := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 2 1 1 (by norm_num) one_pos one_pos 1 one_pos Ω P S
    (fun _ => detX0) (detGen S) hgG 0 1 0 3 (detGen_assumptionH1 S) detGenModulus
    (detGen_timeRegularity S) _ _ _ (detGen_solves S)
  obtain ⟨N, hN1, hN, u, hu, hlt⟩ := detGen_exceeds S C N₀
  exact absurd (hall N hN1 hN u hu) (not_le.2 hlt)

/-- Remark 3.1 (Remark 3.3 of the journal version) for Proposition 4.1 (Proposition 4.2 of the
journal version) as printed fails: for the constants of `time_error_admissible` no `C` serves
its instance. -/
theorem time_error_constant_dependence_admissible :
    ¬ PaperSpec.time_error_constant_dependence := by
  intro h
  obtain ⟨C, -, hall⟩ := h 1 one_pos 0 1 0 3 (specNorm hgG) 0
    (specNorm ((hgG * hgG.transpose)⁻¹ * hgG))
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, hall⟩ := hall 2 1 1 (by norm_num) one_pos one_pos hgG rfl
    (fun h => absurd h (by norm_num)) (fun _ => rfl) Ω P S (fun _ => detX0) (detGen S)
    (detGen_assumptionH1 S) detGenModulus (detGen_timeRegularity S) _ _ _ (detGen_solves S)
  obtain ⟨N, hN1, hN, u, hu, hlt⟩ := detGen_exceeds S C N₀
  exact absurd (hall N hN1 hN u hu) (not_le.2 hlt)

end Refutation

/-! ### The setting -/

section Setting

variable (S : BrownianSetting P 1)

lemma gate_eq_one {a x : ℝ} (h : 1 ≤ a - x) : gate a x = 1 := by
  unfold gate
  rw [min_eq_left h]
  norm_num

/-- The coefficients of `detGen S` are not adapted: `σ(·, 33/64, x = (0, -3), y = z = 0, δ₀)` has
the entry `-sgn⁺(B_{34/64} - B_{33/64}) / 2`, which no function measurable for `𝔽_{33/64}` equals
almost surely. -/
theorem not_detGen_isAdapted : ¬ (detGen S).IsAdapted S.filtration 1 := by
  intro h
  set t : ℝ := 33 / 64
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hm := (h.σ t ht (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := S.filtration t) (y := Triple.mk ((-3 : ℝ) • e2) 0 0))
  have hF : Measurable[S.filtration t] fun ω =>
      -2 * ((detGen S).σ ω t (Triple.mk ((-3 : ℝ) • e2) 0 0) (Measure.dirac 0)) (1, 0) :=
    (((EuclideanSpace.proj ((1 : Fin 2), (0 : Fin 1)) :
      Mat 2 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        hm.stronglyMeasurable).measurable).const_mul (-2)
  refine S.not_aeEq_incSign (s := t) (t := 34 / 64) (u := t) (by norm_num [t]) (by norm_num [t])
    le_rfl hF (ae_of_all _ fun ω => ?_)
  have hx : ((-3 : ℝ) • e2) 1 = -3 := by simp [e2_one]
  have hthr : (1 : ℝ) ≤ detThrAt t - -3 := by
    unfold detThrAt detThr
    linarith [detSum_nonneg (j := (level t + 1) / 3 + 2) (by omega)]
  have hσ : ((detGen S).σ ω t (Triple.mk ((-3 : ℝ) • e2) 0 0) (Measure.dirac 0)) (1, 0)
      = -S.levelSign ω t := by
    rw [detGen_σ_y0, PiLp.smul_apply, hgE_apply, if_pos rfl, smul_eq_mul, mul_one, hx,
      gate_eq_one hthr, mul_one]
  simp only [hσ, t, levelSign_33]
  ring

/-- The counterexample of this file lies in the paper's class. The space is complete, every `𝔽_t`
contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
coefficients of `detGen S` are measurable jointly in `(ω, t, θ, μ)`, satisfy (H.1) with the
initial value `(0, -1)` and (H.2), and are not adapted; a deterministic triple solves (1.1); the
Brownian grid is a driving martingale on every grid, and on the grids of `64^{3J+2}` steps the
scheme (2.1) has a solution in `𝒮_N`. One space, one filtration and one generator serve every
`N`. -/
theorem proposition41_printed_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 2 1 1 × Measure (Triple 2 1 1) =>
          (detGen S).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 2 × Measure (Vec 2) => (detGen S).g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 (fun _ => detX0) (detGen S) hgG 0 1 0 3 ∧
      Monotone detGenModulus ∧ detGenModulus 0 = 0 ∧ ContinuousAt detGenModulus 0 ∧
      TimeRegularity P 1 (detGen S) detGenModulus ∧
      SolvesMVFBSDE S 1 (fun _ => detX0) (detGen S) detX (fun _ _ => 0) (fun _ _ => 0) ∧
      ¬ (detGen S).IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, IsDrivingMartingale P S.filtration 1 N (S.gridW 1 N)) ∧
      (∀ J : ℕ, IsSolution P S.filtration 1 (64 ^ (3 * J + 2)) (fun _ => detX0) (detGen S)
        (S.gridW 1 (64 ^ (3 * J + 2)))
        (Tuple.ofTriple (detTupleX S (3 * J + 2)) (fun _ _ => 0)
          (fun _ _ => (0 : Mat 1 1)))) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    gatedGrowth_jointlyMeasurable S.measurable_levelSign_uncurry measurable_detDrive
      measurable_detThrAt,
    detGen_assumptionH1 S, detGenModulus_mono, detGenModulus_zero,
    detGenModulus_continuousAt_zero, detGen_timeRegularity S, detGen_solves S,
    not_detGen_isAdapted S, fun N => S.isDrivingMartingale_gridW one_pos N,
    fun J => detTuple_isSolution S J⟩

end Setting

end MVFBSDE.Acceptance
