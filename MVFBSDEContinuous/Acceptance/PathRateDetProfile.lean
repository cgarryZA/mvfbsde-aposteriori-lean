/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# A continuous time profile that is far from the step functions on dyadic grids

The profile `s = ∑_k s_k`, where `s_k(t) = 2^{-(k+1)} sin(2π 2^{4k+4} t)` on
`I_k = [2^{-(k+2)}, 2^{-(k+1)})` and `s_k = 0` elsewhere. The pieces have disjoint supports and
vanish at the ends of their intervals, so `s` is continuous. On the grid of `N_k = 2^{4k+4}`
steps of `[0, 1]`, the interval `I_k` is the union of `2^{3k+2}` steps, on each of which `s_k`
runs through one period of the sine; so `s` is at squared `L²` distance at least
`2^{-2(k+1)} / (2 N_k)` from every constant on each of these steps, and in total at least
`2^{k-1} / N_k = 2^{k-1} τ_{N_k}` from the step functions of the grid.

* `pdGrid`, `pdPiece`, `pdProfile`: the grid sizes, the pieces and the profile.
* `continuous_pdProfile`: the profile is continuous.
* `pdProfile_cell_lower`: the lower bound on one step.
* `pdModulus`: the modulus of continuity on `[0, 1]` of a function, monotone, zero at `0` and
  continuous at `0` for a function continuous on `[0, 1]` (`pdModulus_spec`).
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-- The number of steps `N_k = 2^{4k+4}` of the grid matched to the `k`-th piece. -/
def pdGrid (k : ℕ) : ℕ := 2 ^ (4 * k + 4)

/-- The interval `I_k = [2^{-(k+2)}, 2^{-(k+1)})` of the `k`-th piece. -/
def pdInterval (k : ℕ) : Set ℝ := Ico ((2 : ℝ) ^ (k + 2))⁻¹ ((2 : ℝ) ^ (k + 1))⁻¹

/-- The `k`-th piece `s_k(t) = 2^{-(k+1)} sin(2π N_k t)` on `I_k`, zero elsewhere. -/
def pdPiece (k : ℕ) (t : ℝ) : ℝ :=
  (pdInterval k).indicator
    (fun t => ((2 : ℝ) ^ (k + 1))⁻¹ * Real.sin (2 * Real.pi * (pdGrid k : ℝ) * t)) t

/-- The profile `s = ∑_k s_k`. -/
def pdProfile (t : ℝ) : ℝ := ∑' k, pdPiece k t

lemma pdGrid_cast (k : ℕ) : (pdGrid k : ℝ) = 2 ^ (4 * k + 4) := by
  simp [pdGrid]

/-- `sin(2π N_k t) = 0` at `t = n / N_k`. -/
lemma sin_pdGrid_nat (k n : ℕ) :
    Real.sin (2 * Real.pi * (pdGrid k : ℝ) * ((n : ℝ) / (pdGrid k : ℝ))) = 0 := by
  have h : (pdGrid k : ℝ) ≠ 0 := by rw [pdGrid_cast]; positivity
  rw [show 2 * Real.pi * (pdGrid k : ℝ) * ((n : ℝ) / (pdGrid k : ℝ)) = ((2 * n : ℕ) : ℝ) * Real.pi
    by field_simp; push_cast; ring]
  exact Real.sin_nat_mul_pi _

/-- The left end of `I_k` is the grid point `2^{3k+2} / N_k`. -/
lemma pdInterval_left (k : ℕ) :
    ((2 : ℝ) ^ (k + 2))⁻¹ = ((2 ^ (3 * k + 2) : ℕ) : ℝ) / (pdGrid k : ℝ) := by
  rw [pdGrid_cast]
  push_cast
  field_simp
  ring

/-- The right end of `I_k` is the grid point `2^{3k+3} / N_k`. -/
lemma pdInterval_right (k : ℕ) :
    ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 ^ (3 * k + 3) : ℕ) : ℝ) / (pdGrid k : ℝ) := by
  rw [pdGrid_cast]
  push_cast
  field_simp
  ring

lemma continuous_pdPiece (k : ℕ) : Continuous (pdPiece k) := by
  classical
  have hlt : ((2 : ℝ) ^ (k + 2))⁻¹ < ((2 : ℝ) ^ (k + 1))⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hc : Continuous fun t : ℝ =>
      ((2 : ℝ) ^ (k + 1))⁻¹ * Real.sin (2 * Real.pi * (pdGrid k : ℝ) * t) := by fun_prop
  have e : pdPiece k = (pdInterval k).piecewise
      (fun t => ((2 : ℝ) ^ (k + 1))⁻¹ * Real.sin (2 * Real.pi * (pdGrid k : ℝ) * t))
      (fun _ => (0 : ℝ)) := by
    funext t
    simp [pdPiece, Set.indicator_apply, Set.piecewise]
  rw [e]
  refine hc.piecewise (fun a ha => ?_) continuous_const
  rw [pdInterval, frontier_Ico hlt] at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · rw [pdInterval_left, sin_pdGrid_nat, mul_zero]
  · rw [pdInterval_right, sin_pdGrid_nat, mul_zero]

lemma abs_pdPiece_le (k : ℕ) (t : ℝ) : |pdPiece k t| ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by
  unfold pdPiece
  by_cases ht : t ∈ pdInterval k
  · rw [Set.indicator_of_mem ht, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · rw [Set.indicator_of_notMem ht, abs_zero]
    positivity

lemma summable_pdAmplitude : Summable fun k : ℕ => ((2 : ℝ) ^ (k + 1))⁻¹ := by
  have h := summable_geometric_two.mul_left (1 / 2)
  refine h.congr fun k => ?_
  rw [pow_succ, mul_inv, one_div_pow, one_div, mul_comm]
  simp

/-- The profile is continuous. -/
theorem continuous_pdProfile : Continuous pdProfile :=
  continuous_tsum continuous_pdPiece summable_pdAmplitude fun k t => by
    rw [Real.norm_eq_abs]
    exact abs_pdPiece_le k t

lemma measurable_pdProfile : Measurable pdProfile := continuous_pdProfile.measurable

/-- The intervals `I_k` are pairwise disjoint. -/
lemma not_mem_pdInterval {k l : ℕ} (hkl : l ≠ k) {t : ℝ} (ht : t ∈ pdInterval k) :
    t ∉ pdInterval l := by
  intro hl
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · have : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ((2 : ℝ) ^ (l + 2))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact absurd (ht.2.trans_le this) (not_lt.2 hl.1)
  · have : ((2 : ℝ) ^ (l + 1))⁻¹ ≤ ((2 : ℝ) ^ (k + 2))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact absurd (hl.2.trans_le this) (not_lt.2 ht.1)

/-- On `I_k` the profile is the `k`-th piece. -/
lemma pdProfile_of_mem {k : ℕ} {t : ℝ} (ht : t ∈ pdInterval k) :
    pdProfile t = ((2 : ℝ) ^ (k + 1))⁻¹ * Real.sin (2 * Real.pi * (pdGrid k : ℝ) * t) := by
  rw [pdProfile, tsum_eq_single k fun l hl => by
    rw [pdPiece, Set.indicator_of_notMem (not_mem_pdInterval hl ht)]]
  rw [pdPiece, Set.indicator_of_mem ht]

lemma sin_nat_mul_two_pi' (n : ℕ) : Real.sin (n * (2 * Real.pi)) = 0 := by
  rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_nat_mul_pi _

/-- The sine runs through one period on a step of the grid: its integral vanishes. -/
lemma integral_sin_pdGrid (k i : ℕ) :
    ∫ t in ((i : ℝ) / pdGrid k)..(((i + 1 : ℕ) : ℝ) / pdGrid k),
      Real.sin (2 * Real.pi * (pdGrid k : ℝ) * t) = 0 := by
  have hN : (pdGrid k : ℝ) ≠ 0 := by rw [pdGrid_cast]; positivity
  have hc : 2 * Real.pi * (pdGrid k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc, integral_sin]
  have e : ∀ n : ℕ, 2 * Real.pi * (pdGrid k : ℝ) * ((n : ℝ) / pdGrid k) = n * (2 * Real.pi) :=
    fun n => by field_simp
  rw [e, e, Real.cos_nat_mul_two_pi, Real.cos_nat_mul_two_pi, sub_self, smul_zero]

/-- The integral of the squared sine over a step of the grid is `1 / (2 N_k)`. -/
lemma integral_sin_sq_pdGrid (k i : ℕ) :
    ∫ t in ((i : ℝ) / pdGrid k)..(((i + 1 : ℕ) : ℝ) / pdGrid k),
      Real.sin (2 * Real.pi * (pdGrid k : ℝ) * t) ^ 2 = 1 / (2 * pdGrid k) := by
  have hN : (pdGrid k : ℝ) ≠ 0 := by rw [pdGrid_cast]; positivity
  have hc : 2 * Real.pi * (pdGrid k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc, integral_sin_sq]
  have e : ∀ n : ℕ, 2 * Real.pi * (pdGrid k : ℝ) * ((n : ℝ) / pdGrid k) = n * (2 * Real.pi) :=
    fun n => by field_simp
  rw [e, e, sin_nat_mul_two_pi', sin_nat_mul_two_pi', smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The lower bound on one step.** For `2^{3k+2} ≤ i < 2^{3k+3}` the `i`-th step of the grid
of `N_k` steps lies in `I_k`, and the profile is at squared `L²` distance at least
`2^{-2(k+1)} / (2 N_k)` from every constant on it. -/
theorem pdProfile_cell_lower (k i : ℕ) (hi₁ : 2 ^ (3 * k + 2) ≤ i) (hi₂ : i < 2 ^ (3 * k + 3))
    (c : ℝ) :
    ENNReal.ofReal (((2 : ℝ) ^ (k + 1))⁻¹ ^ 2 / (2 * pdGrid k)) ≤
      ∫⁻ t in Icc ((i : ℝ) / pdGrid k) (((i + 1 : ℕ) : ℝ) / pdGrid k),
        ENNReal.ofReal ((pdProfile t - c) ^ 2) := by
  set a : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹ with ha
  set N : ℝ := (pdGrid k : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef, pdGrid_cast]; positivity
  have hlo : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hN.le
  set u : ℝ → ℝ := fun t => a * Real.sin (2 * Real.pi * N * t) with hu
  -- the step lies in `I_k`
  have hsub : Ico ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ⊆ pdInterval k := by
    intro t ht
    refine ⟨le_trans ?_ ht.1, ht.2.trans_le ?_⟩
    · rw [pdInterval_left]; gcongr
    · rw [pdInterval_right]; gcongr; exact_mod_cast hi₂
  have hcont : Continuous fun t => (u t - c) ^ 2 := by rw [hu]; fun_prop
  have hint : IntervalIntegrable (fun t => (u t - c) ^ 2) volume ((i : ℝ) / N)
      (((i + 1 : ℕ) : ℝ) / N) := hcont.intervalIntegrable _ _
  -- the integral of the square on the step
  have hreal : a ^ 2 / (2 * N) ≤
      ∫ t in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), (u t - c) ^ 2 := by
    have hs2 : Continuous fun t => a ^ 2 * Real.sin (2 * Real.pi * N * t) ^ 2 := by fun_prop
    have hs1 : Continuous fun t => 2 * a * c * Real.sin (2 * Real.pi * N * t) := by fun_prop
    have hlow : ∀ t, a ^ 2 * Real.sin (2 * Real.pi * N * t) ^ 2
        - 2 * a * c * Real.sin (2 * Real.pi * N * t) ≤ (u t - c) ^ 2 := fun t => by
      rw [hu]; nlinarith [sq_nonneg c]
    have h1 := intervalIntegral.integral_mono_on hlo
      ((hs2.sub hs1).intervalIntegrable ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)) hint
      fun t _ => hlow t
    calc a ^ 2 / (2 * N)
        = a ^ 2 * (∫ t in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N),
              Real.sin (2 * Real.pi * N * t) ^ 2)
          - 2 * a * c * ∫ t in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N),
              Real.sin (2 * Real.pi * N * t) := by
          rw [hNdef, integral_sin_sq_pdGrid, integral_sin_pdGrid]
          ring
      _ = ∫ t in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N),
            (a ^ 2 * Real.sin (2 * Real.pi * N * t) ^ 2
              - 2 * a * c * Real.sin (2 * Real.pi * N * t)) := by
          rw [intervalIntegral.integral_sub (hs2.intervalIntegrable _ _)
              (hs1.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ _ := h1
  calc ENNReal.ofReal (a ^ 2 / (2 * N))
      ≤ ENNReal.ofReal (∫ t in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), (u t - c) ^ 2) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∫⁻ t in Ico ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N), ENNReal.ofReal ((u t - c) ^ 2) := by
        rw [intervalIntegral.integral_of_le hlo, ← integral_Ico_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal]
        · exact (hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self
        · exact Eventually.of_forall fun t => sq_nonneg _
    _ = ∫⁻ t in Ico ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N),
          ENNReal.ofReal ((pdProfile t - c) ^ 2) :=
        setLIntegral_congr_fun measurableSet_Ico fun t ht => by
          rw [pdProfile_of_mem (hsub ht)]
    _ ≤ _ := lintegral_mono_set Ico_subset_Icc_self

/-! ### The modulus of continuity on `[0, 1]` -/

/-- The modulus of continuity of `h` on `[0, 1]`:
`e ↦ sup {|h(t) - h(u)| : t, u ∈ [0, 1], |t - u| ≤ e}` in `[0, ∞]`. -/
def pdModulus (h : ℝ → ℝ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1)
    (_ : ENNReal.ofReal |t - u| ≤ e), ‖h t - h u‖ₑ

lemma enorm_sub_le_pdModulus (h : ℝ → ℝ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : ‖h t - h u‖ₑ ≤ pdModulus h (ENNReal.ofReal |t - u|) :=
  le_iSup₂_of_le t ht <| le_iSup₂_of_le u hu <| le_iSup_of_le le_rfl le_rfl

/-- For `h` continuous on `[0, 1]`, the modulus is monotone, zero at `0` and continuous at `0`. -/
theorem pdModulus_spec {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 1)) :
    Monotone (pdModulus h) ∧ pdModulus h 0 = 0 ∧ ContinuousAt (pdModulus h) 0 := by
  have hmono : Monotone (pdModulus h) := fun e e' hee' =>
    iSup₂_mono fun t _ => iSup₂_mono fun u _ => iSup_mono' fun hle => ⟨hle.trans hee', le_rfl⟩
  have hzero : pdModulus h 0 = 0 := by
    refine le_antisymm (iSup₂_le fun t _ => iSup₂_le fun u _ => iSup_le fun hle => ?_) zero_le
    have h0 : |t - u| = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm hle zero_le)) (abs_nonneg _)
    have htu : t = u := sub_eq_zero.1 (abs_eq_zero.1 h0)
    subst htu
    simp
  refine ⟨hmono, hzero, ?_⟩
  rw [ContinuousAt, hzero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with hεt | hεt
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hunif
  set ε' : ℝ := ε.toReal with hε'
  have hε'pos : 0 < ε' := ENNReal.toReal_pos hε.ne' hεt
  obtain ⟨δ, hδ, hδh⟩ := hunif ε' hε'pos
  have hnhds : Iio (ENNReal.ofReal δ) ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds (ENNReal.ofReal_pos.2 hδ)
  filter_upwards [hnhds] with e he
  refine iSup₂_le fun t ht => iSup₂_le fun u hu => iSup_le fun hle => ?_
  have htu : |t - u| < δ := by
    have := hle.trans_lt he
    rwa [ENNReal.ofReal_lt_ofReal_iff hδ] at this
  have hd := hδh t ht u hu (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hd
  calc ‖h t - h u‖ₑ = ENNReal.ofReal |h t - h u| := by
        rw [← Real.enorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal ε' := ENNReal.ofReal_le_ofReal hd.le
    _ = ε := ENNReal.ofReal_toReal hεt

end MVFBSDE.Acceptance
