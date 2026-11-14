/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.LevelSign

/-!
# A deterministic drift whose Euler sums tell the grids apart

The function `detDrive : ℝ → ℝ` is built from slots `j ≥ 1`. Slot `j` is the interval
`[1/2 - 2^{-j}, 1/2 - 2^{-(j+1)})`, the window of level `j` of `LevelSign` moved to the left by
`1/2`, and on it `detDrive t = 2^{-j} sin²(π N t / 2)` with `N = 64^{3j-1}`. Outside `[0, 1/2)`
the function vanishes.

* `detDrive` is measurable, takes values in `[0, 1]` and has the deterministic modulus
  `detModulus`, which is monotone, vanishes at `0` and is continuous there.
* On the grid of mesh `64^{-(3J+2)}` the left Riemann sum of `detDrive` over the grid times before
  `n / 64^{3J+2}`, for `n` from the end of slot `J + 1` on, is `detSum (J + 2)`
  (`sum_detDrive_grid`): the slots `j ≤ J + 1` are summed exactly, and at the grid times of the
  later slots the function vanishes.
* The integral of `detDrive` over `[0, t]`, `t ≥ 1/2`, is at least `detSum j` for every `j ≥ 1`
  (`detSum_le_detPrim`).

So on that grid the Euler scheme for `x' = detDrive` ends below the solution by at least
`detSum (J + 3) - detSum (J + 2) = 4^{-(J+2)} / 4`, while on every finer grid of the family it
ends at or above `detSum (J + 3)`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace MVFBSDE

/-! ### Powers of two -/

lemma lvlN_eq_two_pow (k : ℕ) : lvlN k = 2 ^ (6 * k) := by
  unfold lvlN
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]

lemma half_pow_mul_two_pow (a b : ℕ) : (1 / 2 : ℝ) ^ a * 2 ^ (a + b) = 2 ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

/-! ### The slots and the drift -/

/-- The slot that contains `t`: the level of `t + 1/2`, and `0` when there is none. -/
def detSlot (t : ℝ) : ℕ := level (t + 1 / 2)

lemma measurable_detSlot : Measurable detSlot :=
  measurable_level.comp (measurable_id.add_const _)

/-- The frequency index `3j - 1` of slot `j`. -/
def detFreq (j : ℕ) : ℕ := 3 * j - 1

lemma detFreq_succ (p : ℕ) : detFreq (p + 1) = 3 * p + 2 := by unfold detFreq; omega

/-- The drift of slot `j`: `2^{-j} sin²(π N t / 2)`, `N = 64^{3j-1}`, on the slot `j ≥ 1`, and `0`
elsewhere. -/
def detPart (j : ℕ) (t : ℝ) : ℝ :=
  if detSlot t = j ∧ 1 ≤ j then lvlAmp j * tri (detFreq j) t ^ 2 else 0

/-- The drift: the drift of the slot that contains `t`. -/
def detDrive (t : ℝ) : ℝ := detPart (detSlot t) t

lemma detPart_of_slot {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : detSlot t = j) :
    detPart j t = lvlAmp j * tri (detFreq j) t ^ 2 := by
  simp [detPart, ht, hj]

lemma detPart_of_not_slot {j : ℕ} {t : ℝ} (ht : ¬ detSlot t = j) : detPart j t = 0 := by
  simp [detPart, ht]

lemma tri_sq_le_one (k : ℕ) (t : ℝ) : tri k t ^ 2 ≤ 1 :=
  pow_le_one₀ (tri_nonneg k t) (tri_le_one k t)

lemma detPart_nonneg (j : ℕ) (t : ℝ) : 0 ≤ detPart j t := by
  unfold detPart
  split_ifs
  · exact mul_nonneg (lvlAmp_pos j).le (sq_nonneg _)
  · exact le_rfl

lemma detPart_le (j : ℕ) (t : ℝ) : detPart j t ≤ lvlAmp j := by
  unfold detPart
  split_ifs
  · exact mul_le_of_le_one_right (lvlAmp_pos j).le (tri_sq_le_one _ _)
  · exact (lvlAmp_pos j).le

lemma detDrive_nonneg (t : ℝ) : 0 ≤ detDrive t := detPart_nonneg _ _

lemma detDrive_le_one (t : ℝ) : detDrive t ≤ 1 :=
  (detPart_le _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma continuous_tri (k : ℕ) : Continuous (tri k) := by
  unfold tri
  exact continuous_abs.comp (continuous_sin.comp (continuous_const.mul
    ((continuous_const.mul continuous_id).div_const 2)))

lemma measurable_detPart (j : ℕ) : Measurable (detPart j) := by
  by_cases hj : 1 ≤ j
  · have heq : detPart j = Set.piecewise {t : ℝ | detSlot t = j}
        (fun t => lvlAmp j * tri (detFreq j) t ^ 2) (fun _ => 0) := by
      funext t
      by_cases ht : detSlot t = j
      · simp [detPart, Set.piecewise, ht, hj]
      · simp [detPart, Set.piecewise, ht]
    rw [heq]
    exact Measurable.piecewise (measurable_detSlot (measurableSet_singleton j))
      (((continuous_tri _).measurable.pow_const 2).const_mul _) measurable_const
  · have heq : detPart j = fun _ => 0 := by funext t; simp [detPart, hj]
    rw [heq]; exact measurable_const

theorem measurable_detDrive : Measurable detDrive := by
  have h : Measurable fun x : ℝ × ℕ => detPart x.2 x.1 :=
    measurable_from_prod_countable_left fun j => measurable_detPart j
  exact h.comp (measurable_id.prodMk measurable_detSlot)

/-- The slot of a time in `[1/2 - 2^{-j}, 1/2 - 2^{-(j+1)})` is `j`. -/
lemma detSlot_eq {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (h1 : lvlLo j - 1 / 2 ≤ t)
    (h2 : t < lvlLo (j + 1) - 1 / 2) : detSlot t = j :=
  level_eq ⟨hj, by linarith, by linarith⟩

lemma detSlot_spec {t : ℝ} (h : detSlot t ≠ 0) :
    1 ≤ detSlot t ∧ lvlLo (detSlot t) - 1 / 2 ≤ t ∧ t < lvlLo (detSlot t + 1) - 1 / 2 := by
  have := inLevel_level h
  exact ⟨this.1, by have := this.2.1; unfold detSlot; linarith,
    by have := this.2.2; unfold detSlot; linarith⟩

/-- The drift vanishes from `1/2` on. -/
lemma detDrive_eq_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) : detDrive t = 0 := by
  have h0 : detSlot t = 0 := by
    by_contra h
    have := (detSlot_spec h).2.2
    linarith [lvlLo_lt_one (detSlot t + 1)]
  unfold detDrive
  rw [h0]
  simp [detPart]

/-- The drift vanishes before `0`. -/
lemma detDrive_eq_zero_of_neg {t : ℝ} (ht : t < 0) : detDrive t = 0 := by
  have h0 : detSlot t = 0 := by
    by_contra h
    obtain ⟨h1, h2, -⟩ := detSlot_spec h
    have := lvlLo_strictMono.monotone h1
    have e : lvlLo 1 = 1 / 2 := by norm_num [lvlLo]
    linarith
  unfold detDrive
  rw [h0]
  simp [detPart]

/-! ### The ends of the slots -/

/-- At the left end of slot `p + 1`, `N t / 2` is an integer, `N = 64^{3p+2}`. -/
lemma detFreq_lo (p : ℕ) :
    lvlN (3 * p + 2) * (lvlLo (p + 1) - 1 / 2) / 2
      = ((2 ^ (18 * p + 10) - 2 ^ (17 * p + 10) : ℤ) : ℝ) := by
  have h := half_pow_mul_two_pow (p + 1) (17 * p + 11)
  have e : 6 * (3 * p + 2) = p + 1 + (17 * p + 11) := by ring
  rw [lvlN_eq_two_pow, e]
  unfold lvlLo
  push_cast
  have e2 : (2 : ℝ) ^ (p + 1 + (17 * p + 11)) = 4 * 2 ^ (18 * p + 10) := by
    rw [show p + 1 + (17 * p + 11) = 18 * p + 10 + 2 by ring, pow_add]; ring
  have e3 : (2 : ℝ) ^ (17 * p + 11) = 2 * 2 ^ (17 * p + 10) := by rw [pow_succ]; ring
  rw [e3] at h
  rw [e2] at h ⊢
  linear_combination (-1 / 2 : ℝ) * h

/-- At the right end of slot `p + 1`, `N t / 2` is an integer, `N = 64^{3p+2}`. -/
lemma detFreq_hi (p : ℕ) :
    lvlN (3 * p + 2) * (lvlLo (p + 2) - 1 / 2) / 2
      = ((2 ^ (18 * p + 10) - 2 ^ (17 * p + 9) : ℤ) : ℝ) := by
  have h := half_pow_mul_two_pow (p + 2) (17 * p + 10)
  have e : 6 * (3 * p + 2) = p + 2 + (17 * p + 10) := by ring
  rw [lvlN_eq_two_pow, e]
  unfold lvlLo
  push_cast
  have e2 : (2 : ℝ) ^ (p + 2 + (17 * p + 10)) = 4 * 2 ^ (18 * p + 10) := by
    rw [show p + 2 + (17 * p + 10) = 18 * p + 10 + 2 by ring, pow_add]; ring
  have e3 : (2 : ℝ) ^ (17 * p + 10) = 2 * 2 ^ (17 * p + 9) := by rw [pow_succ]; ring
  rw [e3] at h
  rw [e2] at h ⊢
  linear_combination (-1 / 2 : ℝ) * h

lemma tri_detFreq_lo {j : ℕ} (hj : 1 ≤ j) : tri (detFreq j) (lvlLo j - 1 / 2) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  rw [detFreq_succ]
  exact tri_eq_zero_of_int _ (detFreq_lo p)

lemma tri_detFreq_hi {j : ℕ} (hj : 1 ≤ j) : tri (detFreq j) (lvlLo (j + 1) - 1 / 2) = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  rw [detFreq_succ]
  exact tri_eq_zero_of_int _ (detFreq_hi p)

/-! ### The modulus -/

/-- The square of the profile is Lipschitz with constant `π N_k`. -/
lemma abs_tri_sq_sub_le (k : ℕ) (t s : ℝ) :
    |tri k t ^ 2 - tri k s ^ 2| ≤ π * lvlN k * |t - s| := by
  have h1 := abs_tri_sub_le k t s
  have h2 : |tri k t + tri k s| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (tri_nonneg _ _) (tri_nonneg _ _))]
    linarith [tri_le_one k t, tri_le_one k s]
  have h3 : tri k t ^ 2 - tri k s ^ 2 = (tri k t - tri k s) * (tri k t + tri k s) := by ring
  rw [h3, abs_mul]
  have h4 := abs_nonneg (tri k t - tri k s)
  nlinarith [abs_nonneg (tri k t + tri k s)]

/-- The drift of one slot is Lipschitz with constant `2^{-j} π N`. -/
lemma abs_detPart_sub_le (j : ℕ) (t s : ℝ) :
    |detPart j t - detPart j s| ≤ lvlAmp j * (π * lvlN (detFreq j) * |t - s|) := by
  have hA := lvlAmp_pos j
  have hL : 0 ≤ π * lvlN (detFreq j) * |t - s| := by
    have := lvlN_pos (detFreq j); positivity
  have hlip : ∀ x y, |tri (detFreq j) x ^ 2 - tri (detFreq j) y ^ 2|
      ≤ π * lvlN (detFreq j) * |x - y| := abs_tri_sq_sub_le _
  by_cases hj : 1 ≤ j
  swap
  · simp only [detPart, hj, and_false, if_false, sub_self, abs_zero]; positivity
  have hend : ∀ {t s : ℝ}, detSlot t = j → ¬ detSlot s = j →
      |tri (detFreq j) t ^ 2| ≤ π * lvlN (detFreq j) * |t - s| := by
    intro t s ht hs
    have ht0 : detSlot t ≠ 0 := by omega
    obtain ⟨-, h1, h2⟩ := detSlot_spec ht0
    rw [ht] at h1 h2
    have hz : ∃ z, tri (detFreq j) z ^ 2 = 0 ∧ |t - z| + |z - s| = |t - s| := by
      by_cases hlo : lvlLo j - 1 / 2 ≤ s
      · have hhi : lvlLo (j + 1) - 1 / 2 ≤ s := by
          by_contra hh; exact hs (detSlot_eq hj hlo (not_le.1 hh))
        exact ⟨_, by rw [tri_detFreq_hi hj]; norm_num, between_of_le h2.le hhi⟩
      · exact ⟨_, by rw [tri_detFreq_lo hj]; norm_num, between_of_ge (not_le.1 hlo).le h1⟩
    obtain ⟨z, hz, hbtw⟩ := hz
    have := abs_add_abs_le_of_zero_between hlip hz hbtw
    linarith [abs_nonneg (tri (detFreq j) s ^ 2)]
  by_cases ht : detSlot t = j <;> by_cases hs : detSlot s = j
  · rw [detPart_of_slot hj ht, detPart_of_slot hj hs, ← mul_sub, abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (hlip t s) hA.le
  · rw [detPart_of_slot hj ht, detPart_of_not_slot hs, sub_zero, abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (hend ht hs) hA.le
  · rw [detPart_of_not_slot ht, detPart_of_slot hj hs, zero_sub, abs_neg, abs_mul,
      abs_of_pos hA]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    have := hend hs ht
    rwa [abs_sub_comm s t] at this
  · rw [detPart_of_not_slot ht, detPart_of_not_slot hs, sub_self, abs_zero]
    positivity

/-- The bound `2^{-j} min(2, 4 N h)`, `N = 64^{3j-1}`, of the oscillation of slot `j` over a time
lag `h`. -/
def detBound (j : ℕ) (h : ℝ) : ℝ := lvlAmp j * min 2 (4 * lvlN (detFreq j) * h)

lemma abs_detPart_sub_le_detBound (j : ℕ) (t s : ℝ) :
    |detPart j t - detPart j s| ≤ detBound j |t - s| := by
  unfold detBound
  have hA := lvlAmp_pos j
  have h2 : |detPart j t - detPart j s| ≤ lvlAmp j * 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (detPart_nonneg _ _), abs_of_nonneg (detPart_nonneg _ _)]
    linarith [detPart_le j t, detPart_le j s]
  have hL : |detPart j t - detPart j s| ≤ lvlAmp j * (4 * lvlN (detFreq j) * |t - s|) := by
    refine (abs_detPart_sub_le j t s).trans ?_
    have hN := lvlN_pos (detFreq j)
    have h0 := abs_nonneg (t - s)
    have : π * lvlN (detFreq j) * |t - s| ≤ 4 * lvlN (detFreq j) * |t - s| := by
      have hpi : π ≤ 4 := pi_le_four
      have := mul_nonneg hN.le h0
      nlinarith
    exact mul_le_mul_of_nonneg_left this hA.le
  rw [mul_min_of_nonneg _ _ hA.le]
  exact le_min h2 hL

lemma detBound_nonneg (j : ℕ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ detBound j h := by
  unfold detBound
  have := lvlAmp_pos j
  have := lvlN_pos (detFreq j)
  positivity

/-- The oscillation of the drift over a time lag `|t - s|` is at most the sum of the bounds of
the two slots of `t` and `s`. -/
theorem abs_detDrive_sub_le (t s : ℝ) :
    |detDrive t - detDrive s| ≤ detBound (detSlot t) |t - s| + detBound (detSlot s) |t - s| := by
  unfold detDrive
  by_cases h : detSlot t = detSlot s
  · rw [h]
    have := abs_detPart_sub_le_detBound (detSlot s) t s
    have h0 : 0 ≤ detBound (detSlot s) |t - s| := (abs_nonneg _).trans this
    linarith
  · have e1 : detPart (detSlot t) s = 0 := detPart_of_not_slot (Ne.symm h)
    have e2 : detPart (detSlot s) t = 0 := detPart_of_not_slot h
    have := abs_detPart_sub_le_detBound (detSlot t) t s
    have := abs_detPart_sub_le_detBound (detSlot s) t s
    calc |detPart (detSlot t) t - detPart (detSlot s) s|
        = |(detPart (detSlot t) t - detPart (detSlot t) s)
          + (detPart (detSlot s) t - detPart (detSlot s) s)| := by rw [e1, e2]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The modulus `sup_j 2^{1-j} min(2, 4 N_j h)`, `N_j = 64^{3j-1}`, of `detDrive`. -/
def detModulus (h : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ j : ℕ, ENNReal.ofReal (2 * lvlAmp j) * min 2 (ENNReal.ofReal (4 * lvlN (detFreq j)) * h)

lemma ofReal_two_detBound_le (j : ℕ) (h : ℝ) :
    ENNReal.ofReal (2 * detBound j h) ≤ detModulus (ENNReal.ofReal h) := by
  refine le_trans (le_of_eq ?_) (le_iSup _ j)
  unfold detBound
  have hA := lvlAmp_pos j
  have hN := lvlN_pos (detFreq j)
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_min,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * lvlN (detFreq j)), ENNReal.ofReal_ofNat]

/-- `|detDrive t - detDrive s| ≤ detModulus(|t - s|)`. -/
theorem ofReal_abs_detDrive_sub_le (t s : ℝ) :
    ENNReal.ofReal |detDrive t - detDrive s| ≤ detModulus (ENNReal.ofReal |t - s|) := by
  refine (ENNReal.ofReal_le_ofReal (abs_detDrive_sub_le t s)).trans ?_
  have h0 := abs_nonneg (t - s)
  have ha := detBound_nonneg (detSlot t) h0
  have hb := detBound_nonneg (detSlot s) h0
  rcases le_total (detBound (detSlot t) |t - s|) (detBound (detSlot s) |t - s|) with h | h
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_two_detBound_le (detSlot s) _)
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_two_detBound_le (detSlot t) _)

lemma detModulus_mono : Monotone detModulus :=
  fun _ _ h => iSup_mono fun _ => mul_le_mul_right (min_le_min_left _ (mul_le_mul_right h _)) _

lemma detModulus_zero : detModulus 0 = 0 := by
  simp [detModulus]

lemma detModulus_le_four (h : ℝ≥0∞) : detModulus h ≤ 4 := by
  refine iSup_le fun k => ?_
  have h1 : ENNReal.ofReal (2 * lvlAmp k) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith [lvlAmp_le_one k])
  calc ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (4 * lvlN (detFreq k)) * h)
      ≤ 2 * 2 := mul_le_mul' h1 (min_le_left _ _)
    _ = 4 := by norm_num

lemma detFreq_mono {k K : ℕ} (h : k ≤ K) : detFreq k ≤ detFreq K := by unfold detFreq; omega

/-- The modulus is continuous at `0`. -/
lemma detModulus_continuousAt_zero : ContinuousAt detModulus 0 := by
  rw [ContinuousAt, detModulus_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, -, hpos, hle⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have he : 0 < e := ENNReal.ofReal_pos.1 hpos
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < e / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hNK := lvlN_pos (detFreq K)
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (e / (8 * lvlN (detFreq K))) :=
    ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [Iio_mem_nhds hδ] with h hh
  refine (iSup_le fun k => ?_).trans hle.le
  rcases le_or_gt K k with hk | hk
  · calc ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (4 * lvlN (detFreq k)) * h)
        ≤ ENNReal.ofReal (2 * lvlAmp k) * 2 := mul_le_mul_right (min_le_left _ _) _
      _ = ENNReal.ofReal (4 * lvlAmp k) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by have := lvlAmp_pos k; positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal e := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : lvlAmp k ≤ (1 / 2) ^ K :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
          linarith
  · have hA := lvlAmp_le_one k
    have hN := lvlN_mono (detFreq_mono hk.le)
    have hNk := lvlN_pos (detFreq k)
    have hh' : h ≤ ENNReal.ofReal (e / (8 * lvlN (detFreq K))) := hh.le
    calc ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (4 * lvlN (detFreq k)) * h)
        ≤ ENNReal.ofReal (2 * lvlAmp k) * (ENNReal.ofReal (4 * lvlN (detFreq k))
            * ENNReal.ofReal (e / (8 * lvlN (detFreq K)))) :=
          mul_le_mul_right ((min_le_right _ _).trans (mul_le_mul_right hh' _)) _
      _ = ENNReal.ofReal (2 * lvlAmp k * (4 * lvlN (detFreq k)
            * (e / (8 * lvlN (detFreq K))))) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * lvlN (detFreq k)),
            ← ENNReal.ofReal_mul (by have := lvlAmp_pos k; positivity)]
      _ ≤ ENNReal.ofReal e := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hA0 := (lvlAmp_pos k).le
          have h1 : 2 * lvlAmp k * (4 * lvlN (detFreq k) * (e / (8 * lvlN (detFreq K))))
              = lvlAmp k * (lvlN (detFreq k) / lvlN (detFreq K)) * e := by field_simp; ring
          rw [h1]
          have h2 : lvlN (detFreq k) / lvlN (detFreq K) ≤ 1 := (div_le_one hNK).2 hN
          have h3 : lvlAmp k * (lvlN (detFreq k) / lvlN (detFreq K)) ≤ 1 := by
            have := div_nonneg hNk.le hNK.le
            nlinarith
          nlinarith

/-! ### The partial sums -/

/-- `∑_{1 ≤ i < j} 4^{-i} / 4 = 1/12 - 4^{-j} / 3`: the sum of the integrals of `detDrive` over the
slots before slot `j`. -/
def detSum (j : ℕ) : ℝ := 1 / 12 - (1 / 4) ^ j / 3

lemma detSum_one : detSum 1 = 0 := by norm_num [detSum]

lemma detSum_succ (j : ℕ) : detSum (j + 1) = detSum j + (1 / 4) ^ j / 4 := by
  unfold detSum; rw [pow_succ]; ring

lemma detSum_mono : Monotone detSum := by
  intro a b hab
  unfold detSum
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hab
  linarith

lemma detSum_le (j : ℕ) : detSum j ≤ 1 / 12 := by
  unfold detSum
  have : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
  linarith

lemma detSum_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ detSum j := by
  rw [← detSum_one]; exact detSum_mono hj

/-! ### Left Riemann sums on the grids -/

/-- `sin²(θ) + sin²(θ + π/2) = 1` for the profile: a shift by `1 / N_k` of the time. -/
lemma tri_sq_add_shift (k : ℕ) (x : ℝ) : tri k x ^ 2 + tri k (x + 1 / lvlN k) ^ 2 = 1 := by
  unfold tri
  have hN := (lvlN_pos k).ne'
  have e : π * (lvlN k * (x + 1 / lvlN k) / 2) = π * (lvlN k * x / 2) + π / 2 := by
    field_simp
  rw [sq_abs, sq_abs, e, sin_add_pi_div_two]
  exact sin_sq_add_cos_sq _

/-- The squares of the profile of level `k` over one period on the grid of level `k + r`. -/
lemma sum_tri_sq_block (k r b : ℕ) :
    ∑ i ∈ Finset.range (2 * 64 ^ r), tri k (((b + i : ℕ) : ℝ) / lvlN (k + r)) ^ 2
      = (64 : ℝ) ^ r := by
  rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have h : ∀ i ∈ Finset.range (64 ^ r), tri k (((b + i : ℕ) : ℝ) / lvlN (k + r)) ^ 2
      + tri k (((b + (64 ^ r + i) : ℕ) : ℝ) / lvlN (k + r)) ^ 2 = 1 := by
    intro i _
    have e : (((b + (64 ^ r + i) : ℕ) : ℝ)) / lvlN (k + r)
        = ((b + i : ℕ) : ℝ) / lvlN (k + r) + 1 / lvlN k := by
      unfold lvlN
      push_cast
      rw [pow_add]
      field_simp
      ring
    rw [e]
    exact tri_sq_add_shift k _
  rw [Finset.sum_congr rfl h]
  simp

/-- The squares of the profile of level `k` over `n` periods on the grid of level `k + r`. -/
lemma sum_tri_sq_blocks (k r b n : ℕ) :
    ∑ i ∈ Finset.range (2 * 64 ^ r * n), tri k (((b + i : ℕ) : ℝ) / lvlN (k + r)) ^ 2
      = (64 : ℝ) ^ r * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h := sum_tri_sq_block k r (b + 2 * 64 ^ r * n)
    simp only [add_assoc] at h
    rw [h]
    push_cast
    ring

/-- The number of grid times of level `3(p+q)+2` in slot `p + 1`. -/
lemma detSlot_card (p q : ℕ) :
    ((2 * 64 ^ (3 * q) * 2 ^ (17 * p + 9) : ℕ) : ℝ)
      = lvlN (3 * (p + q) + 2) * (1 / 2) ^ (p + 2) := by
  have h := half_pow_mul_two_pow (p + 2) (17 * p + 18 * q + 10)
  rw [lvlN_eq_two_pow, show 6 * (3 * (p + q) + 2) = p + 2 + (17 * p + 18 * q + 10) by ring,
    mul_comm ((2 : ℝ) ^ (p + 2 + (17 * p + 18 * q + 10))) _, h]
  push_cast
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
  congr 1
  ring

/-- The left Riemann sum of `detDrive` over slot `p + 1` on the grid of level `3(p+q)+2`. -/
lemma sum_detDrive_slot (p q a : ℕ)
    (ha : (a : ℝ) = lvlN (3 * (p + q) + 2) * (lvlLo (p + 1) - 1 / 2)) :
    ∑ i ∈ Finset.range (2 * 64 ^ (3 * q) * 2 ^ (17 * p + 9)),
        detDrive (((a + i : ℕ) : ℝ) / lvlN (3 * (p + q) + 2))
      = lvlN (3 * (p + q) + 2) * ((1 / 4) ^ (p + 1) / 4) := by
  have hN := lvlN_pos (3 * (p + q) + 2)
  have hlen := detSlot_card p q
  have hterm : ∀ i ∈ Finset.range (2 * 64 ^ (3 * q) * 2 ^ (17 * p + 9)),
      detDrive (((a + i : ℕ) : ℝ) / lvlN (3 * (p + q) + 2))
        = lvlAmp (p + 1) * tri (3 * p + 2) (((a + i : ℕ) : ℝ) / lvlN (3 * p + 2 + 3 * q)) ^ 2 := by
    intro i hi
    have hi' : (i : ℝ) < lvlN (3 * (p + q) + 2) * (1 / 2) ^ (p + 2) := by
      rw [← hlen]; exact_mod_cast Finset.mem_range.1 hi
    have hslot : detSlot (((a + i : ℕ) : ℝ) / lvlN (3 * (p + q) + 2)) = p + 1 := by
      refine detSlot_eq (by omega) ?_ ?_
      · rw [le_div_iff₀ hN]
        push_cast
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith
      · rw [div_lt_iff₀ hN]
        push_cast
        have e : lvlLo (p + 1 + 1) - 1 / 2 = lvlLo (p + 1) - 1 / 2 + (1 / 2) ^ (p + 2) := by
          unfold lvlLo; rw [pow_succ (1 / 2 : ℝ) (p + 1)]; ring
        rw [e]
        nlinarith
    unfold detDrive
    rw [hslot, detPart_of_slot (by omega) hslot, detFreq_succ,
      show 3 * (p + q) + 2 = 3 * p + 2 + 3 * q by ring]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_tri_sq_blocks]
  have h2 : (64 : ℝ) ^ (3 * q) * ((2 ^ (17 * p + 9) : ℕ) : ℝ)
      = lvlN (3 * (p + q) + 2) * (1 / 2) ^ (p + 2) / 2 := by
    rw [← hlen]; push_cast; ring
  rw [h2]
  unfold lvlAmp
  have h3 : (1 / 2 : ℝ) ^ (p + 1) * (1 / 2) ^ (p + 2) = (1 / 4) ^ (p + 1) / 2 := by
    have h4 : (1 / 2 : ℝ) ^ (p + 1) * (1 / 2) ^ (p + 1) = (1 / 4) ^ (p + 1) := by
      rw [← mul_pow]; norm_num
    rw [pow_succ (1 / 2 : ℝ) (p + 1)]
    linear_combination (1 / 2 : ℝ) * h4
  linear_combination (lvlN (3 * (p + q) + 2) / 2) * h3

/-- The left Riemann sum of `detDrive` up to the left end of slot `j ≤ J + 2` on the grid of level
`3J + 2`. -/
lemma sum_detDrive_cum (J : ℕ) : ∀ j, 1 ≤ j → j ≤ J + 2 →
    ∃ a : ℕ, (a : ℝ) = lvlN (3 * J + 2) * (lvlLo j - 1 / 2) ∧
      ∑ i ∈ Finset.range a, detDrive ((i : ℝ) / lvlN (3 * J + 2))
        = lvlN (3 * J + 2) * detSum j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    exact ⟨0, by norm_num [lvlLo], by simp [detSum_one]⟩
  | succ j hj ih =>
    intro hjJ
    obtain ⟨a, ha, hsum⟩ := ih (by omega)
    obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, J = p + q := ⟨J - p, by omega⟩
    refine ⟨a + 2 * 64 ^ (3 * q) * 2 ^ (17 * p + 9), ?_, ?_⟩
    · rw [Nat.cast_add, detSlot_card, ha]
      unfold lvlLo
      rw [pow_succ (1 / 2 : ℝ) (p + 1)]
      ring
    · rw [Finset.sum_range_add, hsum, sum_detDrive_slot p q a ha, detSum_succ (p + 1)]
      ring

/-- On the grid of level `3J + 2`, `detDrive` vanishes at the grid times from the left end of slot
`J + 2` on. -/
lemma detDrive_grid_eq_zero (J i : ℕ)
    (hi : lvlN (3 * J + 2) * (lvlLo (J + 2) - 1 / 2) ≤ i) :
    detDrive ((i : ℝ) / lvlN (3 * J + 2)) = 0 := by
  have hN := lvlN_pos (3 * J + 2)
  set t := (i : ℝ) / lvlN (3 * J + 2) with ht
  by_cases h0 : detSlot t = 0
  · unfold detDrive; rw [h0]; simp [detPart]
  obtain ⟨h1, -, h3⟩ := detSlot_spec h0
  have hge : lvlLo (J + 2) - 1 / 2 ≤ t := by rw [ht, le_div_iff₀ hN, mul_comm]; exact hi
  have hlt : J + 2 < detSlot t + 1 := lvlLo_strictMono.lt_iff_lt.1 (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, detSlot t = J + 2 + r := ⟨detSlot t - (J + 2), by omega⟩
  unfold detDrive
  rw [detPart_of_slot h1 rfl, hr]
  have hf : detFreq (J + 2 + r) = 3 * J + 2 + (3 * r + 2) + 1 := by unfold detFreq; omega
  have hz : tri (detFreq (J + 2 + r)) t = 0 := by
    refine tri_eq_zero_of_int (32 * 64 ^ (3 * r + 2) * i) ?_
    rw [hf, ht]
    unfold lvlN
    rw [pow_succ, pow_add]
    field_simp
    push_cast
    ring
  rw [hz]
  ring

/-- On the grid of level `3J + 2`, the left Riemann sum of `detDrive` over the grid times before
`n / 64^{3J+2}` is `64^{3J+2} detSum (J + 2)` from the left end of slot `J + 2` on. -/
theorem sum_detDrive_grid (J n : ℕ)
    (hn : lvlN (3 * J + 2) * (lvlLo (J + 2) - 1 / 2) ≤ n) :
    ∑ i ∈ Finset.range n, detDrive ((i : ℝ) / lvlN (3 * J + 2))
      = lvlN (3 * J + 2) * detSum (J + 2) := by
  obtain ⟨a, ha, hsum⟩ := sum_detDrive_cum J (J + 2) (by omega) le_rfl
  have han : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact hn
    exact_mod_cast this
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a) han,
    ← Finset.range_eq_Ico, hsum, Finset.sum_eq_zero, add_zero]
  intro i hi
  refine detDrive_grid_eq_zero J i ?_
  rw [← ha]
  exact_mod_cast (Finset.mem_Ico.1 hi).1

/-! ### The integral -/

lemma intervalIntegrable_detDrive (a b : ℝ) : IntervalIntegrable detDrive volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    measurable_detDrive.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (detDrive_nonneg x)]
  exact detDrive_le_one x

/-- The integral of the square of the profile between two of its zeros. -/
lemma integral_tri_sq (k : ℕ) {u v : ℝ} (mu mv : ℤ) (hu : lvlN k * u / 2 = mu)
    (hv : lvlN k * v / 2 = mv) : ∫ x in u..v, tri k x ^ 2 = (v - u) / 2 := by
  have hN := lvlN_pos k
  have hc : π * lvlN k / 2 ≠ 0 := by positivity
  have e : ∀ x, tri k x ^ 2 = sin (π * lvlN k / 2 * x) ^ 2 := fun x => by
    unfold tri; rw [sq_abs]; congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left (fun y => sin y ^ 2) hc, integral_sin_sq]
  have su : sin (π * lvlN k / 2 * u) = 0 := by
    rw [show π * lvlN k / 2 * u = (mu : ℝ) * π by rw [← hu]; ring, sin_int_mul_pi]
  have sv : sin (π * lvlN k / 2 * v) = 0 := by
    rw [show π * lvlN k / 2 * v = (mv : ℝ) * π by rw [← hv]; ring, sin_int_mul_pi]
  rw [su, sv, smul_eq_mul]
  field_simp
  ring

/-- The integral of `detDrive` over slot `j` is `4^{-j} / 4`. -/
lemma integral_detDrive_slot {j : ℕ} (hj : 1 ≤ j) :
    ∫ x in (lvlLo j - 1 / 2)..(lvlLo (j + 1) - 1 / 2), detDrive x = (1 / 4) ^ j / 4 := by
  have hlt : lvlLo j - 1 / 2 < lvlLo (j + 1) - 1 / 2 := by
    have := lvlLo_strictMono (Nat.lt_succ_self j); linarith
  have hcongr : Set.EqOn detDrive (fun x => lvlAmp j * tri (detFreq j) x ^ 2)
      (Set.uIcc (lvlLo j - 1 / 2) (lvlLo (j + 1) - 1 / 2)) := by
    intro x hx
    change detDrive x = lvlAmp j * tri (detFreq j) x ^ 2
    rw [Set.uIcc_of_le hlt.le] at hx
    rcases lt_or_eq_of_le hx.2 with hx2 | hx2
    · have hslot := detSlot_eq hj hx.1 hx2
      unfold detDrive
      rw [hslot, detPart_of_slot hj hslot]
    · have hslot : detSlot x = j + 1 := by
        refine detSlot_eq (by omega) hx2.ge ?_
        rw [hx2]
        have := lvlLo_strictMono (Nat.lt_succ_self (j + 1)); linarith
      unfold detDrive
      rw [hslot, detPart_of_slot (by omega) hslot, hx2, tri_detFreq_lo (by omega),
        tri_detFreq_hi hj]
      ring
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, detFreq_succ,
    integral_tri_sq _ _ _ (detFreq_lo p) (detFreq_hi p)]
  unfold lvlAmp lvlLo
  have h3 : (1 / 2 : ℝ) ^ (p + 1) * (1 / 2) ^ (p + 1) = (1 / 4) ^ (p + 1) := by
    rw [← mul_pow]; norm_num
  rw [pow_succ (1 / 2 : ℝ) (p + 1)]
  linear_combination (1 / 4 : ℝ) * h3

/-- The integral of `detDrive` up to the left end of slot `j` is `detSum j`. -/
lemma integral_detDrive_cum : ∀ j, 1 ≤ j →
    ∫ x in (0 : ℝ)..(lvlLo j - 1 / 2), detDrive x = detSum j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num [lvlLo, detSum_one]
  | succ j hj ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_detDrive _ _)
      (intervalIntegrable_detDrive _ _), ih, integral_detDrive_slot hj, detSum_succ]

/-- The primitive `∫_{[0, t]} detDrive`. -/
def detPrim (t : ℝ) : ℝ := ∫ s in Set.Icc 0 t, detDrive s

lemma integrableOn_detDrive_Icc (a b : ℝ) : IntegrableOn detDrive (Set.Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    measurable_detDrive.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (detDrive_nonneg x)]
  exact detDrive_le_one x

lemma detPrim_eq {t : ℝ} (ht : 0 ≤ t) : detPrim t = ∫ s in (0 : ℝ)..t, detDrive s := by
  rw [intervalIntegral.integral_of_le ht, detPrim, integral_Icc_eq_integral_Ioc]

lemma detPrim_nonneg (t : ℝ) : 0 ≤ detPrim t :=
  setIntegral_nonneg measurableSet_Icc fun x _ => detDrive_nonneg x

lemma detPrim_mono : Monotone detPrim := by
  intro s t hst
  exact setIntegral_mono_set (integrableOn_detDrive_Icc 0 t)
    (ae_of_all _ fun x => detDrive_nonneg x)
    (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hst))

lemma detPrim_le_one {t : ℝ} (ht : t ≤ 1) : detPrim t ≤ 1 := by
  refine (detPrim_mono ht).trans ?_
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    (f := detDrive) (C := 1) (by simp) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (detDrive_nonneg x)]; exact detDrive_le_one x
  have h2 : (volume (Set.Icc (0 : ℝ) 1)).toReal = 1 := by simp
  rw [Real.norm_eq_abs] at h
  unfold detPrim
  have := le_abs_self (∫ s in Set.Icc (0 : ℝ) 1, detDrive s)
  simp only [Measure.real] at h
  linarith

/-- The primitive of `detDrive` is at least `detSum j` from `1/2` on. -/
theorem detSum_le_detPrim {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 1 / 2 ≤ t) :
    detSum j ≤ detPrim t := by
  have h0 : 0 ≤ lvlLo j - 1 / 2 := by
    have := lvlLo_strictMono.monotone hj
    have e : lvlLo 1 = 1 / 2 := by norm_num [lvlLo]
    linarith
  rw [← integral_detDrive_cum j hj, ← detPrim_eq h0]
  exact detPrim_mono (by linarith [lvlLo_lt_one j])

end MVFBSDE
