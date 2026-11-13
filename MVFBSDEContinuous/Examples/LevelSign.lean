/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.FutureBrownian

/-!
# A continuous random field that reads the current Brownian increment on infinitely many grids

On a Brownian setting `S` in dimension one, with Brownian motion `B`, the field
`S.levelSign ω t` is built from levels `k ≥ 1`. Level `k` lives on the window
`[ℓ_k, ℓ_{k+1})`, `ℓ_k = 1 - 2^{-k}`, uses the grid of mesh `1/N_k`, `N_k = 64^k`, and has the
amplitude `2^{-k}`: on its window the field is
`2^{-k} |sin(π N_k t / 2)| sgn⁺(B_{(2m+2)/N_k} - B_{(2m+1)/N_k})`, `m = ⌊N_k t / 2⌋`.
The factor `|sin|` vanishes at the even points `2m / N_k`, where the sign may change, and at the
ends of the window; it is `1` at the odd points.

* `levelSign` is measurable jointly in `(ω, t)` and bounded by `1/2`.
* `abs_levelSign_sub_le`: `|c(t) - c(s)| ≤ 2 sup_k min(2 · 2^{-k}, 2^{-k} · 2 N_k |t - s|)` for
  every `ω`, so the field has the deterministic modulus `levelModulus`, which is monotone, vanishes
  at `0` and is continuous there. The coefficients built from it satisfy (H.2).
* `levelSign_mul_increment`: on the grid `π_{N_K}` with `T = 1`, at a grid time `t_j` with
  `N_K ℓ_K ≤ j`, `c(t_j) (B_{t_{j+1}} - B_{t_j}) = e_j |B_{t_{j+1}} - B_{t_j}|`, where
  `e_j = 2^{-K}` for odd `j` in the window of level `K` and `e_j = 0` otherwise: the field reads
  the increment of the current step at every odd grid time of the window, and vanishes at the
  later grid times.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace MVFBSDE

/-! ### Levels and windows -/

/-- The number of steps `N_k = 64^k` of the grid of level `k`. -/
def lvlN (k : ℕ) : ℝ := 64 ^ k

/-- The amplitude `2^{-k}` of level `k`. -/
def lvlAmp (k : ℕ) : ℝ := (1 / 2) ^ k

/-- The left end `ℓ_k = 1 - 2^{-k}` of the window of level `k`. -/
def lvlLo (k : ℕ) : ℝ := 1 - (1 / 2) ^ k

/-- `t` lies in the window `[ℓ_k, ℓ_{k+1})` of a level `k ≥ 1`. -/
def InLevel (k : ℕ) (t : ℝ) : Prop := 1 ≤ k ∧ lvlLo k ≤ t ∧ t < lvlLo (k + 1)

lemma lvlN_pos (k : ℕ) : 0 < lvlN k := by unfold lvlN; positivity

lemma lvlAmp_pos (k : ℕ) : 0 < lvlAmp k := by unfold lvlAmp; positivity

lemma lvlAmp_le_half {k : ℕ} (hk : 1 ≤ k) : lvlAmp k ≤ 1 / 2 := by
  unfold lvlAmp
  calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 2 := by norm_num

lemma lvlLo_strictMono : StrictMono lvlLo := by
  intro a b hab
  unfold lvlLo
  have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hab
  linarith

lemma lvlLo_lt_one (k : ℕ) : lvlLo k < 1 := by
  unfold lvlLo
  have : (0 : ℝ) < (1 / 2) ^ k := by positivity
  linarith

lemma inLevel_unique {k k' : ℕ} {t : ℝ} (h : InLevel k t) (h' : InLevel k' t) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := lvlLo_strictMono.monotone (Nat.succ_le_of_lt hlt)
    linarith [h.2.2, h'.2.1]
  · have := lvlLo_strictMono.monotone (Nat.succ_le_of_lt hlt)
    linarith [h.2.1, h'.2.2]

open Classical in
/-- The level whose window contains `t`, and `0` when there is none. -/
def level (t : ℝ) : ℕ := if h : ∃ k, InLevel k t then Nat.find h else 0

lemma level_eq {k : ℕ} {t : ℝ} (h : InLevel k t) : level t = k := by
  have hex : ∃ k, InLevel k t := ⟨k, h⟩
  classical
  unfold level
  rw [dif_pos hex]
  exact inLevel_unique (Nat.find_spec hex) h

lemma inLevel_level {t : ℝ} (h : level t ≠ 0) : InLevel (level t) t := by
  classical
  unfold level at h ⊢
  by_cases hex : ∃ k, InLevel k t
  · rw [dif_pos hex]; exact Nat.find_spec hex
  · rw [dif_neg hex] at h; exact absurd rfl h

lemma level_eq_zero_iff {t : ℝ} : level t = 0 ↔ ∀ k, ¬ InLevel k t := by
  constructor
  · intro h k hk
    rw [level_eq hk] at h
    exact absurd hk.1 (by omega)
  · intro h
    by_contra h0
    exact h _ (inLevel_level h0)

lemma level_eq_iff {k : ℕ} (hk : 1 ≤ k) {t : ℝ} : level t = k ↔ InLevel k t := by
  constructor
  · intro h
    have h0 : level t ≠ 0 := by omega
    have := inLevel_level h0
    rwa [h] at this
  · exact level_eq

lemma measurableSet_inLevel (k : ℕ) : MeasurableSet {t : ℝ | InLevel k t} := by
  by_cases hk : 1 ≤ k
  · have : {t : ℝ | InLevel k t} = Set.Ico (lvlLo k) (lvlLo (k + 1)) := by
      ext t; simp [InLevel, hk]
    rw [this]; exact measurableSet_Ico
  · have : {t : ℝ | InLevel k t} = ∅ := by
      ext t; simp [InLevel, hk]
    rw [this]; exact MeasurableSet.empty

lemma measurable_level : Measurable level := by
  refine measurable_to_countable' fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : level ⁻¹' {0} = (⋃ k, {t : ℝ | InLevel k t})ᶜ := by
      ext t; simp [level_eq_zero_iff]
    rw [this]
    exact (MeasurableSet.iUnion fun k => measurableSet_inLevel k).compl
  · have : level ⁻¹' {k} = {t : ℝ | InLevel k t} := by
      ext t; simp [level_eq_iff hk]
    rw [this]
    exact measurableSet_inLevel k

/-! ### The profile `|sin(π N_k t / 2)|` -/

/-- The profile `|sin(π N_k t / 2)|` of level `k`: `1` at the odd points of the grid of mesh
`1/N_k`, `0` at the even ones. -/
def tri (k : ℕ) (t : ℝ) : ℝ := |sin (π * (lvlN k * t / 2))|

lemma tri_nonneg (k : ℕ) (t : ℝ) : 0 ≤ tri k t := abs_nonneg _

lemma tri_le_one (k : ℕ) (t : ℝ) : tri k t ≤ 1 := abs_sin_le_one _

/-- The profile is Lipschitz with constant `π N_k / 2`. -/
lemma abs_tri_sub_le (k : ℕ) (t s : ℝ) : |tri k t - tri k s| ≤ π * lvlN k / 2 * |t - s| := by
  unfold tri
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sin_sub_sin_le _ _).trans (le_of_eq ?_))
  rw [show π * (lvlN k * t / 2) - π * (lvlN k * s / 2) = π * lvlN k / 2 * (t - s) by ring,
    abs_mul, abs_of_pos (by have := lvlN_pos k; positivity)]

lemma tri_eq_zero_of_int {k : ℕ} {t : ℝ} (m : ℤ) (h : lvlN k * t / 2 = m) : tri k t = 0 := by
  unfold tri
  rw [h, mul_comm, sin_int_mul_pi, abs_zero]

/-- The profile vanishes at the even points `2m / N_k`. -/
lemma tri_even (k : ℕ) (m : ℤ) : tri k (2 * m / lvlN k) = 0 :=
  tri_eq_zero_of_int m (by field_simp [(lvlN_pos k).ne'])

lemma lvlN_mul_half_pow (k : ℕ) : lvlN k * (1 / 2) ^ k = 32 ^ k := by
  unfold lvlN
  rw [← mul_pow]; norm_num

/-- The profile of level `k ≥ 1` vanishes at the left end of its window. -/
lemma tri_lvlLo {k : ℕ} (hk : 1 ≤ k) : tri k (lvlLo k) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine tri_eq_zero_of_int (32 * 64 ^ k - 16 * 32 ^ k) ?_
  have h := lvlN_mul_half_pow (k + 1)
  unfold lvlLo
  rw [mul_sub, mul_one, h]
  unfold lvlN
  push_cast
  ring

/-- The profile of level `k ≥ 1` vanishes at the right end of its window. -/
lemma tri_lvlLo_succ {k : ℕ} (hk : 1 ≤ k) : tri k (lvlLo (k + 1)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine tri_eq_zero_of_int (32 * 64 ^ k - 8 * 32 ^ k) ?_
  have h := lvlN_mul_half_pow (k + 1)
  unfold lvlLo
  rw [mul_sub, mul_one, pow_succ (1 / 2 : ℝ) (k + 1), ← mul_assoc, h]
  unfold lvlN
  push_cast
  ring

/-! ### The field -/

/-- The index `m = ⌊N_k t / 2⌋` of the pair of steps `[2m/N_k, (2m+2)/N_k)` of level `k` that
contains `t`. -/
def cellIdx (k : ℕ) (t : ℝ) : ℤ := ⌊lvlN k * t / 2⌋

lemma measurable_cellIdx (k : ℕ) : Measurable (cellIdx k) :=
  Int.measurable_floor.comp ((measurable_const.mul measurable_id).div_const 2)

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The sign `sgn⁺(B_{(2m+2)/N_k} - B_{(2m+1)/N_k})` of the increment over the odd step of the
pair `m` of level `k`. -/
def pairSign (k : ℕ) (ω : Ω) (m : ℤ) : ℝ :=
  sgnPlus (S.B ((2 * m + 2) / lvlN k) ω - S.B ((2 * m + 1) / lvlN k) ω)

lemma measurable_pairSign (k : ℕ) (m : ℤ) : Measurable fun ω => S.pairSign k ω m :=
  measurable_sgnPlus.comp ((S.measurable_B _).sub (S.measurable_B _))

lemma abs_pairSign (k : ℕ) (ω : Ω) (m : ℤ) : |S.pairSign k ω m| = 1 := abs_sgnPlus _

/-- The field of level `k`: `2^{-k} |sin(π N_k t / 2)| sgn⁺(…)` on the window of level `k ≥ 1`,
`0` elsewhere. -/
def levelPart (k : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  if level t = k ∧ 1 ≤ k then lvlAmp k * tri k t * S.pairSign k ω (cellIdx k t) else 0

/-- The field `c(ω, t)`: the field of the level whose window contains `t`. -/
def levelSign (ω : Ω) (t : ℝ) : ℝ := S.levelPart (level t) ω t

lemma measurable_levelPart (k : ℕ) : Measurable fun x : Ω × ℝ => S.levelPart k x.1 x.2 := by
  have hsign : Measurable fun x : Ω × ℝ => S.pairSign k x.1 (cellIdx k x.2) := by
    have h : Measurable fun x : Ω × ℤ => S.pairSign k x.1 x.2 := by
      refine measurable_from_prod_countable_left fun m => ?_
      exact S.measurable_pairSign k m
    have h2 : Measurable fun x : Ω × ℝ => (x.1, cellIdx k x.2) :=
      measurable_fst.prodMk ((measurable_cellIdx k).comp measurable_snd)
    exact @Measurable.comp _ _ _ _ _ _ (fun x : Ω × ℤ => S.pairSign k x.1 x.2)
      (fun x : Ω × ℝ => (x.1, cellIdx k x.2)) h h2
  have htri : Measurable fun x : Ω × ℝ => tri k x.2 := by
    have hc : Continuous (tri k) := by
      unfold tri
      exact continuous_abs.comp (continuous_sin.comp (continuous_const.mul
        ((continuous_const.mul continuous_id).div_const 2)))
    exact hc.measurable.comp measurable_snd
  have hset : MeasurableSet {x : Ω × ℝ | level x.2 = k} :=
    (measurable_level.comp measurable_snd) (measurableSet_singleton k)
  by_cases hk : 1 ≤ k
  · have heq : (fun x : Ω × ℝ => S.levelPart k x.1 x.2) = Set.piecewise
        {x : Ω × ℝ | level x.2 = k}
        (fun x => lvlAmp k * tri k x.2 * S.pairSign k x.1 (cellIdx k x.2)) (fun _ => 0) := by
      funext x
      by_cases hx : level x.2 = k
      · simp [levelPart, Set.piecewise, hx, hk]
      · simp [levelPart, Set.piecewise, hx]
    rw [heq]
    exact Measurable.piecewise hset ((measurable_const.mul htri).mul hsign) measurable_const
  · have heq : (fun x : Ω × ℝ => S.levelPart k x.1 x.2) = fun _ => 0 := by
      funext x; simp [levelPart, hk]
    rw [heq]; exact measurable_const

/-- `S.levelSign` is measurable jointly in `(ω, t)`. -/
theorem measurable_levelSign_uncurry : Measurable fun x : Ω × ℝ => S.levelSign x.1 x.2 := by
  have h : Measurable fun x : (Ω × ℝ) × ℕ => S.levelPart x.2 x.1.1 x.1.2 :=
    measurable_from_prod_countable_left fun k => S.measurable_levelPart k
  exact h.comp (measurable_id.prodMk (measurable_level.comp measurable_snd))

lemma measurable_levelSign (t : ℝ) : Measurable fun ω => S.levelSign ω t :=
  S.measurable_levelSign_uncurry.comp (measurable_id.prodMk measurable_const)

lemma abs_levelPart_le (k : ℕ) (ω : Ω) (t : ℝ) : |S.levelPart k ω t| ≤ lvlAmp k := by
  unfold levelPart
  split_ifs
  · rw [abs_mul, abs_mul, S.abs_pairSign, mul_one, abs_of_pos (lvlAmp_pos k),
      abs_of_nonneg (tri_nonneg k t)]
    exact mul_le_of_le_one_right (lvlAmp_pos k).le (tri_le_one k t)
  · simp [(lvlAmp_pos k).le]

/-- The field is bounded by `1/2`. -/
lemma abs_levelSign_le (ω : Ω) (t : ℝ) : |S.levelSign ω t| ≤ 1 / 2 := by
  unfold levelSign levelPart
  split_ifs with h
  · exact (S.abs_levelPart_le _ ω t).trans (lvlAmp_le_half h.2) |>.trans_eq' (by
      unfold levelPart; rw [if_pos h])
  · simp

end BrownianSetting


/-! ### Time regularity -/

/-- If `f` is `L`-Lipschitz and vanishes at a point `z` between `t` and `s`, then
`|f t| + |f s| ≤ L |t - s|`. -/
lemma abs_add_abs_le_of_zero_between {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) {t s z : ℝ} (hz : f z = 0)
    (hbtw : |t - z| + |z - s| = |t - s|) : |f t| + |f s| ≤ L * |t - s| := by
  have h1 := hf t z
  have h2 := hf z s
  rw [hz, sub_zero] at h1
  rw [hz, zero_sub, abs_neg] at h2
  rw [← hbtw, mul_add]
  linarith

lemma between_of_le {t s z : ℝ} (h1 : t ≤ z) (h2 : z ≤ s) : |t - z| + |z - s| = |t - s| := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

lemma between_of_ge {t s z : ℝ} (h1 : s ≤ z) (h2 : z ≤ t) : |t - z| + |z - s| = |t - s| := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- The bound `2^{-k} min(2, 2 N_k h)` of the oscillation of level `k` over a time lag `h`. -/
def lvlBound (k : ℕ) (h : ℝ) : ℝ := lvlAmp k * min 2 (2 * lvlN k * h)

lemma cellIdx_mono (k : ℕ) {t s : ℝ} (h : t ≤ s) : cellIdx k t ≤ cellIdx k s := by
  unfold cellIdx
  exact Int.floor_mono (by have := lvlN_pos k; gcongr)

/-- Between two times in different pairs of steps of level `k` lies an even point. -/
lemma exists_even_between (k : ℕ) {t s : ℝ} (h : cellIdx k t < cellIdx k s) :
    ∃ z, t ≤ z ∧ z ≤ s ∧ tri k z = 0 := by
  have hN := lvlN_pos k
  refine ⟨2 * cellIdx k s / lvlN k, ?_, ?_, tri_even k _⟩
  · have h1 : lvlN k * t / 2 < cellIdx k t + 1 := Int.lt_floor_add_one _
    have h2 : (cellIdx k t : ℝ) + 1 ≤ cellIdx k s := by exact_mod_cast h
    rw [le_div_iff₀ hN]
    nlinarith
  · have h1 : (cellIdx k s : ℝ) ≤ lvlN k * s / 2 := Int.floor_le _
    rw [div_le_iff₀ hN]
    nlinarith

lemma abs_tri_add_tri_le {k : ℕ} {t s : ℝ} (h : cellIdx k t ≠ cellIdx k s) :
    |tri k t| + |tri k s| ≤ π * lvlN k / 2 * |t - s| := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨z, h1, h2, hz⟩ := exists_even_between k h
    exact abs_add_abs_le_of_zero_between (abs_tri_sub_le k) hz (between_of_le h1 h2)
  · obtain ⟨z, h1, h2, hz⟩ := exists_even_between k h
    have := abs_add_abs_le_of_zero_between (abs_tri_sub_le k) hz (between_of_le h1 h2)
    rw [abs_sub_comm s t] at this
    linarith

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

lemma levelPart_of_level {k : ℕ} {ω : Ω} {t : ℝ} (hk : 1 ≤ k) (ht : level t = k) :
    S.levelPart k ω t = lvlAmp k * tri k t * S.pairSign k ω (cellIdx k t) := by
  simp [levelPart, ht, hk]

lemma levelPart_of_not_level {k : ℕ} {ω : Ω} {t : ℝ} (ht : ¬ level t = k) :
    S.levelPart k ω t = 0 := by
  simp [levelPart, ht]

/-- The field of one level is Lipschitz in time with constant `2^{-k} π N_k / 2`, for every
`ω`. -/
lemma abs_levelPart_sub_le (k : ℕ) (ω : Ω) (t s : ℝ) :
    |S.levelPart k ω t - S.levelPart k ω s| ≤ lvlAmp k * (π * lvlN k / 2 * |t - s|) := by
  have hA := lvlAmp_pos k
  have hL : 0 ≤ π * lvlN k / 2 * |t - s| := by have := lvlN_pos k; positivity
  by_cases hk : 1 ≤ k
  swap
  · simp only [levelPart, hk, and_false, if_false, sub_self, abs_zero]; positivity
  have hpair : ∀ m, |S.pairSign k ω m| = 1 := S.abs_pairSign k ω
  by_cases ht : level t = k <;> by_cases hs : level s = k
  · rw [S.levelPart_of_level hk ht, S.levelPart_of_level hk hs]
    by_cases hc : cellIdx k t = cellIdx k s
    · rw [hc, ← sub_mul, ← mul_sub, abs_mul, abs_mul, hpair, mul_one, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left (abs_tri_sub_le k t s) hA.le
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hpair, hpair, mul_one, mul_one, abs_of_pos hA,
        ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_tri_add_tri_le hc) hA.le
  · -- `t` in the window, `s` outside
    rw [S.levelPart_of_level hk ht, S.levelPart_of_not_level hs, sub_zero, abs_mul, abs_mul,
      hpair, mul_one, abs_of_pos hA]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    have hin := (level_eq_iff hk).1 ht
    have hout : ¬ InLevel k s := fun h => hs (level_eq h)
    have hz : ∃ z, tri k z = 0 ∧ |t - z| + |z - s| = |t - s| := by
      by_cases hlo : lvlLo k ≤ s
      · have hhi : lvlLo (k + 1) ≤ s := by
          by_contra hh; exact hout ⟨hk, hlo, not_le.1 hh⟩
        exact ⟨_, tri_lvlLo_succ hk, between_of_le hin.2.2.le hhi⟩
      · exact ⟨_, tri_lvlLo hk, between_of_ge (not_le.1 hlo).le hin.2.1⟩
    obtain ⟨z, hz, hbtw⟩ := hz
    have := abs_add_abs_le_of_zero_between (abs_tri_sub_le k) hz hbtw
    linarith [abs_nonneg (tri k s)]
  · -- `s` in the window, `t` outside
    rw [S.levelPart_of_not_level ht, S.levelPart_of_level hk hs, zero_sub, abs_neg, abs_mul,
      abs_mul, hpair, mul_one, abs_of_pos hA]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    have hin := (level_eq_iff hk).1 hs
    have hout : ¬ InLevel k t := fun h => ht (level_eq h)
    have hz : ∃ z, tri k z = 0 ∧ |s - z| + |z - t| = |s - t| := by
      by_cases hlo : lvlLo k ≤ t
      · have hhi : lvlLo (k + 1) ≤ t := by
          by_contra hh; exact hout ⟨hk, hlo, not_le.1 hh⟩
        exact ⟨_, tri_lvlLo_succ hk, between_of_le hin.2.2.le hhi⟩
      · exact ⟨_, tri_lvlLo hk, between_of_ge (not_le.1 hlo).le hin.2.1⟩
    obtain ⟨z, hz, hbtw⟩ := hz
    have := abs_add_abs_le_of_zero_between (abs_tri_sub_le k) hz hbtw
    rw [abs_sub_comm s t] at this
    linarith [abs_nonneg (tri k t)]
  · rw [S.levelPart_of_not_level ht, S.levelPart_of_not_level hs, sub_self, abs_zero]
    positivity

lemma abs_levelPart_sub_le_lvlBound (k : ℕ) (ω : Ω) (t s : ℝ) :
    |S.levelPart k ω t - S.levelPart k ω s| ≤ lvlBound k |t - s| := by
  unfold lvlBound
  have hA := lvlAmp_pos k
  have h2 : |S.levelPart k ω t - S.levelPart k ω s| ≤ lvlAmp k * 2 := by
    refine (abs_sub _ _).trans ?_
    have h1 := S.abs_levelPart_le k ω t
    have h2 := S.abs_levelPart_le k ω s
    linarith
  have hL : |S.levelPart k ω t - S.levelPart k ω s| ≤ lvlAmp k * (2 * lvlN k * |t - s|) := by
    refine (S.abs_levelPart_sub_le k ω t s).trans ?_
    have hN := lvlN_pos k
    have h0 := abs_nonneg (t - s)
    have : π * lvlN k / 2 * |t - s| ≤ 2 * lvlN k * |t - s| := by
      have hpi : π / 2 ≤ 2 := by linarith [pi_le_four]
      have := mul_nonneg hN.le h0
      nlinarith
    exact mul_le_mul_of_nonneg_left this hA.le
  rw [mul_min_of_nonneg _ _ hA.le]
  exact le_min h2 hL

/-- The oscillation of the field over a time lag `|t - s|` is at most the sum of the bounds of the
two levels of `t` and `s`. -/
theorem abs_levelSign_sub_le (ω : Ω) (t s : ℝ) :
    |S.levelSign ω t - S.levelSign ω s|
      ≤ lvlBound (level t) |t - s| + lvlBound (level s) |t - s| := by
  unfold levelSign
  by_cases h : level t = level s
  · rw [h]
    have := S.abs_levelPart_sub_le_lvlBound (level s) ω t s
    have h0 : 0 ≤ lvlBound (level s) |t - s| := (abs_nonneg _).trans this
    linarith
  · have e1 : S.levelPart (level t) ω s = 0 := S.levelPart_of_not_level (Ne.symm h)
    have e2 : S.levelPart (level s) ω t = 0 := S.levelPart_of_not_level h
    have := S.abs_levelPart_sub_le_lvlBound (level t) ω t s
    have := S.abs_levelPart_sub_le_lvlBound (level s) ω t s
    calc |S.levelPart (level t) ω t - S.levelPart (level s) ω s|
        = |(S.levelPart (level t) ω t - S.levelPart (level t) ω s)
          + (S.levelPart (level s) ω t - S.levelPart (level s) ω s)| := by rw [e1, e2]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end BrownianSetting

/-- The modulus `ω̄(h) = sup_k 2^{1-k} min(2, 2 N_k h)` of the field `levelSign`. -/
def levelModulus (h : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (2 * lvlN k) * h)

lemma lvlBound_nonneg (k : ℕ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ lvlBound k h := by
  unfold lvlBound
  have := lvlAmp_pos k
  have := lvlN_pos k
  positivity

lemma ofReal_two_lvlBound_le (k : ℕ) (h : ℝ) :
    ENNReal.ofReal (2 * lvlBound k h) ≤ levelModulus (ENNReal.ofReal h) := by
  refine le_trans (le_of_eq ?_) (le_iSup _ k)
  unfold lvlBound
  have hA := lvlAmp_pos k
  have hN := lvlN_pos k
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_min,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * lvlN k), ENNReal.ofReal_ofNat]

/-- `|c(t) - c(s)| ≤ ω̄(|t - s|)` for every `ω`. -/
theorem BrownianSetting.ofReal_abs_levelSign_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : BrownianSetting P 1) (ω : Ω) (t s : ℝ) :
    ENNReal.ofReal |S.levelSign ω t - S.levelSign ω s|
      ≤ levelModulus (ENNReal.ofReal |t - s|) := by
  refine (ENNReal.ofReal_le_ofReal (S.abs_levelSign_sub_le ω t s)).trans ?_
  have h0 := abs_nonneg (t - s)
  have ha := lvlBound_nonneg (level t) h0
  have hb := lvlBound_nonneg (level s) h0
  rcases le_total (lvlBound (level t) |t - s|) (lvlBound (level s) |t - s|) with h | h
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_two_lvlBound_le (level s) _)
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_two_lvlBound_le (level t) _)

lemma levelModulus_mono : Monotone levelModulus :=
  fun _ _ h => iSup_mono fun _ => mul_le_mul_right (min_le_min_left _ (mul_le_mul_right h _)) _

lemma levelModulus_zero : levelModulus 0 = 0 := by
  simp [levelModulus]

lemma lvlAmp_le_one (k : ℕ) : lvlAmp k ≤ 1 := by
  unfold lvlAmp; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma levelModulus_le_four (h : ℝ≥0∞) : levelModulus h ≤ 4 := by
  refine iSup_le fun k => ?_
  have h1 : ENNReal.ofReal (2 * lvlAmp k) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith [lvlAmp_le_one k])
  calc ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (2 * lvlN k) * h)
      ≤ 2 * 2 := mul_le_mul' h1 (min_le_left _ _)
    _ = 4 := by norm_num

lemma lvlN_mono {k K : ℕ} (h : k ≤ K) : lvlN k ≤ lvlN K := by
  unfold lvlN; exact pow_le_pow_right₀ (by norm_num) h

/-- The modulus is continuous at `0`. -/
lemma levelModulus_continuousAt_zero : ContinuousAt levelModulus 0 := by
  rw [ContinuousAt, levelModulus_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, -, hpos, hle⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have he : 0 < e := ENNReal.ofReal_pos.1 hpos
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < e / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hNK := lvlN_pos K
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (e / (4 * lvlN K)) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [Iio_mem_nhds hδ] with h hh
  refine (iSup_le fun k => ?_).trans hle.le
  rcases le_or_gt K k with hk | hk
  · -- a fine level: the amplitude is small
    calc ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (2 * lvlN k) * h)
        ≤ ENNReal.ofReal (2 * lvlAmp k) * 2 := mul_le_mul_right (min_le_left _ _) _
      _ = ENNReal.ofReal (4 * lvlAmp k) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by have := lvlAmp_pos k; positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal e := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : lvlAmp k ≤ (1 / 2) ^ K :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
          linarith
  · -- a coarse level: the lag is small
    have hA := lvlAmp_le_one k
    have hN := lvlN_mono hk.le
    have hNk := lvlN_pos k
    have hh' : h ≤ ENNReal.ofReal (e / (4 * lvlN K)) := hh.le
    calc ENNReal.ofReal (2 * lvlAmp k) * min 2 (ENNReal.ofReal (2 * lvlN k) * h)
        ≤ ENNReal.ofReal (2 * lvlAmp k) * (ENNReal.ofReal (2 * lvlN k)
            * ENNReal.ofReal (e / (4 * lvlN K))) :=
          mul_le_mul_right ((min_le_right _ _).trans (mul_le_mul_right hh' _)) _
      _ = ENNReal.ofReal (2 * lvlAmp k * (2 * lvlN k * (e / (4 * lvlN K)))) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * lvlN k),
            ← ENNReal.ofReal_mul (by have := lvlAmp_pos k; positivity)]
      _ ≤ ENNReal.ofReal e := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hA0 := (lvlAmp_pos k).le
          have h1 : 2 * lvlAmp k * (2 * lvlN k * (e / (4 * lvlN K)))
              = lvlAmp k * (lvlN k / lvlN K) * e := by field_simp; ring
          rw [h1]
          have h2 : lvlN k / lvlN K ≤ 1 := (div_le_one hNK).2 hN
          have h3 : lvlAmp k * (lvlN k / lvlN K) ≤ 1 := by
            have := div_nonneg hNk.le hNK.le
            nlinarith
          nlinarith


/-! ### The field on the grids of the levels -/

/-- The weight `e_j` of the grid time `t_j` of `π_{N_K}`: `2^{-K}` at the odd `j` in the window
of level `K`, `0` otherwise. -/
def levelWeight (K j : ℕ) : ℝ := if 2 * j < 2 * 64 ^ K - 32 ^ K ∧ Odd j then lvlAmp K else 0

lemma levelWeight_nonneg (K j : ℕ) : 0 ≤ levelWeight K j := by
  unfold levelWeight; split_ifs <;> simp [(lvlAmp_pos K).le]

lemma sgnPlus_mul_self (x : ℝ) : sgnPlus x * x = |x| := by
  unfold sgnPlus
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

lemma lvlN_eq_cast (K : ℕ) : lvlN K = ((64 ^ K : ℕ) : ℝ) := by unfold lvlN; push_cast; rfl

lemma lvlLo_mul_lvlN (K : ℕ) : lvlLo K * lvlN K = 64 ^ K - 32 ^ K := by
  have := lvlN_mul_half_pow K
  unfold lvlLo at *
  unfold lvlN at *
  rw [sub_mul, one_mul, mul_comm, this]

lemma lvlLo_succ_mul_lvlN (K : ℕ) : lvlLo (K + 1) * lvlN K = 64 ^ K - 32 ^ K / 2 := by
  have := lvlN_mul_half_pow K
  unfold lvlLo at *
  unfold lvlN at *
  calc (1 - (1 / 2 : ℝ) ^ (K + 1)) * (64 : ℝ) ^ K = 64 ^ K - (64 ^ K * (1 / 2) ^ K) / 2 := by ring
    _ = _ := by rw [this]

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

lemma levelSign_eq_zero_of_tri {ω : Ω} {t : ℝ} (h : tri (level t) t = 0) :
    S.levelSign ω t = 0 := by
  unfold levelSign levelPart
  split_ifs <;> simp [h]

/-- On the grid `π_{N_K}`, `K ≥ 1`, at the grid times `t_j = j / N_K` with `N_K ℓ_K ≤ j`, the
field times the increment of the current step is `e_j |B_{t_{j+1}} - B_{t_j}|`. -/
theorem levelSign_mul_increment {K : ℕ} (hK : 1 ≤ K) {j : ℕ} (hj : 64 ^ K - 32 ^ K ≤ j)
    (ω : Ω) :
    S.levelSign ω (j / lvlN K) * (S.B ((j + 1) / lvlN K) ω - S.B (j / lvlN K) ω)
      = levelWeight K j * |S.B ((j + 1) / lvlN K) ω - S.B (j / lvlN K) ω| := by
  have hN := lvlN_pos K
  have h32 : (32 : ℝ) ^ K ≤ 64 ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
  have h32n : 32 ^ K ≤ 64 ^ K := Nat.pow_le_pow_left (by norm_num) K
  have hjR : (64 : ℝ) ^ K - 32 ^ K ≤ j := by
    have : ((64 ^ K - 32 ^ K : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_sub h32n] at this; push_cast at this; exact this
  by_cases hwin : 2 * j < 2 * 64 ^ K - 32 ^ K
  · have hwinR : (j : ℝ) < 64 ^ K - 32 ^ K / 2 := by
      have h' : 32 ^ K ≤ 2 * 64 ^ K := by omega
      have : ((2 * j : ℕ) : ℝ) < ((2 * 64 ^ K - 32 ^ K : ℕ) : ℝ) := by exact_mod_cast hwin
      rw [Nat.cast_sub h'] at this; push_cast at this; linarith
    have hin : InLevel K (j / lvlN K) := by
      refine ⟨hK, ?_, ?_⟩
      · rw [le_div_iff₀ hN, lvlLo_mul_lvlN]; exact hjR
      · rw [div_lt_iff₀ hN, lvlLo_succ_mul_lvlN]; exact hwinR
    have hlev := level_eq hin
    have hval : lvlN K * (j / lvlN K) / 2 = j / 2 := by field_simp
    unfold levelSign
    rw [hlev, S.levelPart_of_level hK hlev]
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ht : tri K (j / lvlN K) = 0 := tri_eq_zero_of_int m (by rw [hval, hm]; push_cast; ring)
      have hne : ¬ Odd j := Nat.not_odd_iff_even.2 ⟨m, hm⟩
      simp [ht, levelWeight, hne]
    · have ht : tri K (j / lvlN K) = 1 := by
        unfold tri
        rw [hval, hm]
        push_cast
        rw [show π * ((2 * (m : ℝ) + 1) / 2) = π / 2 + ((m : ℤ) : ℝ) * π by push_cast; ring,
          sin_add_int_mul_pi, sin_pi_div_two, mul_one]
        simp
      have hc : cellIdx K (j / lvlN K) = m := by
        unfold cellIdx
        rw [hval, Int.floor_eq_iff, hm]
        push_cast
        constructor <;> linarith
      have hodd : Odd j := ⟨m, hm⟩
      rw [ht, hc]
      unfold pairSign
      have e1 : (2 * ((m : ℤ) : ℝ) + 2) / lvlN K = (j + 1) / lvlN K := by
        rw [hm]; push_cast; ring
      have e2 : (2 * ((m : ℤ) : ℝ) + 1) / lvlN K = j / lvlN K := by
        rw [hm]; push_cast; ring
      rw [e1, e2, levelWeight, if_pos ⟨hwin, hodd⟩, mul_one, mul_assoc, sgnPlus_mul_self]
  · rw [levelWeight, if_neg (fun h => hwin h.1), zero_mul]
    have hge : lvlLo (K + 1) ≤ j / lvlN K := by
      rw [le_div_iff₀ hN, lvlLo_succ_mul_lvlN]
      have : ¬ ((2 * j : ℕ) : ℝ) < ((2 * 64 ^ K - 32 ^ K : ℕ) : ℝ) := by exact_mod_cast hwin
      have h' : 32 ^ K ≤ 2 * 64 ^ K := by omega
      rw [Nat.cast_sub h'] at this; push_cast at this; linarith
    by_cases h0 : level (j / lvlN K) = 0
    · unfold levelSign levelPart; simp [h0]
    · rw [S.levelSign_eq_zero_of_tri, zero_mul]
      have hin := inLevel_level h0
      set k := level (j / lvlN K)
      have hkK : K < k := by
        by_contra hc
        have := lvlLo_strictMono.monotone (by omega : k + 1 ≤ K + 1)
        linarith [hin.2.2]
      obtain ⟨r, hr⟩ : ∃ r, k = K + 1 + r := ⟨k - (K + 1), by omega⟩
      refine tri_eq_zero_of_int (32 * 64 ^ r * j) ?_
      rw [hr]
      unfold lvlN
      field_simp
      push_cast
      ring

end BrownianSetting


/-! ### Gaussian moments of the increments -/

/-- `𝔼|G|` for a standard Gaussian `G`, in `[0, ∞]`. -/
def gaussAbs : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1)

/-- `𝔼 min(|G|, 1)` for a standard Gaussian `G`, in `[0, ∞]`. -/
def gaussMin : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂(gaussianReal 0 1)

lemma lintegral_pos_of_gauss {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ x, g x ≤ 0 → x = 0) :
    0 < ∫⁻ x, ENNReal.ofReal (g x) ∂(gaussianReal 0 1) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine pos_iff_ne_zero.2 fun h => ?_
  rw [lintegral_eq_zero_iff (f := fun x => ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg)] at h
  have h1 : ∀ᵐ x ∂(gaussianReal 0 1), x = 0 := by
    filter_upwards [h] with x hx
    exact h0 x (ENNReal.ofReal_eq_zero.1 hx)
  have h2 : (gaussianReal 0 1) {x : ℝ | ¬ x = 0} = 0 := ae_iff.1 h1
  have h3 : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := measure_singleton 0
  have h4 : (Set.univ : Set ℝ) = {0} ∪ {x : ℝ | ¬ x = 0} := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  have h5 := measure_union_le (μ := gaussianReal 0 1) ({0} : Set ℝ) {x : ℝ | ¬ x = 0}
  rw [← h4, measure_univ, h2, h3, add_zero] at h5
  exact absurd h5 (by norm_num)

lemma gaussAbs_pos : 0 < gaussAbs :=
  lintegral_pos_of_gauss measurable_id.abs fun _ hx => abs_nonpos_iff.1 hx

lemma gaussMin_pos : 0 < gaussMin := by
  refine lintegral_pos_of_gauss (g := fun x => min |x| 1)
    (measurable_id.abs.min measurable_const) fun x hx => ?_
  rcases le_total |x| 1 with h | h
  · rw [min_eq_left h] at hx; exact abs_nonpos_iff.1 hx
  · rw [min_eq_right h] at hx; norm_num at hx

/-- A Gaussian law of variance `v > 0` is the image of the standard one under `x ↦ √v x`. -/
lemma lintegral_gaussianReal_scale {v : ℝ} (hv : 0 < v) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(gaussianReal 0 ⟨v, hv.le⟩) = ∫⁻ x, g (Real.sqrt v * x) ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 ⟨v, hv.le⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    · ext
      simp only [NNReal.coe_mk, mul_one, Real.sq_sqrt hv.le]
      rfl
  rw [← hmap, lintegral_map hg (measurable_const_mul _)]

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

lemma lintegral_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (S.B t ω - S.B s ω) ∂P = ∫⁻ x, g (Real.sqrt (t - s) * x) ∂(gaussianReal 0 1) := by
  have hm : Measurable fun ω => S.B t ω - S.B s ω := (S.measurable_B t).sub (S.measurable_B s)
  rw [← lintegral_map hg hm, S.map_increment hs hst,
    lintegral_gaussianReal_scale (by linarith) hg]

/-- `𝔼|B_t - B_s| = √(t - s) 𝔼|G|` for `0 ≤ s < t`. -/
lemma lintegral_abs_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∫⁻ ω, ENNReal.ofReal |S.B t ω - S.B s ω| ∂P
      = ENNReal.ofReal (Real.sqrt (t - s)) * gaussAbs := by
  rw [S.lintegral_increment (g := fun x => ENNReal.ofReal |x|) hs hst
      (ENNReal.measurable_ofReal.comp measurable_id.abs), gaussAbs,
    ← lintegral_const_mul _ (f := fun x : ℝ => ENNReal.ofReal |x|)
      (ENNReal.measurable_ofReal.comp measurable_id.abs)]
  refine lintegral_congr fun x => ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- `𝔼 min(|B_t - B_s| / √(t - s), 1) = 𝔼 min(|G|, 1)` for `0 ≤ s < t`. -/
lemma lintegral_min_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∫⁻ ω, ENNReal.ofReal (min (|S.B t ω - S.B s ω| / Real.sqrt (t - s)) 1) ∂P = gaussMin := by
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (min (|x| / Real.sqrt (t - s)) 1) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.abs.div_const _).min measurable_const)
  rw [S.lintegral_increment (g := fun x : ℝ => ENNReal.ofReal (min (|x| / Real.sqrt (t - s)) 1))
    hs hst hg, gaussMin]
  have hpos : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 (by linarith)
  refine lintegral_congr fun x => ?_
  rw [abs_mul, abs_of_pos hpos, mul_div_cancel_left₀ _ hpos.ne']

/-- For `0 ≤ s < t` and `F` measurable for `𝔽_s`, `𝔼[F |B_t - B_s|] = 𝔼 F · 𝔼|B_t - B_s|`. -/
lemma lintegral_mul_abs_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {F : Ω → ℝ≥0∞}
    (hF : Measurable[S.filtration s] F) :
    ∫⁻ ω, F ω * ENNReal.ofReal |S.B t ω - S.B s ω| ∂P
      = (∫⁻ ω, F ω ∂P) * ∫⁻ ω, ENNReal.ofReal |S.B t ω - S.B s ω| ∂P :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (S.filtration.le s) (S.incSigma_le s t) (S.indep_incSigma hs hst).symm hF
    (ENNReal.measurable_ofReal.comp (measurable_abs.comp (comap_measurable _)))

end BrownianSetting

end MVFBSDE
