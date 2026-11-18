/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5RateRobust
import MVFBSDEContinuous.PaperSpec.Section5Hybrid
import Mathlib.Analysis.PSeries

/-!
# The rate of (5.5) fails almost surely for the hybrid scheme with three cells

A refutation of `PaperSpec.lq_true_error_hybrid`, the rate `O(N^{-2})` of (5.5) of Section 5.1
(arXiv v3, lines 3478–3492) for the outputs of the hybrid scheme with its parameters free. The
model parameters are those of `rate_fails_near`: `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, so that `η ≡ 2` (they satisfy (H.1): `c_g > 0`, `c_x > h̄²/(4c_α)`). The
scheme has `K = 3` indicator functions on `[-N⁴ - 2, N⁴ + 2]`, `Λ_N = N⁵ + 1` samples, one Picard
iteration, and the initial guess `hGuess`, the same in every cell, which moves the sample paths
of the forward pass (5.4) along `hPath + σ (W^λ_{t_j} - W^λ_0)`: from `x_0 = 1` to `15/8`, where
they stay, and to `hEnd` at `t_N`.

* `hybrid_update`: when every sample point at `t_0, …, t_{N-1}` lies in the middle cell, the
  constant fields `hAlpha`, `hBeta` (the means of the regression targets) are least-squares
  minimisers, so they are an output of the scheme.
* `abs_hCoef_add_le`: when the sample means of the forward pass are within `τ/100` of `hPath`,
  the weights of `hAlpha` are within `5τ` of `-5/2`, so `rate_fails_near` applies to them.
* `meas_bad_le`: the samples on `π_N` violate one of these conditions (`badSet`) with probability
  at most `4/N²` (Chebyshev's inequality for the Gaussian linear forms `linForm`).
* `hybrid_output_fails`: outside `badSet`, the output `(hAlpha, hBeta)` violates the bound `C/N²`
  once `max(C, 0) ≤ N/2`.
* `lq_true_error_hybrid_false`: the refutation, by the first Borel–Cantelli lemma: almost surely
  the samples avoid `badSet` on every grid from some `N` on.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

/-! ### The designed sample paths -/

/-- The level of the designed sample paths at `t_N`, chosen so that the last regression target
has mean `-5/2` when the paths are at `15/8` at `t_{N-1}`. -/
def hEnd (N : ℕ) : ℝ := (-5 / 2 - 15 / 2 * stepSize 1 N) / (2 * (1 + 3 * stepSize 1 N))

/-- The designed sample path: `1` at `t_0`, `15/8` at `t_1, …, t_{N-1}`, `hEnd N` at `t_N`. -/
def hPath (N j : ℕ) : ℝ := if j = 0 then 1 else if j < N then 15 / 8 else hEnd N

/-- The initial guess: on `[t_i, t_{i+1}]` the constant field that moves `hPath` from `t_i` to
`t_{i+1}` in the forward pass (5.4) with `c_α = 1`. -/
def hGuess (N : ℕ) : Fin N → Fin 3 → ℝ := fun i _ => N * (hPath N i - hPath N (i + 1))

/-- The partial sum `∑_{k < j} v_k^λ` of the sample increments of the path `λ`. -/
def hSum {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (j : ℕ) (l : Fin Λ) : ℝ :=
  ∑ k : Fin N, if (k : ℕ) < j then v k l else 0

/-- The mean over the samples of the partial sums `hSum`. -/
def hMean {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (j : ℕ) : ℝ := (Λ : ℝ)⁻¹ * ∑ l, hSum v j l

/-- The mean over the samples of the forward pass at `t_j`. -/
def hXb {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (j : ℕ) : ℝ := hPath N j + 1 / 100 * hMean v j

/-- The weights of the backward pass, indexed by `m = N - 1 - i`: the mean of the last
regression target, then `c_i = c_{i+1}(1 + 3τ) + 4τ X̄_i`. -/
def hCoef (N : ℕ) (Xb : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * Xb N * (1 + 3 * stepSize 1 N) + 4 * stepSize 1 N * Xb (N - 1)
  | m + 1 => hCoef N Xb m * (1 + 3 * stepSize 1 N) + 4 * stepSize 1 N * Xb (N - 2 - m)

/-- The weights `α^1` of the output: the constant `c_i` in every cell. -/
def hAlpha {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) : Fin N → Fin 3 → ℝ :=
  fun i _ => hCoef N (hXb v) (N - 1 - i)

/-- The left end of the computational interval `[-N⁴ - 2, N⁴ + 2]`. -/
def hMin (N : ℕ) : ℝ := -(N : ℝ) ^ 4 - 2

/-- The right end of the computational interval `[-N⁴ - 2, N⁴ + 2]`. -/
def hMax (N : ℕ) : ℝ := (N : ℝ) ^ 4 + 2

lemma hMin_lt_hMax (N : ℕ) : hMin N < hMax N := by
  unfold hMin hMax; have := pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4; linarith

/-- The forward pass (5.4) of the paths of the initial guess. -/
abbrev hX {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) : Fin (N + 1) → Fin Λ → ℝ :=
  picardPaths 1 (1 / 100) 1 1 N Λ
    (fun j => weightField (indicatorBasis (hMin N) (hMax N) 3) (hGuess N j)) v

/-- The weights `β^1` of the output: the constant mean of the regression targets of `Z`. -/
def hBeta {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) : Fin N → Fin 3 → ℝ :=
  fun i _ => (Λ : ℝ)⁻¹ * ∑ l, (v i l / stepSize 1 N
    * extendedField 2 (fun j => weightField (indicatorBasis (hMin N) (hMax N) 3) (hAlpha v j))
      i.succ (hX v i.succ l))

lemma hSum_zero {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (l : Fin Λ) : hSum v 0 l = 0 := by
  simp [hSum]

lemma hSum_succ {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (i : Fin N) (l : Fin Λ) :
    hSum v ((i : ℕ) + 1) l = hSum v i l + v i l := by
  unfold hSum
  have e : ∀ k : Fin N, (if (k : ℕ) < (i : ℕ) + 1 then v k l else 0)
      = (if (k : ℕ) < i then v k l else 0) + (if k = i then v k l else 0) := fun k => by
    by_cases h1 : (k : ℕ) < i
    · have : k ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : k = i
      · subst h2; simp
      · have : ¬ (k : ℕ) < (i : ℕ) + 1 := fun h => h2 (Fin.ext (by omega))
        simp [h1, h2, this]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma weightField_hGuess {N : ℕ} (i : Fin N) (x : ℝ) :
    weightField (indicatorBasis (hMin N) (hMax N) 3) (hGuess N i) x
      = N * (hPath N i - hPath N (i + 1)) :=
  weightField_indicatorBasis_three_const (hMin_lt_hMax N).le _ x

/-- The forward pass from the initial guess `hGuess` follows `hPath` up to `σ` times the partial
sums of the increments. -/
lemma hX_eq {N Λ : ℕ} (hN : 1 ≤ N) (v : Fin N → Fin Λ → ℝ) (j : Fin (N + 1)) (l : Fin Λ) :
    hX v j l = hPath N j + 1 / 100 * hSum v j l := by
  induction j using Fin.induction with
  | zero => simp [hX, picardPaths, hPath, hSum_zero]
  | succ i ih =>
    simp only [hX, picardPaths, Fin.induction_succ] at ih ⊢
    rw [ih, weightField_hGuess, Fin.val_succ, hSum_succ, Fin.val_castSucc, stepSize_one_eq]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
    ring

/-! ### Least squares on the middle cell -/

lemma weightField_three_mid {xmin xmax x : ℝ} (h1 : xmin ≤ x) (h2 : x < xmax)
    (a : Fin 3 → ℝ) : weightField (indicatorBasis xmin xmax 3) a x = a 1 := by
  simp only [weightField, Fin.sum_univ_three, indicatorBasis]
  norm_num
  simp [Set.indicator_of_notMem (show x ∉ Set.Iio xmin from not_lt.2 h1),
    Set.indicator_of_mem (show x ∈ Set.Ico xmin xmax from ⟨h1, h2⟩),
    Set.indicator_of_notMem (show x ∉ Set.Ici xmax from not_le.2 h2)]

/-- The mean of the targets minimises the sum of squares over constants. -/
lemma sum_sq_sub_mean_le {Λ : ℕ} (hΛ : 1 ≤ Λ) (t : Fin Λ → ℝ) (b : ℝ) :
    ∑ l, (t l - (Λ : ℝ)⁻¹ * ∑ l', t l') ^ 2 ≤ ∑ l, (t l - b) ^ 2 := by
  set μ := (Λ : ℝ)⁻¹ * ∑ l', t l' with hμ
  have hΛ0 : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
  have hs : ∑ l, (t l - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hμ]
    field_simp
    ring
  have e : ∀ l, (t l - b) ^ 2 = (t l - μ) ^ 2 + 2 * (μ - b) * (t l - μ) + (μ - b) ^ 2 :=
    fun l => by ring
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hs, mul_zero, add_zero]
  have : 0 ≤ ∑ l : Fin Λ, (μ - b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The mean of the targets `A_λ + τ(4 B_λ + 3 Ā)` of the regression for `Y`. -/
lemma mean_target {Λ : ℕ} (hΛ : 1 ≤ Λ) (A B : Fin Λ → ℝ) (τ : ℝ) :
    (Λ : ℝ)⁻¹ * ∑ l, (A l + τ * (4 * B l + 3 / 1 * ((Λ : ℝ)⁻¹ * ∑ l', A l')))
      = ((Λ : ℝ)⁻¹ * ∑ l, A l) * (1 + 3 * τ) + 4 * τ * ((Λ : ℝ)⁻¹ * ∑ l, B l) := by
  have hΛ0 : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma mean_hX {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (v : Fin N → Fin Λ → ℝ) (j : Fin (N + 1)) :
    (Λ : ℝ)⁻¹ * ∑ l, hX v j l = hXb v j := by
  have hΛ0 : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
  simp only [hX_eq hN, hXb, hMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- When every sample point at `t_0, …, t_{N-1}` lies in the middle cell, the constant fields
`hAlpha`, `hBeta` are a Picard update from the initial guess `hGuess`. -/
lemma hybrid_update {N Λ : ℕ} (hN : 2 ≤ N) (hΛ : 1 ≤ Λ) (v : Fin N → Fin Λ → ℝ)
    (hcell : ∀ (i : Fin N) (l : Fin Λ),
      hMin N ≤ hX v i.castSucc l ∧ hX v i.castSucc l < hMax N) :
    IsPicardUpdate 1 (1 / 100) 1 4 3 2 1 N 3 Λ (indicatorBasis (hMin N) (hMax N) 3)
      (hGuess N) v (hAlpha v) (hBeta v) := by
  have hN1 : 1 ≤ N := by omega
  have hx := (hMin_lt_hMax N).le
  have hc : ∀ (a : Fin N → Fin 3 → ℝ) (i : Fin N) (c : ℝ), (∀ k, a i k = c) → ∀ x,
      weightField (indicatorBasis (hMin N) (hMax N) 3) (a i) x = c := fun a i c h x => by
    have : a i = fun _ => c := funext h
    rw [this]; exact weightField_indicatorBasis_three_const hx c x
  constructor
  · intro i β
    simp only
    have hL : ∀ l, weightField (indicatorBasis (hMin N) (hMax N) 3) (hBeta v i)
        (hX v i.castSucc l) = (Λ : ℝ)⁻¹ * ∑ l', (v i l' / stepSize 1 N
          * extendedField 2 (fun j => weightField (indicatorBasis (hMin N) (hMax N) 3)
            (hAlpha v j)) i.succ (hX v i.succ l')) :=
      fun l => hc (hBeta v) i _ (fun _ => rfl) _
    have hR : ∀ l, weightField (indicatorBasis (hMin N) (hMax N) 3) β (hX v i.castSucc l)
        = β 1 := fun l => weightField_three_mid (hcell i l).1 (hcell i l).2 β
    simp only [hX] at hL hR
    simp only [hL, hR]
    exact sum_sq_sub_mean_le hΛ _ _
  · intro i a
    simp only
    have hR : ∀ l, weightField (indicatorBasis (hMin N) (hMax N) 3) a (hX v i.castSucc l)
        = a 1 := fun l => weightField_three_mid (hcell i l).1 (hcell i l).2 a
    set y := extendedField 2 (fun j => weightField (indicatorBasis (hMin N) (hMax N) 3)
      (hAlpha v j)) with hy
    have hmean := mean_target hΛ (fun l => y i.succ (hX v i.succ l))
      (fun l => hX v i.castSucc l) (stepSize 1 N)
    have hB : (Λ : ℝ)⁻¹ * ∑ l, hX v i.castSucc l = hXb v i := by
      rw [mean_hX hN1 hΛ]; rfl
    have hL : ∀ l, weightField (indicatorBasis (hMin N) (hMax N) 3) (hAlpha v i)
        (hX v i.castSucc l) = (Λ : ℝ)⁻¹ * ∑ l', (y i.succ (hX v i.succ l')
          + stepSize 1 N * (4 * hX v i.castSucc l' + 3 / 1 * ((Λ : ℝ)⁻¹
            * ∑ l'', y i.succ (hX v i.succ l'')))) := by
      intro l
      rw [hc (hAlpha v) i _ (fun _ => rfl), hmean, hB]
      by_cases hi : (i : ℕ) + 1 = N
      · -- the last regression: `ŷ_N(x) = 2x`
        have hl : i.succ = Fin.last N := Fin.ext (by simp [hi])
        have hyN : ∀ x, y i.succ x = 2 * x := fun x => by
          rw [hl, hy]; simp [extendedField]
        have hA : (Λ : ℝ)⁻¹ * ∑ l, y i.succ (hX v i.succ l) = 2 * hXb v N := by
          simp only [hyN]
          rw [← Finset.mul_sum, mul_left_comm, mean_hX hN1 hΛ, Fin.val_succ, hi]
        rw [hA]
        have hm : N - 1 - (i : ℕ) = 0 := by omega
        rw [hm]
        simp only [hCoef]
        have : N - 1 = (i : ℕ) := by omega
        rw [this]
      · -- an interior regression: `ŷ_{i+1}` is the constant `c_{i+1}`
        have hi1 : (i : ℕ) + 1 < N := by have := i.2; omega
        set i' : Fin N := ⟨(i : ℕ) + 1, hi1⟩ with hi'
        have hs : i.succ = Fin.castSucc i' := Fin.ext rfl
        have hyc : ∀ x, y i.succ x = hCoef N (hXb v) (N - 1 - ((i : ℕ) + 1)) := fun x => by
          rw [hs, hy]
          simp only [extendedField, Fin.lastCases_castSucc]
          exact hc (hAlpha v) i' _ (fun _ => rfl) x
        simp only [hyc]
        have hΛ0 : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hΛ0]
        obtain ⟨m, hm⟩ : ∃ m, N - 1 - (i : ℕ) = m + 1 := ⟨N - 2 - i, by omega⟩
        rw [hm]
        simp only [hCoef]
        have h1 : N - 1 - ((i : ℕ) + 1) = m := by omega
        have h2 : N - 2 - m = (i : ℕ) := by omega
        rw [h1, h2]
    simp only [hX] at hL hR
    simp only [hL, hR]
    exact sum_sq_sub_mean_le hΛ _ _

/-! ### The weights are close to `-5/2` -/

lemma hPath_mid {N j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) : hPath N j = 15 / 8 := by
  simp [hPath, show j ≠ 0 by omega, h2]

lemma hEnd_eq {N : ℕ} (hN : 1 ≤ N) :
    2 * hEnd N * (1 + 3 * stepSize 1 N) = -5 / 2 - 15 / 2 * stepSize 1 N := by
  have hτ := (stepSize_one_pos hN).le
  unfold hEnd
  field_simp

/-- The weights of the backward pass at `1 ≤ i ≤ N - 1` (that is `m = N - 1 - i ≤ N - 2`) when
the sample means are within `τ/100` of the designed path. -/
lemma hCoef_bound {N : ℕ} (hN : 1000 ≤ N) {Xb : ℕ → ℝ}
    (hb : ∀ j ≤ N, |Xb j - hPath N j| ≤ stepSize 1 N / 100) :
    ∀ m : ℕ, m ≤ N - 2 → |hCoef N Xb m + 5 / 2|
      ≤ (stepSize 1 N / 40 + m * stepSize 1 N ^ 2 / 25) * (1 + 3 * stepSize 1 N) ^ m := by
  have hN1 : 1 ≤ N := by omega
  set τ := stepSize 1 N with hτdef
  have hτ0 : 0 < τ := stepSize_one_pos hN1
  have hτ : τ ≤ 1 / 1000 := by
    rw [hτdef, stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  intro m
  induction m with
  | zero =>
    intro _
    have h1 := hb N le_rfl
    have h2 := hb (N - 1) (by omega)
    have hpN : hPath N N = hEnd N := by simp [hPath, show N ≠ 0 by omega]
    rw [hpN] at h1
    rw [hPath_mid (by omega) (by omega)] at h2
    have e : hCoef N Xb 0 + 5 / 2 = 2 * (Xb N - hEnd N) * (1 + 3 * τ)
        + 4 * τ * (Xb (N - 1) - 15 / 8) := by
      simp only [hCoef]
      have := hEnd_eq hN1
      rw [← hτdef] at this
      linear_combination this
    rw [e]
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero, pow_zero, mul_one]
    calc _ ≤ |2 * (Xb N - hEnd N) * (1 + 3 * τ)| + |4 * τ * (Xb (N - 1) - 15 / 8)| :=
          abs_add_le _ _
      _ ≤ 2 * (τ / 100) * (1 + 3 * τ) + 4 * τ * (τ / 100) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by linarith : (0 : ℝ) < 1 + 3 * τ),
            abs_of_pos (by linarith : (0 : ℝ) < 4 * τ)]
          gcongr
      _ ≤ τ / 40 := by nlinarith
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have h2 := hb (N - 2 - m) (by omega)
    rw [hPath_mid (by omega) (by omega)] at h2
    have e : hCoef N Xb (m + 1) + 5 / 2 = (hCoef N Xb m + 5 / 2) * (1 + 3 * τ)
        + 4 * τ * (Xb (N - 2 - m) - 15 / 8) := by
      simp only [hCoef]; ring
    rw [e]
    set E := (τ / 40 + m * τ ^ 2 / 25) * (1 + 3 * τ) ^ m with hE
    have hp1 : 1 ≤ (1 + 3 * τ) ^ (m + 1) := one_le_pow₀ (by linarith)
    calc _ ≤ |(hCoef N Xb m + 5 / 2) * (1 + 3 * τ)| + |4 * τ * (Xb (N - 2 - m) - 15 / 8)| :=
          abs_add_le _ _
      _ ≤ E * (1 + 3 * τ) + 4 * τ * (τ / 100) := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + 3 * τ),
            abs_of_pos (by linarith : (0 : ℝ) < 4 * τ)]
          gcongr
      _ ≤ _ := by
          rw [hE]
          push_cast
          have e2 : (τ / 40 + (m + 1) * τ ^ 2 / 25) * (1 + 3 * τ) ^ (m + 1)
              - ((τ / 40 + m * τ ^ 2 / 25) * (1 + 3 * τ) ^ m * (1 + 3 * τ) + 4 * τ * (τ / 100))
              = τ ^ 2 / 25 * ((1 + 3 * τ) ^ (m + 1) - 1) := by rw [pow_succ]; ring
          have : 0 ≤ τ ^ 2 / 25 * ((1 + 3 * τ) ^ (m + 1) - 1) :=
            mul_nonneg (by positivity) (by linarith)
          linarith

/-- When the sample means are within `τ/100` of the designed path, every weight of `hAlpha` is
within `5τ` of `-5/2`. -/
lemma abs_hCoef_add_le {N : ℕ} (hN : 1000 ≤ N) {Xb : ℕ → ℝ}
    (hb : ∀ j ≤ N, |Xb j - hPath N j| ≤ stepSize 1 N / 100) (i : ℕ) (hi : i < N) :
    |hCoef N Xb (N - 1 - i) + 5 / 2| ≤ 5 * stepSize 1 N := by
  have hN1 : 1 ≤ N := by omega
  set τ := stepSize 1 N with hτdef
  have hτ0 : 0 < τ := stepSize_one_pos hN1
  have hτ : τ ≤ 1 / 1000 := by
    rw [hτdef, stepSize_one_eq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hmid : ∀ m : ℕ, m ≤ N - 2 → |hCoef N Xb m + 5 / 2| ≤ 1.31 * τ := fun m hm => by
    refine (hCoef_bound hN hb m hm).trans ?_
    have hp := one_add_three_mul_pow_le hN1 (m := m) (by omega)
    have hτm : (m : ℝ) * τ ≤ 1 := by
      calc (m : ℝ) * τ ≤ N * τ := by gcongr; exact_mod_cast (by omega : m ≤ N)
        _ = 1 := by rw [hτdef, stepSize_one_eq]; field_simp
    have h0 : 0 ≤ (1 + 3 * τ) ^ m := by positivity
    calc (τ / 40 + m * τ ^ 2 / 25) * (1 + 3 * τ) ^ m ≤ (τ / 40 + τ / 25) * 20.1 := by
          gcongr
          · have : (m : ℝ) * τ ^ 2 = (m * τ) * τ := by ring
            rw [this]
            have : (m : ℝ) * τ * τ ≤ 1 * τ := by gcongr
            linarith
      _ ≤ 1.31 * τ := by nlinarith
  by_cases h0 : i = 0
  · subst h0
    obtain ⟨k, hk⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    have e1 : N - 1 - 0 = (N - 2) + 1 := by omega
    rw [e1]
    have hD := hmid (N - 2) le_rfl
    have hb0 := hb 0 (by omega)
    have hp0 : hPath N 0 = 1 := by simp [hPath]
    rw [hp0] at hb0
    have e : hCoef N Xb (N - 2 + 1) + 5 / 2 = (hCoef N Xb (N - 2) + 5 / 2) * (1 + 3 * τ)
        - 7 / 2 * τ + 4 * τ * (Xb 0 - 1) := by
      simp only [hCoef]
      rw [show N - 2 - (N - 2) = 0 by omega]
      ring
    rw [e]
    calc _ ≤ |(hCoef N Xb (N - 2) + 5 / 2) * (1 + 3 * τ) - 7 / 2 * τ| + |4 * τ * (Xb 0 - 1)| :=
          abs_add_le _ _
      _ ≤ |(hCoef N Xb (N - 2) + 5 / 2) * (1 + 3 * τ)| + |7 / 2 * τ| + |4 * τ * (Xb 0 - 1)| := by
          gcongr; exact abs_sub _ _
      _ ≤ 1.31 * τ * (1 + 3 * τ) + 7 / 2 * τ + 4 * τ * (τ / 100) := by
          rw [abs_of_pos (by linarith : (0 : ℝ) < 7 / 2 * τ)]
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + 3 * τ),
            abs_of_pos (by linarith : (0 : ℝ) < 4 * τ)]
          gcongr
      _ ≤ 5 * τ := by nlinarith
  · exact (hmid _ (by omega)).trans (by linarith)

/-! ### Gaussian linear forms of the sample increments -/

/-- The law of the sample increments of one Picard iteration on `π_N` of `[0, 1]` with `Λ`
samples. -/
abbrev incLaw (N Λ : ℕ) : Measure (Fin N → Fin Λ → ℝ) :=
  Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin Λ =>
    gaussianReal 0 (Real.toNNReal (stepSize 1 N))

/-- The linear form `∑_{k, λ} c_{k,λ} v_{k,λ}` of the sample increments. -/
def linForm {N Λ : ℕ} (c : Fin N → Fin Λ → ℝ) (v : Fin N → Fin Λ → ℝ) : ℝ :=
  ∑ k, ∑ l, c k l * v k l

lemma measurable_linForm {N Λ : ℕ} (c : Fin N → Fin Λ → ℝ) : Measurable (linForm c) := by
  unfold linForm; fun_prop

lemma memLp_lin_one {Λ : ℕ} (v : NNReal) (c : Fin Λ → ℝ) :
    MemLp (fun u : Fin Λ → ℝ => ∑ l, c l * u l) 2
      (Measure.pi fun _ : Fin Λ => gaussianReal 0 v) :=
  memLp_finsetSum _ fun l _ =>
    ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval _ l)).const_mul (c l)

lemma variance_lin_one {Λ : ℕ} (v : NNReal) (c : Fin Λ → ℝ) :
    Var[fun u : Fin Λ → ℝ => ∑ l, c l * u l; Measure.pi fun _ : Fin Λ => gaussianReal 0 v]
      = ∑ l, c l ^ 2 * v := by
  have h := variance_sum_pi (μ := fun _ : Fin Λ => gaussianReal 0 v) (X := fun l x => c l * x)
    (fun l => (memLp_id_gaussianReal' 2 (by norm_num)).const_mul (c l))
  have e : (∑ l, fun ω : Fin Λ → ℝ => c l * ω l) = fun u => ∑ l, c l * u l := by
    funext u; simp [Finset.sum_apply]
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [variance_const_mul]
  congr 1
  exact variance_id_gaussianReal

lemma integral_lin_one {Λ : ℕ} (v : NNReal) (c : Fin Λ → ℝ) :
    ∫ u, ∑ l, c l * u l ∂(Measure.pi fun _ : Fin Λ => gaussianReal 0 v) = 0 := by
  have hi : ∀ l : Fin Λ, Integrable (fun u : Fin Λ → ℝ => u l)
      (Measure.pi fun _ : Fin Λ => gaussianReal 0 v) := fun l =>
    ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval _ l)).integrable one_le_two
  rw [integral_finsetSum _ fun l _ => (hi l).const_mul _]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul]
  have e : ∫ u : Fin Λ → ℝ, u l ∂(Measure.pi fun _ : Fin Λ => gaussianReal 0 v) = 0 :=
    (integral_comp_eval (μ := fun _ : Fin Λ => gaussianReal 0 v) (i := l) (f := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  rw [e, mul_zero]

lemma memLp_linForm {N Λ : ℕ} (v : NNReal) (c : Fin N → Fin Λ → ℝ) :
    MemLp (linForm c) 2 (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin Λ =>
      gaussianReal 0 v) :=
  memLp_finsetSum _ fun k _ =>
    (memLp_lin_one v (c k)).comp_measurePreserving (measurePreserving_eval _ k)

lemma integral_linForm {N Λ : ℕ} (v : NNReal) (c : Fin N → Fin Λ → ℝ) :
    ∫ w, linForm c w ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin Λ =>
      gaussianReal 0 v) = 0 := by
  unfold linForm
  have hk : ∀ k, Integrable (fun w : Fin N → Fin Λ → ℝ => ∑ l, c k l * w k l)
      (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin Λ => gaussianReal 0 v) := fun k =>
    ((memLp_lin_one v (c k)).comp_measurePreserving (measurePreserving_eval _ k)).integrable
      one_le_two
  rw [integral_finsetSum _ fun k _ => hk k]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact (integral_comp_eval (μ := fun _ : Fin N => Measure.pi fun _ : Fin Λ => gaussianReal 0 v)
    (i := k) (f := fun u : Fin Λ → ℝ => ∑ l, c k l * u l)
    (memLp_lin_one v (c k)).aestronglyMeasurable).trans (integral_lin_one v (c k))

lemma variance_linForm {N Λ : ℕ} (v : NNReal) (c : Fin N → Fin Λ → ℝ) :
    Var[linForm c; Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin Λ => gaussianReal 0 v]
      = ∑ k, ∑ l, c k l ^ 2 * v := by
  have h := variance_sum_pi (μ := fun _ : Fin N => Measure.pi fun _ : Fin Λ => gaussianReal 0 v)
    (X := fun k u => ∑ l, c k l * u l) (fun k => memLp_lin_one v (c k))
  have e : (∑ k, fun ω : Fin N → Fin Λ → ℝ => ∑ l, c k l * ω k l) = linForm c := by
    funext ω; simp [linForm, Finset.sum_apply]
  rw [e] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => variance_lin_one v (c k)

/-- Chebyshev's inequality for a Gaussian linear form of the increments. -/
lemma meas_linForm_ge {N Λ : ℕ} (v : NNReal) (c : Fin N → Fin Λ → ℝ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin Λ => gaussianReal 0 v)
        {w | r ≤ |linForm c w|}
      ≤ ENNReal.ofReal ((∑ k, ∑ l, c k l ^ 2 * v) / r ^ 2) := by
  have := meas_ge_le_variance_div_sq (memLp_linForm v c) hr
  rw [integral_linForm, variance_linForm] at this
  simpa only [sub_zero] using this

/-! ### The good event -/

/-- The coefficients of `hMean v j` as a linear form. -/
def cMean (N Λ j : ℕ) : Fin N → Fin Λ → ℝ :=
  fun k _ => (Λ : ℝ)⁻¹ * (if (k : ℕ) < j then 1 else 0)

/-- The coefficients of `hSum v j λ` as a linear form. -/
def cSum (N Λ j : ℕ) (l : Fin Λ) : Fin N → Fin Λ → ℝ :=
  fun k l' => if l' = l then (if (k : ℕ) < j then 1 else 0) else 0

lemma hMean_eq {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (j : ℕ) :
    hMean v j = linForm (cMean N Λ j) v := by
  simp only [hMean, hSum, linForm, cMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

lemma hSum_eq {N Λ : ℕ} (v : Fin N → Fin Λ → ℝ) (j : ℕ) (l : Fin Λ) :
    hSum v j l = linForm (cSum N Λ j l) v := by
  simp only [hSum, linForm, cSum, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- The samples on `π_N` with a sample mean of the partial sums at or above `τ` at some `t_j`,
`j ≤ N`, or a partial sum at or above `N⁴` at some `t_j`, `j < N`. -/
def badSet (N Λ : ℕ) : Set (Fin N → Fin Λ → ℝ) :=
  (⋃ j : Fin (N + 1), {w | stepSize 1 N ≤ |linForm (cMean N Λ j) w|})
    ∪ ⋃ j : Fin N, ⋃ l : Fin Λ, {w | (N : ℝ) ^ 4 ≤ |linForm (cSum N Λ j l) w|}

lemma measurableSet_badSet (N Λ : ℕ) : MeasurableSet (badSet N Λ) := by
  refine (MeasurableSet.iUnion fun j => ?_).union
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun l => ?_)
  · exact measurableSet_le measurable_const (measurable_linForm _).abs
  · exact measurableSet_le measurable_const (measurable_linForm _).abs

lemma toNNReal_stepSize (N : ℕ) : ((Real.toNNReal (stepSize 1 N) : NNReal) : ℝ) = stepSize 1 N :=
  Real.coe_toNNReal _ (by unfold stepSize; positivity)

/-- With `Λ = N⁵ + 1` samples, `badSet` has probability at most `4/N²`. -/
lemma meas_bad_le {N : ℕ} (hN : 1 ≤ N) :
    incLaw N (N ^ 5 + 1) (badSet N (N ^ 5 + 1)) ≤ ENNReal.ofReal (4 / (N : ℝ) ^ 2) := by
  set Λ := N ^ 5 + 1 with hΛ
  set τ := stepSize 1 N with hτdef
  have hτ0 : 0 < τ := stepSize_one_pos hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΛr : (Λ : ℝ) = (N : ℝ) ^ 5 + 1 := by rw [hΛ]; push_cast; ring
  have hΛ0 : (0 : ℝ) < Λ := by rw [hΛr]; positivity
  have hτN : τ * N = 1 := by rw [hτdef, stepSize_one_eq]; field_simp
  -- the sample means
  have hA : ∀ j : ℕ, incLaw N Λ {w | τ ≤ |linForm (cMean N Λ j) w|}
      ≤ ENNReal.ofReal ((N : ℝ) ^ 2 / Λ) := fun j => by
    refine (meas_linForm_ge _ _ hτ0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [toNNReal_stepSize, ← hτdef]
    have hs : ∑ k : Fin N, ∑ l : Fin Λ, cMean N Λ j k l ^ 2 * τ
        ≤ N * (Λ * ((Λ : ℝ)⁻¹ ^ 2 * τ)) := by
      have : ∀ k : Fin N, ∀ l : Fin Λ, cMean N Λ j k l ^ 2 * τ ≤ (Λ : ℝ)⁻¹ ^ 2 * τ :=
        fun k l => by
        unfold cMean
        gcongr
        split_ifs <;> simp
      calc _ ≤ ∑ k : Fin N, ∑ l : Fin Λ, (Λ : ℝ)⁻¹ ^ 2 * τ :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => this k l
        _ = _ := by simp
    calc (∑ k : Fin N, ∑ l : Fin Λ, cMean N Λ j k l ^ 2 * τ) / τ ^ 2
        ≤ (N * (Λ * ((Λ : ℝ)⁻¹ ^ 2 * τ))) / τ ^ 2 := by gcongr
      _ = (N : ℝ) ^ 2 / Λ := by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          rw [show τ = 1 / N by rw [← hτN]; field_simp]
          field_simp
  -- the partial sums
  have hB : ∀ (j : ℕ) (l : Fin Λ), incLaw N Λ {w | (N : ℝ) ^ 4 ≤ |linForm (cSum N Λ j l) w|}
      ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 8) := fun j l => by
    refine (meas_linForm_ge _ _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [toNNReal_stepSize, ← hτdef]
    have hs : ∑ k : Fin N, ∑ l' : Fin Λ, cSum N Λ j l k l' ^ 2 * τ ≤ 1 := by
      have : ∀ k : Fin N, ∑ l' : Fin Λ, cSum N Λ j l k l' ^ 2 * τ ≤ τ := fun k => by
        simp only [cSum, ite_pow, ite_mul, zero_pow two_ne_zero, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        split_ifs <;> simp [hτ0.le]
      calc _ ≤ ∑ k : Fin N, τ := Finset.sum_le_sum fun k _ => this k
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_comm]; exact hτN
    calc (∑ k : Fin N, ∑ l' : Fin Λ, cSum N Λ j l k l' ^ 2 * τ) / ((N : ℝ) ^ 4) ^ 2
        ≤ 1 / ((N : ℝ) ^ 4) ^ 2 := by gcongr
      _ = 1 / (N : ℝ) ^ 8 := by ring
  calc incLaw N Λ (badSet N Λ)
      ≤ incLaw N Λ (⋃ j : Fin (N + 1), {w | τ ≤ |linForm (cMean N Λ j) w|})
        + incLaw N Λ (⋃ j : Fin N, ⋃ l : Fin Λ,
          {w | (N : ℝ) ^ 4 ≤ |linForm (cSum N Λ j l) w|}) := measure_union_le _ _
    _ ≤ ∑ j : Fin (N + 1), ENNReal.ofReal ((N : ℝ) ^ 2 / Λ)
        + ∑ j : Fin N, ∑ l : Fin Λ, ENNReal.ofReal (1 / (N : ℝ) ^ 8) := by
        gcongr
        · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => hA j)
        · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ =>
            (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun l _ => hB j l))
    _ = ENNReal.ofReal ((N + 1) * ((N : ℝ) ^ 2 / Λ) + N * (Λ * (1 / (N : ℝ) ^ 8))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        push_cast
        rw [ENNReal.ofReal_add (by positivity) zero_le_one]
        simp
    _ ≤ ENNReal.ofReal (4 / (N : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hΛr]
        have hN0 : (0 : ℝ) < N := by linarith
        have h1 : ((N : ℝ) + 1) * ((N : ℝ) ^ 2 / ((N : ℝ) ^ 5 + 1)) ≤ 2 / (N : ℝ) ^ 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hNr (by norm_num)
          nlinarith [pow_pos hN0 4]
        have h2 : (N : ℝ) * (((N : ℝ) ^ 5 + 1) * (1 / (N : ℝ) ^ 8)) ≤ 2 / (N : ℝ) ^ 2 := by
          rw [show (N : ℝ) * (((N : ℝ) ^ 5 + 1) * (1 / (N : ℝ) ^ 8))
              = ((N : ℝ) ^ 6 + N) / (N : ℝ) ^ 8 by field_simp]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (N : ℝ) ≤ (N : ℝ) ^ 6 := le_self_pow₀ hNr (by norm_num)
          have e : 2 * (N : ℝ) ^ 8 - ((N : ℝ) ^ 6 + N) * (N : ℝ) ^ 2
              = (N : ℝ) ^ 2 * ((N : ℝ) ^ 6 - N) := by ring
          nlinarith [pow_pos hN0 2]
        have e4 : 4 / (N : ℝ) ^ 2 = 2 / (N : ℝ) ^ 2 + 2 / (N : ℝ) ^ 2 := by ring
        linarith

/-! ### Almost surely on all fine grids -/

instance isProbabilityMeasure_sampleLaw (T : ℝ) (N Λ Pc : ℕ) :
    IsProbabilityMeasure (sampleLaw T N Λ Pc) := by
  unfold sampleLaw; infer_instance

instance isProbabilityMeasure_samplesSeq (T : ℝ) (Λ Pc : ℕ → ℕ) :
    IsProbabilityMeasure (samplesSeq T Λ Pc) := by
  unfold samplesSeq; infer_instance

/-- The sample sizes `Λ_N = N⁵ + 1`. -/
def hΛ (N : ℕ) : ℕ := N ^ 5 + 1

/-- The samples of all grids whose increments on `π_N`, `N ≥ 1000`, lie in `badSet`. -/
def sBad (N : ℕ) : Set (∀ N : ℕ, Fin 1 → Fin N → Fin (hΛ N) → ℝ) :=
  if 1000 ≤ N then (fun ω => ω N 0) ⁻¹' badSet N (hΛ N) else ∅

lemma measurePreserving_proj (N : ℕ) :
    MeasurePreserving (fun ω : ∀ N : ℕ, Fin 1 → Fin N → Fin (hΛ N) → ℝ => ω N 0)
      (samplesSeq 1 hΛ fun _ => 1) (incLaw N (hΛ N)) :=
  (measurePreserving_eval (fun _ : Fin 1 => incLaw N (hΛ N)) 0).comp
    (measurePreserving_eval_infinitePi (fun N => sampleLaw 1 N (hΛ N) 1) N)

lemma meas_sBad_le (N : ℕ) :
    samplesSeq 1 hΛ (fun _ => 1) (sBad N) ≤ ENNReal.ofReal (4 / (N : ℝ) ^ 2) := by
  unfold sBad
  split_ifs with hN
  · rw [(measurePreserving_proj N).measure_preimage
      (measurableSet_badSet N (hΛ N)).nullMeasurableSet]
    exact meas_bad_le (by omega)
  · simp

lemma tsum_sBad_ne_top : ∑' N, samplesSeq 1 hΛ (fun _ => 1) (sBad N) ≠ ∞ := by
  have hs : Summable fun N : ℕ => 4 / (N : ℝ) ^ 2 := by
    have := (Real.summable_nat_pow_inv.2 one_lt_two).mul_left 4
    simpa [div_eq_mul_inv] using this
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum meas_sBad_le)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-! ### The refutation -/

lemma hPath_bounds {N j : ℕ} (hj : j < N) : 1 ≤ hPath N j ∧ hPath N j ≤ 15 / 8 := by
  unfold hPath
  split_ifs <;> norm_num

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On `π_N`, `N ≥ 1000`, for samples outside `badSet`, the constant fields `hAlpha`, `hBeta`
are an output of the scheme whose two sides of (5.5) differ by more than `C/N²` when
`max(C, 0) ≤ N/2`. -/
theorem hybrid_output_fails (S : BrownianSetting P 1) {N : ℕ} (hN : 1000 ≤ N) {C : ℝ}
    (hC : max C 0 ≤ N / 2) (dW : Fin 1 → Fin N → Fin (hΛ N) → ℝ)
    (hgood : dW 0 ∉ badSet N (hΛ N)) :
    IsHybridOutput 1 1 1 (1 / 100) 4 3 2 N 3 (hΛ N) 1 (hMin N) (hMax N) (hGuess N) dW
        (hAlpha (dW 0)) (hBeta (dW 0)) ∧
      ¬ LqRateBound 1 1 1 (1 / 100) 4 3 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) N 3
        (hMin N) (hMax N) (hAlpha (dW 0)) (hBeta (dW 0)) C := by
  set v := dW 0 with hv
  have hN1 : 1 ≤ N := by omega
  have hΛ1 : 1 ≤ hΛ N := by unfold hΛ; omega
  set τ := stepSize 1 N with hτdef
  have hτ0 : 0 < τ := stepSize_one_pos hN1
  simp only [badSet, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
    not_le] at hgood
  obtain ⟨hgM, hgS⟩ := hgood
  have hM : ∀ j : ℕ, j ≤ N → |hMean v j| < τ := fun j hj => by
    rw [hMean_eq]; exact hgM ⟨j, by omega⟩
  have hS : ∀ (j : Fin N) (l : Fin (hΛ N)), |hSum v j l| < (N : ℝ) ^ 4 := fun j l => by
    rw [hSum_eq]; exact hgS j l
  have hx := (hMin_lt_hMax N).le
  -- every sample point at `t_0, …, t_{N-1}` lies in the middle cell
  have hcell : ∀ (i : Fin N) (l : Fin (hΛ N)),
      hMin N ≤ hX v i.castSucc l ∧ hX v i.castSucc l < hMax N := fun i l => by
    rw [hX_eq hN1, Fin.val_castSucc]
    have hp := hPath_bounds (N := N) i.2
    have hs := abs_lt.1 (hS i l)
    have h4 : 0 ≤ (N : ℝ) ^ 4 := by positivity
    unfold hMin hMax
    constructor <;> nlinarith
  have hU := hybrid_update (by omega) hΛ1 v hcell
  refine ⟨⟨fun p => if (p : ℕ) = 0 then hGuess N else hAlpha v, fun _ => hBeta v,
    fun p => ?_, by simp, by simp, rfl⟩, ?_⟩
  · have hp : p = 0 := Subsingleton.elim _ _
    subst hp
    simpa using hU
  · intro hb
    have hy : ∀ (i : Fin N) (x : ℝ), ((i : ℕ) ≠ 0 ∨ x = 1) →
        |weightField (indicatorBasis (hMin N) (hMax N) 3) (hAlpha v i) x + 5 / 2|
          ≤ 5 * stepSize 1 N := fun i x _ => by
      rw [show hAlpha v i = fun _ => hCoef N (hXb v) (N - 1 - i) from rfl,
        weightField_indicatorBasis_three_const hx]
      refine abs_hCoef_add_le hN (fun j hj => ?_) i i.2
      rw [hXb, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      have := hM j hj
      rw [← hτdef]; linarith
    have hz : ∀ (i : Fin N) (x : ℝ),
        |weightField (indicatorBasis (hMin N) (hMax N) 3) (hBeta v i) x|
          ≤ ∑ i', |hBeta v i' 0| := fun i x => by
      rw [show hBeta v i = fun _ => hBeta v i 0 from rfl,
        weightField_indicatorBasis_three_const hx]
      exact Finset.single_le_sum (f := fun i' => |hBeta v i' 0|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    exact rate_fails_near S hN hC hy hz hb.2

/-- The rate `O(N^{-2})` of the true error (5.5) (lines 3478–3492) is false for the hybrid scheme
with its parameters free, almost surely in the samples and with a constant depending on the
realisation (`PaperSpec.lq_true_error_hybrid`): at `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`,
`h̄ = 3`, `c_g = 2`, with three indicator functions on `[-N⁴ - 2, N⁴ + 2]`, `N⁵ + 1` samples, one
Picard iteration and the initial guess `hGuess`, almost every realisation has, on every grid
from some `N` on, an output whose two sides of (5.5) differ by more than `C/N²` for
`max(C, 0) ≤ N/2` (`hybrid_output_fails`, `tsum_sBad_ne_top`). -/
theorem lq_true_error_hybrid_false : ¬ PaperSpec.lq_true_error_hybrid := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hae := h 1 1 1 (1 / 100) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (1 / 100)) (lqY S (1 / 100)) (lqZ (1 / 100))
    (lqSolution_solves S (by norm_num) (by norm_num)) (fun _ => 3) hΛ (fun _ => 1)
    (fun _ => le_rfl) (fun N => by unfold hΛ; omega) (fun _ => le_rfl) hMin hMax hMin_lt_hMax
    hGuess
  have hgood := ae_eventually_notMem tsum_sBad_ne_top
  obtain ⟨ω, ⟨C, hC⟩, hev⟩ := (hae.and hgood).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set N := max N₀ (2 * ⌈max C 0⌉₊ + 1000) with hNdef
  have hN : 1000 ≤ N := le_trans (by omega) (le_max_right _ _)
  have hCN : max C 0 ≤ (N : ℝ) / 2 := by
    have h1 := Nat.le_ceil (max C 0)
    have h2 : ((2 * ⌈max C 0⌉₊ + 1000 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_max_right _ _
    push_cast at h2
    linarith
  have hnot := hN₀ N (le_max_left _ _)
  simp only [sBad, if_pos hN, Set.mem_preimage] at hnot
  obtain ⟨hout, hfail⟩ := hybrid_output_fails S hN hCN (ω N) hnot
  exact hfail (hC N (by omega) _ _ hout)

end MVFBSDE.Acceptance
