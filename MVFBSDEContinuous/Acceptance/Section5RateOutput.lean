/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5RateBounded
import MVFBSDEContinuous.PaperSpec.Section5Output

/-!
# The rate of (5.5) and the outputs of the hybrid algorithm

The family of `lq_true_error_bounded_proper` (`x_0 = T = c_α = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2`,
three indicator functions, all weights of `ŷ` equal to `-5`) is not an output of the Picard
iteration with least-squares regression of Section 5.1 (arXiv v3, lines 3400–3464): for `N ≥ 2`
and `Λ ≥ 1` every `i = 0` regression target is `-5 - 11/N`, since `X^λ_0 = x_0 = 1` and
`ŷ_1 ≡ -5`, so the weights `-5` have the loss `121 Λ/N²` and the weights `-5 - 11/N` the loss `0`.

The rate `O(N^{-2})` of (5.5) is nevertheless false for outputs (`PaperSpec.lq_true_error_output`).
The weights `outC` (`-5 - 11/N` at `i = 0`, `-5` at `i ≥ 1`) and `outZ` are the result of one
Picard update from the initial guess `1/3` when every sample path takes the values `1`, `15/4`,
…, `15/4`, `-5/2` on `π_N`; the regression targets are then `-5 - 11/N` at `i = 0` and `-5` at
`i ≥ 1`, fitted exactly. Their forward scheme is that of the constant field `-5` shifted by
`11/N²` after the first step, and the comparison of `Section5RateBounded` goes through with this
shift.

* `picardUpdate_loss_zero_index`, `not_isPicardUpdate_const`, `picardIteration_last_ne_const`,
  `lq_true_error_bounded_family_not_output`: the constant weights `-5` are not an output.
* `isPicardUpdate_out`, `isPicardIteration_out`: the weights `outC`, `outZ` are an output.
* `lq_true_error_output_counterexample`, `lq_true_error_output_false`: the refutation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The counterexample of `lq_true_error_bounded_proper` is not an output -/

lemma picardPaths_zero (cα s x0 T : ℝ) (N Λ : ℕ) (yhat : Fin N → ℝ → ℝ)
    (dW : Fin N → Fin Λ → ℝ) (l : Fin Λ) : picardPaths cα s x0 T N Λ yhat dW 0 l = x0 := by
  simp [picardPaths]

lemma stepSize_one_eq (N : ℕ) : stepSize 1 N = 1 / N := rfl

/-- At `x_0 = c_α = T = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2` and `N ≥ 2`, if the weights of `ŷ_1`
on three indicator functions on `[x_min, x_max]` are all `-5`, the `i = 0` regression of a Picard
update with `Λ ≥ 1` samples has, for the weights `-5`, the loss `121 Λ/N²`, while the weights
`-5 - 11/N` have the loss `0`; whatever the previous weights and the sample increments. -/
theorem picardUpdate_loss_zero_index {N Λ : ℕ} (hN : 2 ≤ N) (hΛ : 1 ≤ Λ) (s xmin xmax : ℝ)
    (hx : xmin ≤ xmax) (αprev αnew : Fin N → Fin 3 → ℝ) (dW : Fin N → Fin Λ → ℝ)
    (h1 : αnew ⟨1, by omega⟩ = fun _ => -5) :
    let γ := indicatorBasis xmin xmax 3
    let X := picardPaths 1 s 1 1 N Λ (fun j => weightField γ (αprev j)) dW
    let y := extendedField 2 (fun j => weightField γ (αnew j))
    let i : Fin N := ⟨0, by omega⟩
    let mean := (Λ : ℝ)⁻¹ * ∑ l', y i.succ (X i.succ l')
    let loss : (Fin 3 → ℝ) → ℝ := fun a => ∑ l, (y i.succ (X i.succ l)
        + stepSize 1 N * (4 * X i.castSucc l + 3 / 1 * mean) - weightField γ a (X i.castSucc l)) ^ 2
    loss (fun _ => -5) = Λ * (11 / N) ^ 2 ∧ loss (fun _ => -5 - 11 / N) = 0 := by
  intro γ X y i mean loss
  have hsucc : i.succ = Fin.castSucc (⟨1, by omega⟩ : Fin N) := Fin.ext rfl
  have hy : ∀ x, y i.succ x = -5 := fun x => by
    simp only [y, hsucc, extendedField, Fin.lastCases_castSucc, h1]
    exact weightField_indicatorBasis_three_const hx _ x
  have hX0 : ∀ l, X i.castSucc l = 1 := fun l => picardPaths_zero _ _ _ _ _ _ _ _ _
  have hc : ∀ (c x : ℝ), weightField γ (fun _ => c) x = c :=
    fun c x => weightField_indicatorBasis_three_const hx c x
  have hΛ' : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hmean : mean = -5 := by
    simp only [mean, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  constructor
  · simp only [loss, hy, hX0, hc, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, stepSize_one_eq]
    ring
  · simp only [loss, hy, hX0, hc, hmean, stepSize_one_eq]
    exact Finset.sum_eq_zero fun _ _ => by ring

/-- At `x_0 = c_α = T = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, `N ≥ 2` and `Λ ≥ 1`, with three
indicator functions on `[x_min, x_max]`, no Picard update with least-squares regression (lines
3426–3464) has the new weights `α^p_i = (-5, -5, -5)` for every `i`, whatever the previous
weights, the sample increments and the weights `β^p`: the `i = 0` regression is not minimised. -/
theorem not_isPicardUpdate_const {N Λ : ℕ} (hN : 2 ≤ N) (hΛ : 1 ≤ Λ) (s xmin xmax : ℝ)
    (hx : xmin ≤ xmax) (αprev βnew : Fin N → Fin 3 → ℝ) (dW : Fin N → Fin Λ → ℝ) :
    ¬ IsPicardUpdate 1 s 1 4 3 2 1 N 3 Λ (indicatorBasis xmin xmax 3) αprev dW
      (fun _ _ => -5) βnew := by
  intro h
  have hle := h.y_argmin ⟨0, by omega⟩ (fun _ => -5 - 11 / N)
  have hl := picardUpdate_loss_zero_index hN hΛ s xmin xmax hx αprev (fun _ _ => -5) dW rfl
  dsimp only at hle hl
  have hpos : 0 < (Λ : ℝ) * (11 / N) ^ 2 := by
    have : (0 : ℝ) < Λ := by exact_mod_cast hΛ
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  linarith [hl.1, hl.2]

/-- At `x_0 = c_α = T = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, `N ≥ 2` and `Λ ≥ 1`, with three
indicator functions on `[x_min, x_max]`, the final weights `α^P` of `P ≥ 1` Picard iterations
(lines 3400–3464) are never `(-5, -5, -5)` for every `i`, whatever the initial guess, the sample
increments and the parameter `σ`. -/
theorem picardIteration_last_ne_const {N Λ Pc : ℕ} (hN : 2 ≤ N) (hΛ : 1 ≤ Λ) (hP : 1 ≤ Pc)
    (s xmin xmax : ℝ) (hx : xmin ≤ xmax) (α β : Fin (Pc + 1) → Fin N → Fin 3 → ℝ)
    (dW : Fin Pc → Fin N → Fin Λ → ℝ)
    (h : IsPicardIteration 1 s 1 4 3 2 1 N 3 Λ Pc (indicatorBasis xmin xmax 3) α β dW) :
    α (Fin.last Pc) ≠ fun _ _ => -5 := by
  intro he
  have hp := h ⟨Pc - 1, by omega⟩
  have hs : (⟨Pc - 1, by omega⟩ : Fin Pc).succ = Fin.last Pc := Fin.ext (by simp; omega)
  rw [hs, he] at hp
  exact not_isPicardUpdate_const hN hΛ s xmin xmax hx _ _ _ hp

/-- The family of `lq_true_error_bounded_proper` (three indicator functions on `[0, 2]`, all
weights of `ŷ` equal to `-5` at every `N`) is not a family of outputs of the hybrid algorithm in
the sense of `PaperSpec.lq_true_error_output`: at `N = 2` the weights are not the final weights of
any `P ≥ 1` Picard iterations with `Λ ≥ 1` samples. -/
theorem lq_true_error_bounded_family_not_output (s : ℝ) (b : ∀ N : ℕ, Fin N → Fin 3 → ℝ) :
    ¬ ∀ N : ℕ, 1 ≤ N → ∃ Λ Pc : ℕ, 1 ≤ Λ ∧ 1 ≤ Pc ∧
      ∃ (α β : Fin (Pc + 1) → Fin N → Fin 3 → ℝ) (dW : Fin Pc → Fin N → Fin Λ → ℝ),
        IsPicardIteration 1 s 1 4 3 2 1 N 3 Λ Pc (indicatorBasis 0 2 3) α β dW ∧
        (fun _ _ => -5 : Fin N → Fin 3 → ℝ) = α (Fin.last Pc) ∧ b N = β (Fin.last Pc) := by
  intro h
  obtain ⟨Λ, Pc, hΛ, hP, α, β, dW, hI, ha, -⟩ := h 2 (by norm_num)
  exact picardIteration_last_ne_const le_rfl hΛ hP s 0 2 (by norm_num) α β dW hI ha.symm

/-! ### A family of outputs -/

/-- The weights of `ŷ_i` of the output family: `-5 - 11 τ_N` at `i = 0` and `-5` at `i ≥ 1`. -/
def outC (N : ℕ) (i : Fin N) : ℝ := -5 - if (i : ℕ) = 0 then 11 * stepSize 1 N else 0

/-- The common value of the sample paths at `t_k`: `1` at `k = 0`, `-5/2` at `k = N` and `15/4`
otherwise. -/
def outLoc (N k : ℕ) : ℝ := if k = 0 then 1 else if k = N then -5 / 2 else 15 / 4

/-- The sample increment `ΔW_i` that moves the forward pass (5.4) for `ŷ^0 ≡ 1/3` from `outLoc`
at `t_i` to `outLoc` at `t_{i+1}`. -/
def outDW (s : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (outLoc N ((i : ℕ) + 1) - outLoc N i + stepSize 1 N / 3) / s

/-- The weights of `ẑ_i` of the output family: `-5 ΔW_i/τ_N`. -/
def outZ (s : ℝ) (N : ℕ) (i : Fin N) : ℝ := outDW s N i / stepSize 1 N * -5

lemma picardPaths_out {s : ℝ} (hs : s ≠ 0) {xmin xmax : ℝ} (hx : xmin ≤ xmax) (N Λ : ℕ)
    (k : Fin (N + 1)) (l : Fin Λ) :
    picardPaths 1 s 1 1 N Λ (fun _ => weightField (indicatorBasis xmin xmax 3) fun _ => 1 / 3)
      (fun i _ => outDW s N i) k l = outLoc N k := by
  induction k using Fin.induction with
  | zero => simp [picardPaths, outLoc]
  | succ i ih =>
    simp only [picardPaths, Fin.induction_succ] at ih ⊢
    rw [ih, weightField_indicatorBasis_three_const hx]
    simp only [outDW, Fin.val_succ, Fin.val_castSucc]
    field_simp
    ring

lemma extendedField_out {xmin xmax : ℝ} (hx : xmin ≤ xmax) {N : ℕ} (i : Fin N) :
    extendedField 2 (fun j => weightField (indicatorBasis xmin xmax 3) fun _ => outC N j) i.succ
      (outLoc N i.succ) = -5 := by
  have hi := i.2
  by_cases h : (i : ℕ) + 1 = N
  · have he : i.succ = Fin.last N := Fin.ext (by simp [h])
    rw [he]
    simp only [extendedField, Fin.lastCases_last, outLoc, Fin.val_last]
    rw [if_neg (by omega)]
    norm_num
  · have he : i.succ = Fin.castSucc ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext rfl
    rw [he]
    simp only [extendedField, Fin.lastCases_castSucc]
    rw [weightField_indicatorBasis_three_const hx]
    simp [outC]

/-- The Picard update from `ŷ^0 ≡ 1/3` (the initial guess `1/K` of line 3418) with the sample
increments `outDW` (the same for every sample) has the new weights `outC` and `outZ`, for
`Λ ≥ 1`, at `x_0 = c_α = T = 1`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, `σ ≠ 0`, with three indicator
functions on `[0, 2]`. -/
lemma isPicardUpdate_out {s : ℝ} (hs : s ≠ 0) {N Λ : ℕ} (hΛ : 1 ≤ Λ) :
    IsPicardUpdate 1 s 1 4 3 2 1 N 3 Λ (indicatorBasis 0 2 3) (fun _ _ => 1 / 3)
      (fun i _ => outDW s N i) (fun i _ => outC N i) (fun i _ => outZ s N i) where
  z_argmin i β := by
    have h02 : (0 : ℝ) ≤ 2 := by norm_num
    dsimp only
    simp only [picardPaths_out hs h02, extendedField_out h02,
      weightField_indicatorBasis_three_const h02]
    refine le_of_eq_of_le (Finset.sum_eq_zero fun l _ => ?_)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp [outZ]
  y_argmin i a := by
    have h02 : (0 : ℝ) ≤ 2 := by norm_num
    dsimp only
    simp only [picardPaths_out hs h02, extendedField_out h02,
      weightField_indicatorBasis_three_const h02]
    refine le_of_eq_of_le (Finset.sum_eq_zero fun l _ => ?_)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hΛ' : (Λ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Λ ≠ 0)
    have hm : (Λ : ℝ)⁻¹ * ∑ _l' : Fin Λ, (-5 : ℝ) = -5 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hm]
    have hi := i.2
    simp only [outLoc, outC, Fin.val_castSucc]
    by_cases h : (i : ℕ) = 0
    · simp only [h, if_true]; ring
    · simp only [h, if_false, if_neg (show (i : ℕ) ≠ N by omega)]; ring

/-- The weights `outC`, `outZ` are an output of the hybrid algorithm: one Picard iteration
(lines 3400–3464) from the initial guess `1/3` with `Λ ≥ 1` samples. -/
theorem isPicardIteration_out {s : ℝ} (hs : s ≠ 0) {N Λ : ℕ} (hΛ : 1 ≤ Λ) :
    IsPicardIteration 1 s 1 4 3 2 1 N 3 Λ 1 (indicatorBasis 0 2 3)
      (fun p i _ => if (p : ℕ) = 0 then 1 / 3 else outC N i) (fun _ i _ => outZ s N i)
      (fun _ i _ => outDW s N i) := by
  intro p
  obtain rfl : p = 0 := Subsingleton.elim _ _
  exact isPicardUpdate_out hs hΛ

/-! ### The two sides of (5.5) for the output family -/

omit [MeasurableSpace Ω] in
/-- The forward component of the hybrid scheme with `c_α = x_0 = T = 1` and `ŷ_i ≡ outC_i`:
`X̂_i = 1 + 5 t_i + 11 τ² 𝟙_{i ≥ 1} + σ (w_i - w_0)`. -/
lemma hybridX_out (s : ℝ) (N : ℕ) {yh : Fin N → ℝ → ℝ} (hy : ∀ i x, yh i x = outC N i)
    (w : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) (ω : Ω) :
    hybridX 1 s 1 1 N yh w i ω = 1 + 5 * gridTime 1 N i
      + (if (i : ℕ) = 0 then 0 else 11 * stepSize 1 N ^ 2) + s * (w i ω - w 0 ω) := by
  induction i using Fin.induction with
  | zero => simp [hybridX, gridTime]
  | succ i ih =>
    simp only [hybridX, Fin.induction_succ] at ih ⊢
    rw [ih, hy]
    simp only [outC, gridTime, Fin.val_succ, Fin.val_castSucc, Nat.add_one_ne_zero, if_false]
    push_cast
    by_cases h : (i : ℕ) = 0
    · simp only [h, if_true]; push_cast; ring
    · simp only [h, if_false]; ring

variable (S : BrownianSetting P 1)

/-- At a grid time `t_j`, `j < N`: the error of `X̂_j = 1 + 5t_j + D + σ(w_j - w_0)`, `Ŷ_j = c`. -/
lemma errAt_castSucc_le_shift {N : ℕ} (hN : 1 ≤ N) (j : Fin N) (D c : ℝ)
    (Xh Yh : Fin (N + 1) → Ω → ℝ)
    (hX : ∀ ω, Xh j.castSucc ω = 1 + 5 * gridTime 1 N (Fin.castSucc j) + D
      + 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0))
    (hY : ∀ ω, Yh j.castSucc ω = c) :
    meanSq P (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (Xh j.castSucc ω))
      + meanSq P (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.castSucc j)) ω
        - oneVec (Yh j.castSucc ω))
      ≤ ENNReal.ofReal ((lqP (gridTime 1 N (Fin.castSucc j)) - 1
          - 5 * gridTime 1 N (Fin.castSucc j) - D) ^ 2) + 4
        + (ENNReal.ofReal ((lqQ (gridTime 1 N (Fin.castSucc j)) - c) ^ 2) + 40) := by
  set t := gridTime 1 N (Fin.castSucc j : Fin (N + 1)) with ht_def
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := gridTime_mem_Icc hN _
  have eX : (fun ω => lqX S (7 / 10) t ω - oneVec (Xh j.castSucc ω)) = fun ω =>
      oneVec ((lqP t - 1 - 5 * t - D) + (lqU S (7 / 10) t ω
          - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0))) := by
    funext ω
    rw [hX, lqX, ← oneVec_sub]
    congr 1
    ring
  have eY : (fun ω => lqY S (7 / 10) t ω - oneVec (Yh j.castSucc ω)) = fun ω =>
      oneVec ((lqQ t - c) + 2 * lqU S (7 / 10) t ω) := by
    funext ω
    rw [hY, lqY, ← oneVec_sub]
    congr 1
    ring
  have hU := memLp_lqU S (P := P) (s := 7 / 10) (by norm_num) (by norm_num) ht
  have hU0 := integral_lqU S (P := P) (7 / 10) ht
  have h2U : MemLp (fun ω => 2 * lqU S (7 / 10) t ω) 2 P := hU.const_mul 2
  have h2U0 : ∫ ω, 2 * lqU S (7 / 10) t ω ∂P = 0 := by rw [integral_const_mul, hU0, mul_zero]
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec,
    meanSq_add_centered _ (memLp_lqU_sub_gridW S hN _) (integral_lqU_sub_gridW S hN _),
    meanSq_add_centered _ h2U h2U0, meanSq_two_mul]
  have hκ := lqKappa_le_one S
  have hG : meanSq P (fun ω => lqU S (7 / 10) t ω
      - 7 / 10 * (S.gridW 1 N j.castSucc ω 0 - S.gridW 1 N 0 ω 0)) ≤ 4 := by
    refine (meanSq_lqU_sub_gridW_le S hN j.castSucc).trans ?_
    calc 4 * lqKappa S ≤ 4 * 1 := by gcongr
      _ = 4 := mul_one 4
  have hUU : 4 * meanSq P (lqU S (7 / 10) t) ≤ 40 := by
    have h := lintegral_lqU_sq_le S (P := P) (s := 7 / 10) (by norm_num) (by norm_num) ht
    calc 4 * meanSq P (lqU S (7 / 10) t) ≤ 4 * (2 * (4 * 1 + 1)) := by
          unfold meanSq; gcongr; exact h.trans (by gcongr)
      _ = 40 := by norm_num
  gcongr

/-- At `t_N = 1`: the error of `X̂_N = 6 + D + σ(w_N - w_0)`, `Ŷ_N = 2X̂_N` is at most
`5((p_1 - 6 - D)² + ν)`. -/
lemma errAt_last_le_shift {N : ℕ} (hN : 1 ≤ N) (D : ℝ) (Xh Yh : Fin (N + 1) → Ω → ℝ)
    (hX : ∀ ω, Xh (Fin.last N) ω = 6 + D
      + 7 / 10 * (S.gridW 1 N (Fin.last N) ω 0 - S.gridW 1 N 0 ω 0))
    (hY : ∀ ω, Yh (Fin.last N) ω = 2 * Xh (Fin.last N) ω) :
    meanSq P (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.last N)) ω - oneVec (Xh (Fin.last N) ω))
      + meanSq P (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.last N)) ω
        - oneVec (Yh (Fin.last N) ω))
      ≤ ENNReal.ofReal (5 * ((lqP 1 - 6 - D) ^ 2 + ouVarLim (7 / 10))) := by
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN
  set G : Ω → ℝ := fun ω => lqU S (7 / 10) (gridTime 1 N (Fin.last N)) ω
    - 7 / 10 * (S.gridW 1 N (Fin.last N) ω 0 - S.gridW 1 N 0 ω 0) with hG
  have eX : (fun ω => lqX S (7 / 10) (gridTime 1 N (Fin.last N)) ω
      - oneVec (Xh (Fin.last N) ω)) = fun ω => oneVec ((lqP 1 - 6 - D) + G ω) := by
    funext ω
    rw [hX, lqX, ← oneVec_sub, hG]
    simp only [h1]
    congr 1
    ring
  have eY : (fun ω => lqY S (7 / 10) (gridTime 1 N (Fin.last N)) ω
      - oneVec (Yh (Fin.last N) ω)) = fun ω => oneVec (2 * ((lqP 1 - 6 - D) + G ω)) := by
    funext ω
    rw [hY, hX, lqY, ← oneVec_sub, hG]
    simp only [h1, lqQ_one]
    congr 1
    ring
  rw [eX, eY, meanSq_oneVec, meanSq_oneVec, meanSq_two_mul,
    meanSq_add_centered _ (memLp_lqU_sub_gridW S hN _) (integral_lqU_sub_gridW S hN _)]
  have hGe : G = fun ω => lqU S (7 / 10) 1 ω
      - 7 / 10 * ((S.motion.W 0).W 1 ω - (S.motion.W 0).W 0 ω) := by
    funext ω
    rw [hG]
    simp only [gridW_zero_apply, h1]
    simp [gridTime]
  have hU : meanSq P G ≤ ENNReal.ofReal (ouVarLim (7 / 10)) := by
    rw [hGe]; exact meanSq_lqU_sub_W_le S (7 / 10)
  have hν : 0 ≤ ouVarLim (7 / 10) := by
    unfold ouVarLim
    have := exp_neg_two_mem
    nlinarith [this.1, this.2]
  calc _ = 5 * (ENNReal.ofReal ((lqP 1 - 6 - D) ^ 2) + meanSq P G) := by ring
    _ ≤ 5 * (ENNReal.ofReal ((lqP 1 - 6 - D) ^ 2) + ENNReal.ofReal (ouVarLim (7 / 10))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) hν, ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- At `t_N = 1`: the right side of (5.5) is at least `5((P_N - 6 - D)² + ouVar σ N)` when
`X̂_N = 6 + D + σ(w_N - w_0)` and `Ŷ_N = 2X̂_N`. -/
lemma rhsAt_last_ge_shift {N : ℕ} (hN : 2 ≤ N) (D : ℝ) (Xh Yh : Fin (N + 1) → Ω → ℝ)
    (hX : ∀ ω, Xh (Fin.last N) ω = 6 + D
      + 7 / 10 * (S.gridW 1 N (Fin.last N) ω 0 - S.gridW 1 N 0 ω 0))
    (hY : ∀ ω, Yh (Fin.last N) ω = 2 * Xh (Fin.last N) ω) :
    ENNReal.ofReal (5 * ((lqPE N N - 6 - D) ^ 2 + ouVar (7 / 10) N)) ≤
      meanSq P (fun ω => lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
          (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω - Xh (Fin.last N) ω)
        + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N))
            * lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
              (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω
          + lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) (gridTime 1 N (Fin.last N))
          - Yh (Fin.last N) ω) := by
  have hN1 : 1 ≤ N := by omega
  have hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) r = lqQ r :=
    fun r hr => integral_lqY S (by norm_num) (by norm_num) hr
  have h1 : gridTime 1 N (Fin.last N : ℕ) = 1 := by
    rw [Fin.val_last]; exact gridTime_one_self hN1
  set X := lqXMS 1 (7 / 10) 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) N
    (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) with hX'
  have hXe : ∀ ω, X ω = lqPE N N + ouV S N (7 / 10) N ω := fun ω => by
    rw [hX', lqXMS_eq_add S (7 / 10) hN1 hm (Fin.last N) ω, Fin.val_last]
  clear_value X
  have eF : (fun ω => X ω - Xh (Fin.last N) ω)
      = fun ω => (lqPE N N - 6 - D) + ouD S N (7 / 10) ω := by
    funext ω
    rw [hXe, hX]
    simp only [ouD, wg, gridW_zero_apply, Fin.val_last, Fin.val_zero]
    ring
  have e2 : (fun ω => lqEta 1 4 2 1 (gridTime 1 N (Fin.last N)) * X ω
      + lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P) (gridTime 1 N (Fin.last N))
      - Yh (Fin.last N) ω)
      = fun ω => 2 * ((lqPE N N - 6 - D) + ouD S N (7 / 10) ω) := by
    funext ω
    rw [lqEta_two, lqXi_two hm (gridTime_mem_Icc hN1 _), hY]
    simp only [h1, lqQ_one]
    have := congrFun eF ω
    linear_combination 2 * this
  rw [e2, eF, meanSq_two_mul,
    meanSq_add_centered _ (memLp_ouD S N (7 / 10)) (integral_ouD S N (7 / 10)),
    meanSq_eq_ofReal (memLp_ouD S N (7 / 10)), integral_ouD_sq S hN]
  have hv : 0 ≤ ouVar (7 / 10) N := by
    rw [← integral_ouD_sq S (P := P) hN]; exact integral_nonneg fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_add (sq_nonneg _) hv, ENNReal.ofReal_mul (by norm_num)]
  norm_num
  ring_nf
  exact le_rfl

omit [IsProbabilityMeasure P] in
lemma meanSq_oneMat_sub (a : ℝ) (F : Ω → ℝ) :
    meanSq P (fun ω => oneMat a - oneMat (F ω)) = meanSq P (fun ω => a - F ω) := by
  unfold meanSq
  congr 1
  funext ω
  change ‖oneMat a - oneMat (F ω)‖ₑ ^ 2 = ‖a - F ω‖ₑ ^ 2
  rw [show oneMat a - oneMat (F ω) = oneMat (a - F ω) by simp [oneMat, sub_smul], enorm_oneMat]

/-- At `t_j`, `j < N`, `N ≥ 8`: the bound of `errAt_castSucc_le_shift` for the output family is
at most `164`. -/
lemma castSucc_bound_out {N : ℕ} (hN : 8 ≤ N) (j : Fin N) :
    ENNReal.ofReal ((lqP (gridTime 1 N (Fin.castSucc j)) - 1 - 5 * gridTime 1 N (Fin.castSucc j)
        - (if ((Fin.castSucc j : Fin (N + 1)) : ℕ) = 0 then 0 else 11 * stepSize 1 N ^ 2)) ^ 2)
        + 4 + (ENNReal.ofReal ((lqQ (gridTime 1 N (Fin.castSucc j)) - outC N j) ^ 2) + 40)
      ≤ ENNReal.ofReal 164 := by
  rw [ofReal_add_four_add_forty (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN1 : 1 ≤ N := by omega
  have hτ0 : 0 < stepSize 1 N := stepSize_one_pos hN1
  have hτ : stepSize 1 N ≤ 1 / 8 := by
    rw [stepSize_one_eq]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have ht := gridTime_mem_Icc hN1 (Fin.castSucc j)
  have ht0 : (j : ℕ) = 0 → gridTime 1 N (Fin.castSucc j) = 0 := fun h => by simp [gridTime, h]
  set t := gridTime 1 N (Fin.castSucc j)
  have hp := lqP_nonneg t
  have hp3 := lqP_le ht.2 ht.1
  have hq := abs_lqQ_le ht.2 ht.1
  rw [abs_le] at hq
  have hcs : ((Fin.castSucc j : Fin (N + 1)) : ℕ) = (j : ℕ) := rfl
  by_cases h : (j : ℕ) = 0
  · rw [hcs, if_pos h]
    simp only [outC, if_pos h]
    rw [ht0 h] at hp hp3 hq ⊢
    have ha : (lqP 0 - 1 - 5 * 0 - 0) ^ 2 ≤ 4 := by nlinarith
    have hb : (lqQ 0 - (-5 - 11 * stepSize 1 N)) ^ 2 ≤ 108 := by nlinarith
    linarith
  · rw [hcs, if_neg h]
    simp only [outC, if_neg h, sub_zero]
    have hτ2 : 11 * stepSize 1 N ^ 2 ≤ 11 / 64 := by nlinarith
    have hτ3 : 0 ≤ 11 * stepSize 1 N ^ 2 := by positivity
    have ha : (lqP t - 1 - 5 * t - 11 * stepSize 1 N ^ 2) ^ 2 ≤ 38.1 := by
      nlinarith [ht.1, ht.2]
    have hb : (lqQ t - -5) ^ 2 ≤ 81 := by nlinarith
    linarith

/-- The numerical core with the shift `D ≥ 0`: for `N ≥ 8` and `max(C, 0) < N`, the right side of
(5.5) at `t_N` exceeds every bound of the left side by more than `max(C, 0)/N²`. -/
lemma core_ineq_shift {N : ℕ} (hN : 8 ≤ N) {C : ℝ} (hC : max C 0 < N) {D : ℝ} (hD : 0 ≤ D) :
    max 164 (5 * ((lqP 1 - 6 - D) ^ 2 + ouVarLim (7 / 10))) + max C 0 / (N : ℝ) ^ 2
      < 5 * ((lqPE N N - 6 - D) ^ 2 + ouVar (7 / 10) N) := by
  have h0 := core_ineq hN hC
  have hN2 : 2 ≤ N := by omega
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hτ0 := (stepSize_one_pos (by omega : 1 ≤ N)).le
  have hd := lqPE_error_ge hN (le_refl N)
  rw [gridTime_one_self (by omega)] at hd
  have hρ0 : 0 ≤ 1 - 2 * stepSize 1 N := by
    rw [one_sub_two_mul_stepSize]; exact one_sub_two_div_nonneg hN2
  have hρ1 : 1 - 2 * stepSize 1 N ≤ 1 := by linarith
  have hρN := pow_le_one₀ (n := N) hρ0 hρ1
  have hB := lqB_pos
  have hdpos : 0 ≤ lqP 1 - lqPE N N := by
    refine le_trans ?_ hd
    have := exp_pos (-4)
    have : 0 ≤ 1 - (1 - 2 * stepSize 1 N) ^ N := by linarith
    positivity
  have hp1 := lqP_one_le
  have hv := ouVar_ge hN2 (7 / 10)
  obtain ⟨hu1, hu2⟩ := exp_neg_two_mem
  have h4N : 4 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN0]; linarith
  have hv0 : 0 ≤ ouVar (7 / 10) N := by
    refine le_trans ?_ hv
    have : 0 ≤ 1 - exp (-2) ^ 2 := by nlinarith
    have : 0 ≤ 1 - 4 / (N : ℝ) := by linarith
    positivity
  have hc : max C 0 / (N : ℝ) ^ 2 < 1 / 8 := by
    have h1 : max C 0 / (N : ℝ) ^ 2 < 1 / N := by
      rw [div_lt_div_iff₀ (by positivity) hN0]
      nlinarith
    have h2 : 1 / (N : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hN'
    linarith
  rw [← max_add_add_right]
  refine max_lt ?_ ?_
  · have h6 : 5.95 ≤ 6 - lqPE N N := by linarith
    have h7 : 35.4 ≤ (lqPE N N - 6 - D) ^ 2 := by nlinarith
    nlinarith
  · have h1 := lt_of_le_of_lt (le_max_right _ _) (by rwa [← max_add_add_right] at h0)
    nlinarith [mul_nonneg hD hdpos]

/-- For every constant `C` there is an `N` at which the right side of (5.5) exceeds the left side
plus `C/N²`, for the solution `lqSolution_solves` and the output family: three indicator
functions on `[0, 2]`, the weights `outC` for `ŷ` and `outZ` for `ẑ`. -/
theorem lq_true_error_output_counterexample (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ¬ (
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW 1 N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis 0 2 3) fun _ => outC N i
      let zh : Fin N → ℝ → ℝ := fun i =>
        weightField (indicatorBasis 0 2 3) fun _ => outZ (7 / 10) N i
      let Xh := hybridX 1 (7 / 10) 1 1 N yh w
      let Yh := hybridY 1 (7 / 10) 1 2 1 N yh w
      let Zh := hybridZ 1 (7 / 10) 1 1 N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, lqY S (7 / 10) r ω 0 ∂P
      let XMS := lqXMS 1 (7 / 10) 1 4 3 2 1 m N w
      let lhs := errGridAt P 1 N (lqX S (7 / 10)) (lqY S (7 / 10))
        (fun i _ => oneMat (7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta 1 4 2 1 (gridTime 1 N i) * XMS i ω
            + lqXi 1 4 3 2 1 m (gridTime 1 N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => 7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i) - Zh i ω)
          * ENNReal.ofReal (stepSize 1 N)
      rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)) := by
  refine ⟨⌈max C 0⌉₊ + 8, by omega, ?_⟩
  set N := ⌈max C 0⌉₊ + 8 with hN_def
  have hN8 : 8 ≤ N := by omega
  have hN : 1 ≤ N := by omega
  have hCN : max C 0 < N := by
    have := Nat.le_ceil (max C 0)
    have : ((⌈max C 0⌉₊ + 8 : ℕ) : ℝ) = (⌈max C 0⌉₊ : ℝ) + 8 := by push_cast; ring
    rw [hN_def, this]; linarith
  intro h
  dsimp only [errGridAt] at h
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hy : ∀ (i : Fin N) (x : ℝ), (fun (i : Fin N) =>
      weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outC N i) i x = outC N i :=
    fun i x => weightField_indicatorBasis_three_const h02 _ x
  have hz : ∀ (i : Fin N) (x : ℝ), (fun (i : Fin N) =>
      weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outZ (7 / 10) N i) i x
        = outZ (7 / 10) N i :=
    fun i x => weightField_indicatorBasis_three_const h02 _ x
  have hD0 : 0 ≤ 11 * stepSize 1 N ^ 2 := by positivity
  have hcore := core_ineq_shift hN8 hCN hD0
  clear_value N
  have hN0 : N ≠ 0 := by omega
  have hXl : ∀ ω, hybridX 1 (7 / 10) 1 1 N (fun (i : Fin N) =>
      weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outC N i)
      (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω = 6 + 11 * stepSize 1 N ^ 2
        + 7 / 10 * (S.gridW 1 N (Fin.last N) ω 0 - S.gridW 1 N 0 ω 0) := fun ω => by
    rw [hybridX_out _ _ hy, Fin.val_last, gridTime_one_self hN, if_neg hN0]
    ring
  have hYl : ∀ ω, hybridY 1 (7 / 10) 1 2 1 N (fun (i : Fin N) =>
      weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outC N i)
      (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω = 2 * hybridX 1 (7 / 10) 1 1 N
        (fun (i : Fin N) => weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outC N i)
        (fun i ω => S.gridW 1 N i ω 0) (Fin.last N) ω := fun ω => by
    simp only [hybridY, Fin.lastCases_last]
  have hZfin : (∑ i : Fin N, meanSq P (fun ω => 7 / 10 * lqEta 1 4 2 1 (gridTime 1 N i)
      - hybridZ 1 (7 / 10) 1 1 N (fun (i : Fin N) =>
        weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outC N i)
        (fun (i : Fin N) => weightField (indicatorBasis 0 2 3) fun (_ : Fin 3) => outZ (7 / 10) N i)
        (fun i ω => S.gridW 1 N i ω 0) i ω) * ENNReal.ofReal (stepSize 1 N)) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    simp only [hybridZ, hz, meanSq, lintegral_const, measure_univ, mul_one]
    exact ENNReal.pow_ne_top enorm_ne_top
  refine not_le_of_bounds_cancel h
    (Finset.sum_congr rfl fun i _ => by rw [meanSq_oneMat_sub]) rfl hZfin (j := Fin.last N)
    (Lb := max 164 (5 * ((lqP 1 - 6 - 11 * stepSize 1 N ^ 2) ^ 2 + ouVarLim (7 / 10))))
    (δ := max C 0 / (N : ℝ) ^ 2) (fun i => ?_)
    (rhsAt_last_ge_shift S (by omega) _ _ _ hXl hYl) ?_ (le_max_of_le_left (by norm_num))
    (by positivity) hcore
  · induction i using Fin.lastCases with
    | last =>
      exact (errAt_last_le_shift S hN _ _ _ hXl hYl).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    | cast j =>
      refine (errAt_castSucc_le_shift S hN j _ (outC N j) _ _ (fun ω => ?_) (fun ω => ?_)).trans
        ((castSucc_bound_out hN8 j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      · rw [hybridX_out _ _ hy]
      · simp only [hybridY, Fin.lastCases_castSucc]
        exact hy j _
  · refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact le_max_left _ _

/-- The rate `O(N^{-2})` of the true error (5.5) (lines 3478–3492) is false also for outputs of
the hybrid algorithm (`PaperSpec.lq_true_error_output`): at `x_0 = T = c_α = 1`, `σ = 0.7`,
`c_x = 4`, `h̄ = 3`, `c_g = 2`, on a complete space with a Brownian setting in dimension one, the
weights `outC`, `outZ` on three indicator functions on `[0, 2]` are, for every `N ≥ 1`, the
result of one Picard iteration from the initial guess `1/3` with one sample, and no constant `C`
bounds the difference of the two sides by `C/N²`. -/
theorem lq_true_error_output_false : ¬ PaperSpec.lq_true_error_output := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, hC⟩ := h 1 1 1 (7 / 10) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (7 / 10)) (lqY S (7 / 10)) (lqZ (7 / 10))
    (lqSolution_solves S (by norm_num) (by norm_num)) (fun _ => 3) (fun _ => le_rfl) 0 2
    (fun N i _ => outC N i) (fun N i _ => outZ (7 / 10) N i)
    (fun N _ => ⟨1, 1, le_rfl, le_rfl, _, _, _,
      isPicardIteration_out (by norm_num : (7 / 10 : ℝ) ≠ 0) (N := N) le_rfl, rfl, rfl⟩)
  obtain ⟨N, hN, hfail⟩ := lq_true_error_output_counterexample S C
  exact hfail (hC N hN).2

end MVFBSDE.Acceptance
