/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Error
import MVFBSDE.CondExp
import MVFBSDE.Continuation
import MVFBSDEContinuous.TimeError.ItoGrid

/-!
# The error `ERR` bounded by `R_π` and `ERR_π`

The quasi-triangle inequality `ERR(X̂, Ŷ, Ẑ) ≤ 2 R_π(X, Y, Z) + 2 ERR_π(X̂, Ŷ, Ẑ)` (arXiv v3,
lines 2789–2790), and the expression of `ERR_π` as the distance of the components `(X, Y, Z)`
of two tuples on the grid.

* `errCont_le_two_mul`: the inequality, for a triple whose differences with the grid values
  `(X_{t_i}, Y_{t_i}, Z̄_i)` are measurable.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

lemma InSN.aesm_X {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {W : Fin (N + 1) → Ω → Vec d}
    {u : Tuple Ω n m d N} (h : InSN P 𝓕 T N W u) (i : Fin (N + 1)) :
    AEStronglyMeasurable (u.X i) P := (h.X i).2.1

lemma InSN.aesm_Y {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {W : Fin (N + 1) → Ω → Vec d}
    {u : Tuple Ω n m d N} (h : InSN P 𝓕 T N W u) (i : Fin (N + 1)) :
    AEStronglyMeasurable (u.Y i) P := (h.Y i).2.1

lemma InSN.aesm_Z {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {W : Fin (N + 1) → Ω → Vec d}
    {u : Tuple Ω n m d N} (h : InSN P 𝓕 T N W u) (i : Fin N) :
    AEStronglyMeasurable (u.Z i) P := (h.Z i).2.1

/-- `𝔼|U - W|² ≤ 2 𝔼|V - W|² + 2 𝔼|U - V|²` when `V - W` is measurable. -/
lemma meanSq_sub_le_two' {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    {U V W : Ω → E} (h : AEStronglyMeasurable (fun ω => V ω - W ω) P) :
    meanSq P (fun ω => U ω - W ω)
      ≤ 2 * meanSq P (fun ω => U ω - V ω) + 2 * meanSq P (fun ω => V ω - W ω) := by
  have := meanSq_add_le (P := P) (V := fun ω => U ω - V ω) h
  rw [add_comm (2 * meanSq P (fun ω => U ω - V ω))]
  simpa only [sub_add_sub_cancel'] using this

/-- On one step of the grid,
`𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - Ẑ_i|² dt`
`≤ 2 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t - Z̄_i|² dt + 2 𝔼|Z̄_i - Ẑ_i|² τ_N`
for any `Z̄_i` with `Z̄_i - Ẑ_i` measurable. -/
lemma lintegral_cell_le {P : Measure Ω} (T : ℝ) (N : ℕ) (i : ℕ) (Z : ℝ → Ω → Mat m d)
    (Zb Zh : Ω → Mat m d) (h : AEStronglyMeasurable (fun ω => Zb ω - Zh ω) P) :
    ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)), ‖Z t ω - Zh ω‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
          ‖Z t ω - Zb ω‖ₑ ^ 2 ∂volume ∂P
        + 2 * (meanSq P (fun ω => Zb ω - Zh ω) * ENNReal.ofReal (stepSize T N)) := by
  set I := Set.Icc (gridTime T N i) (gridTime T N (i + 1))
  have hvol : volume I = ENNReal.ofReal (stepSize T N) := by
    simp only [I, Real.volume_Icc, ItoStep.gridTime_succ_sub']
  have hinner : ∀ ω, ∫⁻ t in I, ‖Z t ω - Zh ω‖ₑ ^ 2 ∂volume
      ≤ 2 * ∫⁻ t in I, ‖Z t ω - Zb ω‖ₑ ^ 2 ∂volume
        + 2 * ‖Zb ω - Zh ω‖ₑ ^ 2 * ENNReal.ofReal (stepSize T N) := by
    intro ω
    calc ∫⁻ t in I, ‖Z t ω - Zh ω‖ₑ ^ 2 ∂volume
        ≤ ∫⁻ t in I, (2 * ‖Z t ω - Zb ω‖ₑ ^ 2 + 2 * ‖Zb ω - Zh ω‖ₑ ^ 2) ∂volume := by
          refine lintegral_mono fun t => ?_
          have := enorm_add_sq_le (Z t ω - Zb ω) (Zb ω - Zh ω)
          rwa [sub_add_sub_cancel] at this
      _ = 2 * ∫⁻ t in I, ‖Z t ω - Zb ω‖ₑ ^ 2 ∂volume
          + 2 * ‖Zb ω - Zh ω‖ₑ ^ 2 * ENNReal.ofReal (stepSize T N) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
            setLIntegral_const, hvol]
      _ ≤ _ := le_rfl
  have hmeas : AEMeasurable (fun ω => 2 * ‖Zb ω - Zh ω‖ₑ ^ 2 * ENNReal.ofReal (stepSize T N)) P :=
    ((h.enorm.pow_const 2).const_mul 2).mul_const _
  calc ∫⁻ ω, ∫⁻ t in I, ‖Z t ω - Zh ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, (2 * ∫⁻ t in I, ‖Z t ω - Zb ω‖ₑ ^ 2 ∂volume
          + 2 * ‖Zb ω - Zh ω‖ₑ ^ 2 * ENNReal.ofReal (stepSize T N)) ∂P := lintegral_mono hinner
    _ = 2 * ∫⁻ ω, ∫⁻ t in I, ‖Z t ω - Zb ω‖ₑ ^ 2 ∂volume ∂P
        + 2 * (meanSq P (fun ω => Zb ω - Zh ω) * ENNReal.ofReal (stepSize T N)) := by
      rw [lintegral_add_right' _ hmeas, lintegral_const_mul' _ _ (by norm_num),
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num)]
      simp only [meanSq, mul_assoc]

/-- **`ERR ≤ 2 (R_π + ERR_π)`.** For processes `(X, Y, Z)` on `[0, T]` and a triple
`(X̂, Ŷ, Ẑ)` on `π_N` whose differences `X_{t_i} - X̂_i`, `Y_{t_i} - Ŷ_i` and `Z̄_i - Ẑ_i` are
measurable, `ERR(X̂, Ŷ, Ẑ) ≤ 2 R_π(X, Y, Z) + 2 ERR_π(X̂, Ŷ, Ẑ)`. -/
theorem errCont_le_two_mul (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d)
    (hX : ∀ i : Fin (N + 1), AEStronglyMeasurable (fun ω => X (gridTime T N i) ω - Xh i ω) P)
    (hY : ∀ i : Fin (N + 1), AEStronglyMeasurable (fun ω => Y (gridTime T N i) ω - Yh i ω) P)
    (hZ : ∀ i : Fin N, AEStronglyMeasurable (fun ω => zBar P 𝓕 T N Z i ω - Zh i ω) P) :
    errCont P T N X Y Z Xh Yh Zh
      ≤ 2 * pathRegularity P 𝓕 T N X Y Z + 2 * errGrid P 𝓕 T N X Y Z Xh Yh Zh := by
  set SR := ⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
        + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω) with hSR
  set Sπ := ⨆ i : Fin (N + 1), meanSq P (fun ω => X (gridTime T N i) ω - Xh i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i ω) with hSπ
  have hsup : (⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      meanSq P (fun ω => X t ω - Xh i.castSucc ω) + meanSq P (fun ω => Y t ω - Yh i.castSucc ω))
      ≤ 2 * SR + 2 * Sπ := by
    refine iSup_le fun i => iSup₂_le fun t ht => ?_
    have hR : meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
        + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω) ≤ SR :=
      le_iSup_of_le i (le_iSup₂_of_le t ht le_rfl)
    have hπ : meanSq P (fun ω => X (gridTime T N i) ω - Xh i.castSucc ω)
        + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i.castSucc ω) ≤ Sπ :=
      le_iSup_of_le i.castSucc le_rfl
    calc meanSq P (fun ω => X t ω - Xh i.castSucc ω) + meanSq P (fun ω => Y t ω - Yh i.castSucc ω)
        ≤ (2 * meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
            + 2 * meanSq P (fun ω => X (gridTime T N i) ω - Xh i.castSucc ω))
          + (2 * meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω)
            + 2 * meanSq P (fun ω => Y (gridTime T N i) ω - Yh i.castSucc ω)) :=
          add_le_add (meanSq_sub_le_two' (hX i.castSucc)) (meanSq_sub_le_two' (hY i.castSucc))
      _ = 2 * (meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
            + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω))
          + 2 * (meanSq P (fun ω => X (gridTime T N i) ω - Xh i.castSucc ω)
            + meanSq P (fun ω => Y (gridTime T N i) ω - Yh i.castSucc ω)) := by ring
      _ ≤ 2 * SR + 2 * Sπ := by gcongr
  have hsum : ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
        ‖Z t ω - Zh i ω‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
          ‖Z t ω - zBar P 𝓕 T N Z i ω‖ₑ ^ 2 ∂volume ∂P
        + 2 * ∑ i : Fin N, meanSq P (fun ω => zBar P 𝓕 T N Z i ω - Zh i ω) *
          ENNReal.ofReal (stepSize T N) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => lintegral_cell_le T N i Z _ _ (hZ i)
  unfold errCont pathRegularity errGrid
  rw [← hSR, ← hSπ]
  calc _ ≤ (2 * SR + 2 * Sπ) + (2 * ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in
          Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
          ‖Z t ω - zBar P 𝓕 T N Z i ω‖ₑ ^ 2 ∂volume ∂P
        + 2 * ∑ i : Fin N, meanSq P (fun ω => zBar P 𝓕 T N Z i ω - Zh i ω) *
          ENNReal.ofReal (stepSize T N)) := add_le_add hsup hsum
    _ = _ := by ring

end MVFBSDE
