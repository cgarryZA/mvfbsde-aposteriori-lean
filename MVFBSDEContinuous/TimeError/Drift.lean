/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.ItoGrid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The time integral against its Euler sum on the grid

For an integrable `f : [0, T] → E` and values `c_j` on the uniform grid `π_N`,
`|∫_0^{t_{i+1}} f - ∑_{j ≤ i} τ_N c_j|² ≤ T ∑_{j < N} ∫_{t_j}^{t_{j+1}} |f_s - c_j|² ds`,
by additivity of the integral over the cells and the Cauchy–Schwarz inequality on each cell and
over the cells.

* `sq_sum_le_card_mul_sum_sq'`: `(∑ a_j)² ≤ #s ∑ a_j²` in `ℝ≥0∞`.
* `sq_setLIntegral_le`: `(∫_I g)² ≤ |I| ∫_I g²` in `ℝ≥0∞`.
* `sq_integral_sub_euler_le`: the bound above.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

/-- The Cauchy–Schwarz inequality for a finite sum in `ℝ≥0∞`: `(∑ a_j)² ≤ #s ∑ a_j²`. -/
lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, a i ^ 2 := by
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun _ => 1) a Real.HolderConjugate.two_two
  simp only [one_mul, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 := pow_le_pow_left' h 2
  refine h2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- The Cauchy–Schwarz inequality on a set: `(∫_I g)² ≤ |I| ∫_I g²` in `ℝ≥0∞`. -/
lemma sq_setLIntegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := g) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := pow_le_pow_left' h 2
  refine h2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

lemma sum_Iic_eq_sum_range {M : Type*} [AddCommMonoid M] {N : ℕ} (i : Fin N) (g : ℕ → M) :
    ∑ j ∈ Finset.Iic i, g j = ∑ k ∈ Finset.range ((i : ℕ) + 1), g k := by
  have h := Finset.sum_map (Finset.Iic i) Fin.valEmbedding g
  rw [Fin.map_valEmbedding_Iic] at h
  simp only [Fin.valEmbedding_apply] at h
  rw [← h]
  congr 1
  ext k
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The time integral against its Euler sum.** For `T > 0`, `N ≥ 1`, `f` integrable on
`[0, T]`, values `c_j` and `i < N`,
`|∫_{[0, t_{i+1}]} f - ∑_{j ≤ i} τ_N c_j|² ≤ T ∑_{j < N} ∫_{[t_j, t_{j+1}]} |f_s - c_j|² ds`. -/
theorem sq_integral_sub_euler_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E}
    (hf : IntegrableOn f (Set.Icc 0 T)) (c : Fin N → E) (i : Fin N) :
    ‖(∫ s in Set.Icc 0 (gridTime T N (i + 1)), f s)
        - ∑ j ∈ Finset.Iic i, stepSize T N • c j‖ₑ ^ 2
      ≤ ENNReal.ofReal T * ∑ j : Fin N,
          ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), ‖f s - c j‖ₑ ^ 2 := by
  classical
  have hτ : 0 < stepSize T N := stepSize_pos' hT hN
  have hNτ : (N : ℝ) * stepSize T N = T := by simp only [stepSize]; field_simp
  have hgT : ∀ k : ℕ, k ≤ N → gridTime T N k ≤ T := fun k hk => by
    have := gridTime_mono hT.le N hk
    rwa [show gridTime T N N = T from by simp only [gridTime, stepSize]; field_simp] at this
  have hcellT : ∀ j : Fin N, Set.Icc (gridTime T N j) (gridTime T N (j + 1)) ⊆ Set.Icc 0 T :=
    fun j => Set.Icc_subset_Icc (gridTime_nonneg hT.le N j) (hgT _ (by omega))
  have hle : ∀ k : ℕ, gridTime T N k ≤ gridTime T N (k + 1) := fun k =>
    (gridTime_lt_succ hT hN k).le
  -- the integral over `[0, t_{i+1}]` splits over the cells
  have hsplit : (∫ s in Set.Icc 0 (gridTime T N (i + 1)), f s)
      = ∑ j ∈ Finset.Iic i, ∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), f s := by
    have hii : ∀ k : ℕ, k < (i : ℕ) + 1 → IntervalIntegrable f volume (gridTime T N k)
        (gridTime T N (k + 1)) := by
      intro k hk
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hle k)]
      exact hf.mono_set (Set.Icc_subset_Icc (gridTime_nonneg hT.le N k) (hgT _ (by omega)))
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => gridTime T N k)
      hii
    rw [sum_Iic_eq_sum_range i (fun k => ∫ s in Set.Icc (gridTime T N k)
      (gridTime T N (k + 1)), f s)]
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hle _)]
    rw [hadj, show gridTime T N 0 = 0 by simp [gridTime],
      intervalIntegral.integral_of_le (gridTime_nonneg hT.le N _)]
  have hcell : ∀ j : Fin N, (∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), f s)
      - stepSize T N • c j
      = ∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), (f s - c j) := by
    intro j
    rw [integral_sub (hf.mono_set (hcellT j)) (integrableOn_const (by simp)),
      setIntegral_const, Measure.real, Real.volume_Icc, gridTime_succ_sub',
      ENNReal.toReal_ofReal hτ.le]
  rw [hsplit, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => hcell j]
  set a : Fin N → ℝ≥0∞ := fun j =>
    ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), ‖f s - c j‖ₑ with ha
  calc ‖∑ j ∈ Finset.Iic i, ∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        (f s - c j)‖ₑ ^ 2
      ≤ (∑ j : Fin N, a j) ^ 2 := by
        gcongr
        refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
          enorm_integral_le_lintegral_enorm _).trans ?_)
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
    _ ≤ (N : ℝ≥0∞) * ∑ j : Fin N, a j ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq' Finset.univ a
    _ ≤ (N : ℝ≥0∞) * ∑ j : Fin N, ENNReal.ofReal (stepSize T N) *
          ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), ‖f s - c j‖ₑ ^ 2 := by
        gcongr with j _
        have h := sq_setLIntegral_le (volume.restrict
          (Set.Icc (gridTime T N j) (gridTime T N (j + 1)))) (g := fun s => ‖f s - c j‖ₑ)
          ((hf.mono_set (hcellT j)).aestronglyMeasurable.sub
            aestronglyMeasurable_const).enorm
        rwa [Measure.restrict_apply_univ, Real.volume_Icc, gridTime_succ_sub'] at h
    _ = _ := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hNτ]

end MVFBSDE.ItoStep
