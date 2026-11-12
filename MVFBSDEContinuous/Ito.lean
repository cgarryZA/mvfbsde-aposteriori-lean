/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Setting
import LevyStochCalc.Brownian.MultidimIto

/-!
# The Itô integral of matrix-valued integrands on `[0, T]`

The stochastic integrals `∫_0^t σ_s dW_s` and `∫_0^t Z_s dW_s` of (1.1) (arXiv v3,
lines 353–367), for integrands with values in `ℝ^{k×d}` given on `[0, T]`. Row `a` of
`∫_0^t H_s dW_s` is `∑_j ∫_0^t H^{aj}_s dW^j_s`, LevyStochCalc's multidimensional integral
`MultidimBrownianMotion.stochasticIntegral` of the row.

LevyStochCalc asks of an integrand joint measurability, progressive measurability and square
integrability on every finite horizon `[0, T']`. The paper poses the problem on `[0, T]`, so the
conditions here (`IsItoIntegrand`) are on `[0, T]` only, and the integrand is extended by zero
outside `[0, T]` (`extendByZero`). The lemmas `IsItoIntegrand.measurable_entry`,
`IsItoIntegrand.progressive_entry` and `IsItoIntegrand.lintegral_entry_lt_top` derive the
library's conditions for the extension.

* `extendByZero T H` is `H` on `[0, T]` and `0` elsewhere.
* `IsItoIntegrand 𝓕 T H`: `H` is measurable on `Ω × [0, T]`, progressively measurable on
  `[0, T]` and `𝔼 ∫_0^T |H_s|² ds < ∞`.
* `BrownianSetting.itoIntegral S hH t` is `∫_0^t H_s dW_s`, for `t ∈ [0, T]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim LevyStochCalc.Probability
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The process `H` on `[0, T]`, extended by zero to all times. -/
def extendByZero (T : ℝ) (H : ℝ → Ω → E) (s : ℝ) (ω : Ω) : E :=
  (Set.Icc 0 T).indicator (fun s => H s ω) s

/-- An integrand of the Itô integral on `[0, T]` for the filtration `𝓕`: `(ω, s) ↦ H_s(ω)` is
measurable on `Ω × [0, T]`, for every `t ∈ [0, T]` its restriction to `Ω × [0, t]` is
`𝓕_t ⊗ 𝓑`-measurable (progressive measurability on `[0, T]`), and `𝔼 ∫_0^T |H_s|² ds < ∞`. -/
structure IsItoIntegrand (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (H : ℝ → Ω → E) :
    Prop where
  measurable : Measurable fun p : Ω × ℝ => extendByZero T H p.2 p.1
  progressive : ∀ t ∈ Set.Icc 0 T, StronglyMeasurable[(𝓕 t).prod inferInstance]
    fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun s => H s p.1) p.2
  sq_integrable : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖H s ω‖ₑ ^ 2 ∂volume ∂P < ∞

namespace IsItoIntegrand

variable {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {k d : ℕ} {H : ℝ → Ω → Mat k d}

/-- The entries of the extension by zero are jointly measurable (LevyStochCalc's `h_meas`). -/
lemma measurable_entry (hH : IsItoIntegrand P 𝓕 T H) (a : Fin k) (j : Fin d) :
    Measurable (Function.uncurry fun ω s => extendByZero T H s ω (a, j)) :=
  (EuclideanSpace.proj (a, j) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp hH.measurable

/-- The entries of the extension by zero are progressively measurable for `𝓕` at every time
(LevyStochCalc's `h_progMeas`). -/
lemma progressive_entry (hH : IsItoIntegrand P 𝓕 T H) (a : Fin k) (j : Fin d) :
    ProgressivelyMeasurable 𝓕 fun ω s => extendByZero T H s ω (a, j) := by
  intro t
  by_cases h : 0 ≤ t ∧ 0 ≤ T
  · have hu : min t T ∈ Set.Icc 0 T := ⟨le_min h.1 h.2, min_le_right _ _⟩
    have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator
        (fun s => extendByZero T H s p.1 (a, j)) p.2) =
        fun p => (EuclideanSpace.proj (a, j) : Mat k d →L[ℝ] ℝ)
          ((Set.Icc 0 (min t T)).indicator (fun s => H s p.1) p.2) := by
      funext p
      simp only [extendByZero, Set.indicator_apply, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      split_ifs <;> simp_all
    rw [heq]
    refine (EuclideanSpace.proj (a, j) : Mat k d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable ?_
    refine (hH.progressive _ hu).mono ?_
    exact sup_le_sup_right (MeasurableSpace.comap_mono (𝓕.mono (min_le_left _ _))) _
  · have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator
        (fun s => extendByZero T H s p.1 (a, j)) p.2) = fun _ => 0 := by
      funext p
      simp only [extendByZero, Set.indicator_apply, Set.mem_Iic, Set.mem_Icc]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; apply h; constructor <;> linarith)
    rw [heq]
    exact stronglyMeasurable_const

/-- The entries of the extension by zero are square integrable on every horizon `[0, T']`
(LevyStochCalc's `h_sq_int_global`). -/
lemma lintegral_entry_lt_top (hH : IsItoIntegrand P 𝓕 T H) (a : Fin k) (j : Fin d) (T' : ℝ)
    (_ : 0 < T') : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖extendByZero T H s ω (a, j)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hH.sq_integrable
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Set.Icc 0 T
  · simp only [extendByZero, Set.indicator_of_mem hs]
    rw [enorm_eq_nnnorm]
    gcongr
    exact_mod_cast PiLp.nnnorm_apply_le (H s ω) (a, j)
  · simp [extendByZero, Set.indicator_of_notMem hs]

end IsItoIntegrand

namespace BrownianSetting

variable {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (S : BrownianSetting P d)

/-- The Itô integral `∫_0^t H_s dW_s ∈ ℝ^k` of an integrand `H` with values in `ℝ^{k×d}` on
`[0, T]`, for the Brownian motion and the filtration of the setting: row `a` is
`∑_j ∫_0^t H^{aj}_s dW^j_s`, the integral of the extension of `H` by zero. -/
def itoIntegral {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) (t : ℝ) (ω : Ω) : Vec k :=
  WithLp.toLp 2 fun a => S.motion.stochasticIntegral S.filtration S.isBrownianFiltration
    (fun s ω j => extendByZero T H s ω (a, j)) (hH.measurable_entry a)
    (hH.progressive_entry a) (hH.lintegral_entry_lt_top a) t ω

end BrownianSetting

end MVFBSDE
