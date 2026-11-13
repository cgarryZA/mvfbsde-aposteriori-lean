/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.CuckerSmaleControl

/-!
# The converse of the reduction of (5.8)

A solution `(V, Y², Z²)` of the reduced system `csReduced` (arXiv v3, lines 4006–4013) extends to
a solution of (5.8) with `β = 0`, positions `X_t = x_0 + ∫_0^t V`, `Y¹ = 0` and `Z¹ = 0`.

The positions must be adapted. `V` is adapted and jointly measurable but not assumed
progressive; still `∫_0^t V_s ds` agrees almost surely with its conditional expectation given
`𝓕_t` (`ae_eq_condExp_setIntegral`: for each `s ≤ t`, `V_s` is `𝓕_t`-measurable, so `∫_0^t V`
minus its conditional expectation is orthogonal to itself), and the filtration contains the null
sets.

* `integral_mul_condExp_eq`: `𝔼[f g] = 𝔼[𝔼[f | 𝓜] g]` for `𝓜`-measurable `g`.
* `ae_eq_condExp_setIntegral`: the adaptedness of `∫_0^t V` up to a null set.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MVFBSDE

variable {Ω : Type} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- `𝔼[f g] = 𝔼[𝔼[f | 𝓜] g]` for `𝓜`-measurable `g`. -/
lemma integral_mul_condExp_eq (hm : m ≤ m0) {f g : Ω → ℝ}
    (hg : StronglyMeasurable[m] g) (hfg : Integrable (f * g) P) (hf : Integrable f P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, P[f | m] ω * g ω ∂P := by
  have h1 := integral_condExp (μ := P) hm (f := f * g)
  rw [integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg hfg hf)] at h1
  exact h1.symm

/-- For `F = ∫_0^t U_s ds` with `U` square integrable on `Ω × [0, t]` and `U_s`
`𝓜`-measurable for every `s ≤ t`, `F = 𝔼[F | 𝓜]` almost surely. -/
lemma ae_eq_condExp_setIntegral (hm : m ≤ m0) {t : ℝ}
    {U : ℝ → Ω → ℝ} (hU2 : MemLp (fun p : Ω × ℝ => U p.2 p.1) 2 (P.prod (volume.restrict
      (Icc (0 : ℝ) t))))
    (hUm : ∀ s ∈ Icc (0 : ℝ) t, StronglyMeasurable[m] (U s)) :
    (fun ω => ∫ s in Icc 0 t, U s ω) =ᵐ[P] P[fun ω => ∫ s in Icc 0 t, U s ω | m] := by
  set μ := P.prod (volume.restrict (Icc (0 : ℝ) t))
  set F : Ω → ℝ := fun ω => ∫ s in Icc 0 t, U s ω
  set K := P[F | m]
  have hUi : Integrable (fun p : Ω × ℝ => U p.2 p.1) μ := hU2.integrable one_le_two
  have hFm : AEStronglyMeasurable F P := by
    have := hUi.aestronglyMeasurable.integral_prod_right'
    exact this
  -- `F` is square integrable
  have hF2 : MemLp F 2 P := by
    refine ⟨hFm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hpt : ∀ ω, ‖F ω‖ₑ ^ 2 ≤ ENNReal.ofReal t * ∫⁻ s in Icc 0 t, ‖U s ω‖ₑ ^ 2 := by
      intro ω
      have h := nnnorm_setIntegral_sq_le (fun s => U s ω) (a := 0) (b := t)
      simp only [F, integral_Icc_eq_integral_Ioc, enorm_eq_nnnorm, sub_zero] at h ⊢
      refine h.trans ?_
      gcongr
      exact Ioc_subset_Icc_self
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have h := hU2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    have h' := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
    rwa [lintegral_prod _ (hU2.1.aemeasurable.enorm.pow_const 2)] at h'
  have hK2 : MemLp K 2 P := hF2.condExp one_le_two
  have hKm : StronglyMeasurable[m] K := stronglyMeasurable_condExp
  set D : Ω → ℝ := fun ω => F ω - K ω
  have hD2 : MemLp D 2 P := hF2.sub hK2
  -- `𝔼[D K] = 0`
  have hDK : ∫ ω, D ω * K ω ∂P = 0 := by
    have h := integral_mul_condExp_eq hm hKm (hF2.integrable_mul hK2)
      (hF2.integrable one_le_two)
    simp only [D, sub_mul]
    have i1 : Integrable (fun ω => F ω * K ω) P := hF2.integrable_mul hK2
    have i2 : Integrable (fun ω => K ω * K ω) P := hK2.integrable_mul hK2
    rw [integral_sub i1 i2, h]
    simp [K]
  -- `𝔼[D U_s] = 0` for almost every `s`, hence `𝔼[D F] = 0`
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), MemLp (U s) 2 P := by
    have h := hU2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    have h' := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
    have hmeas := hU2.1.aemeasurable.enorm.pow_const 2
    rw [lintegral_prod_symm _ hmeas] at h'
    have hfin := ae_lt_top' hmeas.lintegral_prod_left' h'.ne
    filter_upwards [hfin, ae_restrict_mem measurableSet_Icc] with s hs hsI
    refine ⟨((hUm s hsI).mono hm).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hs.ne
  have hDF : ∫ ω, D ω * F ω ∂P = 0 := by
    have hprod : Integrable (fun p : Ω × ℝ => D p.1 * U p.2 p.1) μ :=
      (hD2.comp_fst _).integrable_mul hU2
    have e1 : ∫ ω, D ω * F ω ∂P = ∫ ω, (∫ s in Icc 0 t, D ω * U s ω) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [F]
      rw [integral_const_mul]
    rw [e1, integral_integral_swap (f := fun ω s => D ω * U s ω) hprod]
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have hFU : Integrable (fun ω => F ω * U s ω) P := hF2.integrable_mul hs
    have hKU : Integrable (fun ω => K ω * U s ω) P := hK2.integrable_mul hs
    have h := integral_mul_condExp_eq hm (hUm s hsI) hFU (hF2.integrable one_le_two)
    simp only [D, sub_mul]
    rw [integral_sub hFU hKU, h]
    simp [K]
  have hDD : ∫ ω, D ω ^ 2 ∂P = 0 := by
    have : ∫ ω, D ω ^ 2 ∂P = ∫ ω, D ω * F ω ∂P - ∫ ω, D ω * K ω ∂P := by
      have i1 : Integrable (fun ω => D ω * F ω) P := hD2.integrable_mul hF2
      have i2 : Integrable (fun ω => D ω * K ω) P := hD2.integrable_mul hK2
      rw [← integral_sub i1 i2]
      congr 1; funext ω; simp only [D]; ring
    rw [this, hDF, hDK, sub_zero]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (D ω))
    (hD2.integrable_sq)).1 hDD
  filter_upwards [h0] with ω hω
  have : D ω = 0 := by simpa using hω
  simp only [D] at this
  linarith

end MVFBSDE
