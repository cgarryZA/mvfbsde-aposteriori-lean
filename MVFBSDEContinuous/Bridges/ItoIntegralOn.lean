/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.EnergyBridge
import MVFBSDEContinuous.Bridges.ProgressiveClosure

/-!
# The Itô integral on `[0, T]` exists

For a finite-horizon setting `S` and an integrand `H ∈ ℳ²(0, T)` with values in `ℝ^{k×d}`, the
Itô integral of `IsMatItoIntegralAt` exists at every `t ∈ [0, T]`, and the family
`t ↦ ∫_0^t H dW` has a version in `ℳ²(0, T)`.

The integral is built in the extension `Ω × Ω'` of the space by an independent Brownian motion,
where LevyStochCalc's `L²` integral `I` of `H` read on the first factor exists, and is brought
back to `Ω` by integrating out the second factor: `J(ω) = ∫ I(ω, ω') dP'(ω')`. Integrating out
the second factor does not increase `L²` norms (`lintegral_sq_integral_snd_le`), and an
elementary integral against `W` on `[0, T]` is a function of the first factor, so the elementary
integrals of every adapted step sequence converging to `H` converge to `J`.

* `enorm_integral_sq_le`: `|∫ g dP'|² ≤ ∫ |g|² dP'` for a probability measure `P'`.
* `lintegral_sq_integral_snd_le`: `𝔼_P |∫ F(·, ω') dP'(ω')|² ≤ 𝔼_{P ⊗ P'} |F|²`.
* `BrownianSettingOn.exists_isItoIntegralAt`, `BrownianSettingOn.exists_isMatItoIntegralAt`:
  existence at one time.
* `isMatItoIntegralAt_congr_ae`: the integral may be changed on a null set.
* `BrownianSettingOn.exists_inM2_isMatItoIntegralAt`: a family of integrals in `ℳ²`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

section Average

variable {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Jensen's inequality for the square: `|∫ g dP'|² ≤ ∫ |g|² dP'` for a probability measure. -/
lemma enorm_integral_sq_le (g : Ω' → ℝ) :
    (‖∫ x, g x ∂P'‖₊ : ℝ≥0∞) ^ 2 ≤ ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ 2 ∂P' := by
  by_cases hg : AEStronglyMeasurable g P'
  · calc (‖∫ x, g x ∂P'‖₊ : ℝ≥0∞) ^ 2 ≤ eLpNorm g 1 P' ^ 2 := by
          gcongr
          rw [eLpNorm_one_eq_lintegral_enorm]
          exact enorm_integral_le_lintegral_enorm g
      _ ≤ eLpNorm g 2 P' ^ 2 := by
          gcongr
          exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hg
      _ = ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ 2 ∂P' := eLpNorm_sq_eq_lintegral P' g
  · rw [integral_undef fun h => hg h.1]
    simp

/-- Integrating out the second factor does not increase the `L²` norm:
`𝔼_P |∫ F(·, ω') dP'(ω')|² ≤ 𝔼_{P ⊗ P'} |F|²`. -/
lemma lintegral_sq_integral_snd_le {F : Ω × Ω' → ℝ} (hF : AEMeasurable F (P.prod P')) :
    ∫⁻ ω, (‖∫ ω', F (ω, ω') ∂P'‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ ∫⁻ p, (‖F p‖₊ : ℝ≥0∞) ^ 2 ∂(P.prod P') := by
  have hm : AEMeasurable (fun p => (‖F p‖₊ : ℝ≥0∞) ^ 2) (P.prod P') :=
    (measurable_coe_nnreal_ennreal.comp_aemeasurable
      (measurable_nnnorm.comp_aemeasurable hF)).pow_const 2
  rw [lintegral_prod (fun p => (‖F p‖₊ : ℝ≥0∞) ^ 2) hm]
  exact lintegral_mono fun ω => enorm_integral_sq_le _

end Average

namespace Bridges

namespace BrownianSettingOn

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d)

lemma elemIntegral_zero {T₀ : ℝ} (w : ℝ → Ω → ℝ) (G : SimplePredictable Ω T₀) (ω : Ω) :
    elemIntegral w G 0 ω = 0 := by
  simp only [elemIntegral]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [min_eq_right (G.partition_mem _).1, min_eq_right (G.partition_mem _).1]
  simp

/-- **The scalar Itô integral on `[0, T]` exists.** For an integrand `V` of the Itô integral on
`[0, T]` with values in `ℝ^{k×d}`, an entry `(a, j)` and `t ∈ [0, T]`, the entry
`V^{aj}` (extended by zero) has an Itô integral against `W^j` at `t` (`IsItoIntegralAt`). -/
theorem exists_isItoIntegralAt (hT : 0 < T) {k : ℕ} {V : ℝ → Ω → Mat k d}
    (hV : IsItoIntegrand P S.filtration T V) (a : Fin k) (j : Fin d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ∃ J : Ω → ℝ, IsItoIntegralAt P S.filtration T (S.W j)
      (fun ω s => extendByZero T V s ω (a, j)) t J := by
  rcases ht.1.lt_or_eq with htp | ht0
  · obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
    set E := S.extend hT.le B with hE
    have hW := S.isItoIntegrand_extend hT.le B hV
    set I := stochasticIntegralBrownian (E.motion.W j) E.filtration (E.isBrownianFiltration j)
      (fun p s => extendByZero T V s (p : Ω × Ω').1 (a, j)) (hW.measurable_entry a j)
      (hW.progressive_entry a j) (hW.lintegral_entry_lt_top a j) t with hI
    have hIs : StronglyMeasurable I :=
      (stochasticIntegralBrownian_stronglyAdapted (E.motion.W j) E.filtration
        (E.isBrownianFiltration j) _ (hW.measurable_entry a j) (hW.progressive_entry a j)
        (hW.lintegral_entry_lt_top a j) t).mono (E.filtration.le t)
    have hImem : MemLp I 2 (P.prod P') :=
      stochasticIntegralBrownian_memLp (E.motion.W j) E.filtration (E.isBrownianFiltration j) _
        (hW.measurable_entry a j) (hW.progressive_entry a j) (hW.lintegral_entry_lt_top a j) t
    have hsec : ∀ᵐ ω ∂P, Integrable (fun ω' => I (ω, ω')) P' :=
      (hImem.integrable one_le_two).prod_right_ae
    refine ⟨fun ω => ∫ ω', I (ω, ω') ∂P', hIs.integral_prod_right'.aestronglyMeasurable,
      fun G hGa hGl => ?_⟩
    have hGa' : ∀ n i, StronglyMeasurable[E.filtration (((G n).compFst Ω').partition
        (Fin.castSucc i))] (((G n).compFst Ω').ξ i) := fun n i =>
      S.stronglyMeasurable_extend hT.le B ((G n).partition_mem _) (hGa n i)
    have hle : ∀ n, ∫⁻ ω, (‖elemIntegral (S.W j) (G n) t ω - ∫ ω', I (ω, ω') ∂P'‖₊ : ℝ≥0∞) ^ 2
        ∂P ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 t,
          (‖(G n).eval s ω - extendByZero T V s ω (a, j)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
      intro n
      have hFm : AEMeasurable (fun p : Ω × Ω' =>
          simpleIntegral (E.motion.W j) ((G n).compFst Ω') t p - I p) (P.prod P') := by
        refine (Measurable.aemeasurable ?_).sub hIs.measurable.aemeasurable
        refine Finset.measurable_sum _ fun i _ => ?_
        exact (((G n).compFst Ω').ξ_measurable i).mul
          (((E.motion.W j).measurable_eval _).sub ((E.motion.W j).measurable_eval _))
      have hiso := isometry_simple_sub_stochasticIntegralBrownian (E.motion.W j) E.filtration
        (E.isBrownianFiltration j) ((G n).compFst Ω') (hGa' n)
        (fun p s => extendByZero T V s (p : Ω × Ω').1 (a, j)) (hW.measurable_entry a j)
        (hW.progressive_entry a j) (hW.lintegral_entry_lt_top a j) htp
      have hcongr : ∀ᵐ ω ∂P, (‖elemIntegral (S.W j) (G n) t ω - ∫ ω', I (ω, ω') ∂P'‖₊ : ℝ≥0∞) ^ 2
          = (‖∫ ω', (simpleIntegral (E.motion.W j) ((G n).compFst Ω') t (ω, ω') - I (ω, ω'))
            ∂P'‖₊ : ℝ≥0∞) ^ 2 := by
        filter_upwards [hsec] with ω hω
        have he : ∀ ω', simpleIntegral (E.motion.W j) ((G n).compFst Ω') t (ω, ω') =
            elemIntegral (S.W j) (G n) t ω := fun ω' =>
          S.simpleIntegral_compFst hT B j (G n) ht (ω, ω')
        simp_rw [he]
        rw [integral_sub (integrable_const _) hω, integral_const]
        simp
      rw [lintegral_congr_ae hcongr]
      refine (lintegral_sq_integral_snd_le hFm).trans_eq ?_
      rw [hiso]
      exact lintegral_comp_fst (P' := P') (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) t,
        (‖(G n).eval s ω - extendByZero T V s ω (a, j)‖₊ : ℝ≥0∞) ^ 2 ∂volume)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGl
      (fun _ => bot_le) hle
  · subst ht0
    refine ⟨fun _ => 0, aestronglyMeasurable_const, fun G _ _ => ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    simp [elemIntegral_zero]

/-- **The Itô integral on `[0, T]` exists at one time.** For an integrand `V` of the Itô
integral on `[0, T]` and `t ∈ [0, T]` there is `J` with `J = ∫_0^t V dW` (`IsMatItoIntegralAt`). -/
theorem exists_isMatItoIntegralAt_of_isItoIntegrand (hT : 0 < T) {k : ℕ}
    {V : ℝ → Ω → Mat k d} (hV : IsItoIntegrand P S.filtration T V) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : ∃ J : Ω → Vec k, IsMatItoIntegralAt P S.filtration T S.W V t J := by
  choose Jaj hJaj using fun a j => S.exists_isItoIntegralAt hT hV a j ht
  exact ⟨fun ω => WithLp.toLp 2 fun a => ∑ j, Jaj a j ω, Jaj, hJaj, ae_of_all _ fun _ => rfl⟩

/-- **The Itô integral on `[0, T]` of an `ℳ²` integrand exists at one time.** -/
theorem exists_isMatItoIntegralAt (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∃ J : Ω → Vec k, IsMatItoIntegralAt P S.filtration T S.W H t J := by
  obtain ⟨V, hV, hVH⟩ := hH.exists_isItoIntegrand_ae_eq
  obtain ⟨J, hJ⟩ := S.exists_isMatItoIntegralAt_of_isItoIntegrand hT hV ht
  exact ⟨J, isMatItoIntegralAt_congr ht (hVH.mono fun _ h => h.mono fun _ hs => hs.symm) hJ⟩

end BrownianSettingOn

end Bridges

/-- The Itô integral of `IsMatItoIntegralAt` may be changed on a null set. -/
lemma isMatItoIntegralAt_congr_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ m0} {T : ℝ} {k d : ℕ} {W : Fin d → ℝ → Ω → ℝ} {H : ℝ → Ω → Mat k d}
    {t : ℝ} {J J' : Ω → Vec k} (hJ : IsMatItoIntegralAt P 𝓕 T W H t J) (h : J' =ᵐ[P] J) :
    IsMatItoIntegralAt P 𝓕 T W H t J' := by
  obtain ⟨Jaj, hJaj, hJe⟩ := hJ
  exact ⟨Jaj, hJaj, h.trans hJe⟩

namespace Bridges

namespace BrownianSettingOn

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d)

/-- The Itô integral at `t ∈ [0, T]` of an `ℳ²` integrand is the conditional expectation given
`S.filtration t` of the integral at `T`. -/
lemma condExp_eq_of_isMatItoIntegralAt' (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) {J : ℝ → Ω → Vec k}
    (hJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : P[J T | S.filtration t] =ᵐ[P] J t := by
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  refine condExp_euclidean_ae_eq ((S.memLp_of_isMatItoIntegralAt hT hH hTI (hJ T hTI)).integrable
    one_le_two) fun a => ?_
  exact (S.ae_eq_condExp_of_isMatItoIntegralAt hT hH hJ a ht).symm

/-- **The Itô integral on `[0, T]` as a process in `ℳ²`.** For `H ∈ ℳ²(0, T)` there is
`J ∈ ℳ²(0, T)`, adapted and right-continuous on `[0, T]`, with `J_t = ∫_0^t H dW` for every
`t ∈ [0, T]`. -/
theorem exists_inM2_isMatItoIntegralAt (hT : 0 < T) {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : InM2 P S.filtration T H) :
    ∃ J : ℝ → Ω → Vec k, InM2 P S.filtration T J ∧
      ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (J t) := by
  classical
  have hex : ∀ t, ∃ J : Ω → Vec k, t ∈ Set.Icc 0 T →
      IsMatItoIntegralAt P S.filtration T S.W H t J := fun t => by
    by_cases ht : t ∈ Set.Icc 0 T
    · obtain ⟨J, hJ⟩ := S.exists_isMatItoIntegralAt hT hH ht
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose J₀ hJ₀ using hex
  obtain ⟨R, hRad, hRrc, hRae⟩ := S.exists_rightCont_of_isMatItoIntegralAt hT hH hJ₀
  have hRJ : ∀ t ∈ Set.Icc 0 T, IsMatItoIntegralAt P S.filtration T S.W H t (R t) :=
    fun t ht => isMatItoIntegralAt_congr_ae (hJ₀ t ht) (hRae t ht)
  have hprog : ProgressiveOn S.filtration T R :=
    progressiveOn_of_rightContinuous hRad fun ω t ht => hRrc ω t ht.1
  have hmeas : Measurable fun p : Ω × ℝ => extendByZero T R p.2 p.1 :=
    hprog.measurable_extendByZero hT.le
  refine ⟨R, ⟨hRad, hmeas, ?_⟩, hRJ⟩
  -- the square integrability: `𝔼|R_t|² ≤ 𝔼|R_T|²` on `[0, T]`
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hRT := S.memLp_of_isMatItoIntegralAt hT hH hTI (hRJ T hTI)
  have hbound : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖R t ω‖ₑ ^ 2 ∂P ≤ eLpNorm (R T) 2 P ^ 2 := by
    intro t ht
    have hc := S.condExp_eq_of_isMatItoIntegralAt' hT hH hRJ ht
    have h1 : eLpNorm (R t) 2 P ≤ eLpNorm (R T) 2 P := by
      rw [← eLpNorm_congr_ae hc]
      exact eLpNorm_condExp_le_eLpNorm _ one_le_two
    have h2 : ∫⁻ ω, ‖R t ω‖ₑ ^ 2 ∂P = eLpNorm (R t) 2 P ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [h2]
    gcongr
  have hjm : AEMeasurable (Function.uncurry fun ω s => ‖R s ω‖ₑ ^ 2)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
    have h := (hmeas.enorm.pow_const 2).aemeasurable (μ := P.prod
      (volume.restrict (Set.Icc (0 : ℝ) T)))
    refine h.congr ?_
    have hmem : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), p.2 ∈ Set.Icc 0 T := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)]
      exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem] with p hp
    simp [Function.uncurry, extendByZero, Set.indicator_of_mem hp]
  rw [lintegral_lintegral_swap hjm]
  calc ∫⁻ s in Set.Icc 0 T, ∫⁻ ω, ‖R s ω‖ₑ ^ 2 ∂P ∂volume
      ≤ ∫⁻ _ in Set.Icc 0 T, eLpNorm (R T) 2 P ^ 2 ∂volume :=
        setLIntegral_mono measurable_const fun s hs => hbound s hs
    _ < ∞ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hRT.eLpNorm_lt_top) ENNReal.ofReal_lt_top

end BrownianSettingOn

end Bridges

end MVFBSDE
