/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Bridges.AverageSnd
import LevyStochCalc.Brownian.RepresentationInitialSimple

/-!
# Martingale representation on `[0, T]`

For a finite-horizon setting `S` (a Brownian motion `W` on `[0, T]`, an initial σ-algebra `𝓕₀`
independent of it, and the augmentation of `𝓕₀ ⊔ σ(W_s : s ≤ t)` by the null sets), every
`ξ ∈ L²(𝓕_T; ℝ^m)` is `𝔼[ξ | 𝓕_0] + ∫_0^T Z dW` with `Z ∈ ℳ²(0, T)`, the Itô integral being
that of `IsMatItoIntegralAt`; and then `𝔼[ξ | 𝓕_t] - 𝔼[ξ | 𝓕_0] = ∫_0^t Z dW` at every
`t ∈ [0, T]`.

The proof reads the setting in its extension `Ω × Ω'` by an independent Brownian motion, a
Brownian motion on all times with initial σ-algebra `fst⁻¹ 𝓕₀`. On `[0, T]` the filtration of
LevyStochCalc's representation theorem with initial information is the augmented pullback of the
filtration of `S` (`augInitial_extend_eq`), so `ξ ∘ fst` is represented there by integrands `G`.
The integrand on `Ω` is `Z(s, ω) = ∫ G((ω, ω'), s) dP'(ω')`. Integrating out `ω'` keeps
adaptedness, and takes adapted step integrands converging to `G` to adapted step integrands on
`Ω` converging to `Z`, with elementary integrals the averages of the elementary integrals of the
extension; so the Itô integral of `Z` on `Ω` is the average of `∫ G dW`, which is
`ξ - 𝔼[ξ | 𝓕_0]`.

* `BrownianSettingOn.exists_row_representation`: the scalar form, coordinate by coordinate of
  `W`.
* `BrownianSettingOn.exists_representation`: `ξ = 𝔼[ξ | 𝓕_0] + ∫_0^T Z dW` with `Z ∈ ℳ²`.
* `BrownianSettingOn.exists_representation_on`: `𝔼[ξ | 𝓕_t] - 𝔼[ξ | 𝓕_0] = ∫_0^t Z dW` for every
  `t ∈ [0, T]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

/-- A process in `ℝ^ι` whose coordinates lie in `ℳ²` lies in `ℳ²`. -/
lemma inM2_toLp {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ m0}
    {T : ℝ} {ι : Type*} [Fintype ι] {U : ι → ℝ → Ω → ℝ} (h : ∀ q, InM2 P 𝓕 T (U q)) :
    InM2 P 𝓕 T fun s ω => (WithLp.toLp 2 fun q => U q s ω : EuclideanSpace ℝ ι) := by
  have hext : ∀ s ω, extendByZero T (fun s ω => (WithLp.toLp 2 fun q => U q s ω :
      EuclideanSpace ℝ ι)) s ω = WithLp.toLp 2 fun q => extendByZero T (U q) s ω := by
    intro s ω
    by_cases hs : s ∈ Set.Icc 0 T
    · simp [extendByZero, Set.indicator_of_mem hs]
    · simp only [extendByZero, Set.indicator_of_notMem hs]
      rfl
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hq : ∀ q, Measurable[𝓕 t] (U q t) := fun q => ((h q).adapted t ht).measurable
    letI : MeasurableSpace Ω := 𝓕 t
    exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ hq)).stronglyMeasurable
  · simp_rw [hext]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun q => (h q).measurable)
  · have hsq : ∀ s ω, ‖(WithLp.toLp 2 fun q => extendByZero T (U q) s ω :
        EuclideanSpace ℝ ι)‖ₑ ^ 2 = ∑ q, ‖extendByZero T (U q) s ω‖ₑ ^ 2 := by
      intro s ω
      rw [enorm_eq_nnnorm, EuclideanSpace.nnnorm_eq]
      simp only [enorm_eq_nnnorm]
      rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
      push_cast
      rfl
    have hc : ∀ ω, ∫⁻ s in Set.Icc 0 T, ‖(WithLp.toLp 2 fun q => U q s ω :
        EuclideanSpace ℝ ι)‖ₑ ^ 2 ∂volume = ∑ q, ∫⁻ s in Set.Icc 0 T,
          ‖extendByZero T (U q) s ω‖ₑ ^ 2 ∂volume := by
      intro ω
      rw [← lintegral_finsetSum' _ fun q _ => ?_]
      · refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        rw [← hsq, ← hext]
        simp [extendByZero, Set.indicator_of_mem hs]
      · exact (((h q).measurable.comp (measurable_const.prodMk measurable_id)).enorm.pow_const
          2).aemeasurable
    have hc' : ∀ q ω, ∫⁻ s in Set.Icc 0 T, ‖extendByZero T (U q) s ω‖ₑ ^ 2 ∂volume =
        ∫⁻ s in Set.Icc 0 T, ‖U q s ω‖ₑ ^ 2 ∂volume := fun q ω =>
      setLIntegral_congr_fun measurableSet_Icc fun s hs => by
        simp [extendByZero, Set.indicator_of_mem hs]
    simp_rw [hc, hc']
    rw [lintegral_finsetSum' _ fun q _ => ?_]
    · exact ENNReal.sum_lt_top.2 fun q _ => (h q).sq_integrable
    · have hm : Measurable fun p : Ω × ℝ => ‖extendByZero T (U q) p.2 p.1‖ₑ ^ 2 :=
        (h q).measurable.enorm.pow_const 2
      refine (hm.lintegral_prod_right' (ν := volume.restrict (Set.Icc 0 T))).aemeasurable.congr
        (ae_of_all _ fun ω => ?_)
      exact (hc' q ω)

/-- A coordinate of the conditional expectation of a random vector is the conditional expectation
of the coordinate. -/
lemma condExp_apply_ae {Ω : Type*} {m : MeasurableSpace Ω} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} [Fintype ι] {f : Ω → EuclideanSpace ℝ ι}
    (hf : Integrable f P) (a : ι) :
    (fun ω => P[f | m] ω a) =ᵐ[P] P[fun ω => f ω a | m] := by
  have hk := (EuclideanSpace.proj a : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_condExp_comm (m := m) hf
  filter_upwards [hk] with ω h1
  simp only [Function.comp_def] at h1
  exact h1

namespace Bridges

namespace BrownianSettingOn

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {d : ℕ} (S : BrownianSettingOn P T d)

section Extension

variable {Ω' : Type*} {m0' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  (hT : 0 < T) (B : MultidimBrownianMotion P' d)

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'
local notation "mΠ" => @Prod.instMeasurableSpace Ω Ω' m0 m0'

/-- The initial σ-algebra of the extension is independent of the whole natural filtration of its
motion. -/
lemma indep_extend_natural :
    Indep (S.extend hT.le B).initial
      (⨆ t, (S.extend hT.le B).motion.naturalFiltration t) (P.prod P') :=
  indep_of_indep_of_le_right (S.extend hT.le B).indep_initial
    (iSup_le fun t => (S.extend hT.le B).motion.naturalFiltration_le_iSup_sigmaBrownian t)

/-- On `[0, T]` the filtration of the representation theorem with initial information, for the
extension, is the augmented pullback of the raw filtration of `S`. -/
lemma augInitial_extend_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (S.extend hT.le B).motion.augInitialFiltration (S.extend hT.le B).initial
      (S.extend hT.le B).initial_le t =
      aug (MeasurableSpace.comap Prod.fst (S.rawFiltration t)) mΠ PP := by
  rw [MultidimBrownianMotion.augFiltration_initialFiltration_of_nonneg _ _ ht.1,
    ← S.extend_rawFiltration hT.le B ht]
  rfl

/-- The elementary integral of an averaged step integrand against `W` on `[0, T]` is the average
of the elementary integral in the extension. -/
lemma elemIntegral_avgSnd (i : Fin d) (G : SimplePredictable (Ω × Ω') T) (ω : Ω) :
    elemIntegral (S.W i) (G.avgSnd P') T ω =
      ∫ ω', simpleIntegral ((S.extend hT.le B).motion.W i) G T (ω, ω') ∂P' := by
  have hW : ∀ u ∈ Set.Icc 0 T, ∀ ω', ((S.extend hT.le B).motion.W i).W u (ω, ω') =
      S.W i u ω := by
    intro u hu ω'
    rw [S.extend_W hT.le B i hu]
  have hmem : ∀ j : Fin (G.N + 1), min (G.partition j) T ∈ Set.Icc 0 T := fun j =>
    ⟨le_min (G.partition_mem j).1 hT.le, min_le_right _ _⟩
  have hs : ∀ ω', simpleIntegral ((S.extend hT.le B).motion.W i) G T (ω, ω') =
      ∑ j : Fin G.N, G.ξ j (ω, ω') * (S.W i (min (G.partition j.succ) T) ω -
        S.W i (min (G.partition j.castSucc) T) ω) := by
    intro ω'
    unfold simpleIntegral
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW _ (hmem j.succ), hW _ (hmem j.castSucc)]
  simp_rw [hs]
  rw [integral_finsetSum _ fun j _ => (G.integrable_ξ_snd j ω).mul_const _]
  unfold elemIntegral
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  rfl

lemma integrable_simpleIntegral_snd (i : Fin d) (G : SimplePredictable (Ω × Ω') T) (ω : Ω) :
    Integrable (fun ω' => simpleIntegral ((S.extend hT.le B).motion.W i) G T (ω, ω')) P' := by
  have hW : ∀ u ∈ Set.Icc 0 T, ∀ ω', ((S.extend hT.le B).motion.W i).W u (ω, ω') =
      S.W i u ω := by
    intro u hu ω'
    rw [S.extend_W hT.le B i hu]
  have hmem : ∀ j : Fin (G.N + 1), min (G.partition j) T ∈ Set.Icc 0 T := fun j =>
    ⟨le_min (G.partition_mem j).1 hT.le, min_le_right _ _⟩
  have hs : (fun ω' => simpleIntegral ((S.extend hT.le B).motion.W i) G T (ω, ω')) =
      fun ω' => ∑ j : Fin G.N, G.ξ j (ω, ω') * (S.W i (min (G.partition j.succ) T) ω -
        S.W i (min (G.partition j.castSucc) T) ω) := by
    funext ω'
    unfold simpleIntegral
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW _ (hmem j.succ), hW _ (hmem j.castSucc)]
  rw [hs]
  exact integrable_finsetSum _ fun j _ => (G.integrable_ξ_snd j ω).mul_const _

end Extension

/-- **The scalar martingale representation on `[0, T]`.** For `ξ ∈ L²(𝓕_T)` there are
`z^1, …, z^d ∈ ℳ²(0, T)` such that, for any Itô integrals `J^i = ∫_0^T z^i dW^i`
(`IsItoIntegralAt`), `∑_i J^i = ξ - 𝔼[ξ | 𝓕_0]` almost surely. -/
theorem exists_row_representation (hT : 0 < T) {ξ : Ω → ℝ}
    (hξ : MemL2At P (S.filtration T) ξ) :
    ∃ z : Fin d → ℝ → Ω → ℝ, (∀ i, InM2 P S.filtration T (z i)) ∧
      ∀ Jz : Fin d → Ω → ℝ,
        (∀ i, IsItoIntegralAt P S.filtration T (S.W i)
          (fun ω s => extendByZero T (z i) s ω) T (Jz i)) →
        (fun ω => ∑ i, Jz i ω) =ᵐ[P] fun ω => ξ ω - P[ξ | S.filtration 0] ω := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  set E := S.extend hT.le B with hE
  have h𝒢₀ := E.initial_le
  have hind := S.indep_extend_natural hT B
  set ℱ := E.motion.augInitialFiltration E.initial h𝒢₀ with hℱ
  have hℱt : ∀ t ∈ Set.Icc 0 T, ℱ t =
      aug (MeasurableSpace.comap Prod.fst (S.rawFiltration t)) _ (P.prod P') :=
    fun t ht => S.augInitial_extend_eq hT B ht
  have hcoord := E.motion.isBrownianFiltration_augInitial h𝒢₀ hind
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hξ2 : MemLp (fun p : Ω × Ω' => ξ p.1) 2 (P.prod P') := hξ.2.comp_fst P'
  have hξm : AEStronglyMeasurable[ℱ T] (fun p : Ω × Ω' => ξ p.1) (P.prod P') := by
    rw [hℱt T hTI]
    exact (stronglyMeasurable_comp_fst (m := S.rawFiltration T) hξ.1).aestronglyMeasurable
  obtain ⟨G, hG⟩ := E.motion.exists_vectorIntegral_augInitial h𝒢₀ hind hT hξ2 hξm
  set ν := volume.restrict (Set.Icc (0 : ℝ) T) with hν
  set z : Fin d → ℝ → Ω → ℝ := fun i s ω => ∫ ω', (G i).toFun (ω, ω') s ∂P' with hz
  -- `z^i ∈ ℳ²`
  have hzm : ∀ i, Measurable fun p : Ω × ℝ => z i p.2 p.1 := by
    intro i
    have h : Measurable fun q : (Ω × ℝ) × Ω' => (G i).toFun (q.1.1, q.2) q.1.2 :=
      (G i).measurable_uncurry.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hzM2 : ∀ i, InM2 P S.filtration T (z i) := by
    intro i
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · have h1 : StronglyMeasurable[ℱ t] fun p => (G i).toFun p t :=
        (G i).progressive.stronglyMeasurable_eval t
      rw [hℱt t ht] at h1
      exact stronglyMeasurable_integral_snd_aug (P' := P') h1
    · have he : (fun p : Ω × ℝ => extendByZero T (z i) p.2 p.1) =
          (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T).indicator fun p => z i p.2 p.1 := by
        funext p
        by_cases hp : p.2 ∈ Set.Icc 0 T
        · simp [extendByZero, Set.indicator_of_mem hp, Set.indicator_of_mem
            (show p ∈ Prod.snd ⁻¹' Set.Icc (0 : ℝ) T from hp)]
        · simp [extendByZero, Set.indicator_of_notMem hp, Set.indicator_of_notMem
            (show p ∉ Prod.snd ⁻¹' Set.Icc (0 : ℝ) T from hp)]
      rw [he]
      exact (hzm i).indicator (measurable_snd measurableSet_Icc)
    · have hle : ∀ ω s, (‖z i s ω‖ₑ) ^ 2 ≤ ∫⁻ ω', (‖(G i).toFun (ω, ω') s‖₊ : ℝ≥0∞) ^ 2 ∂P' :=
        fun ω s => by
          rw [enorm_eq_nnnorm]
          exact enorm_integral_sq_le _
      refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => hle ω s) ?_
      have hm : Measurable (Function.uncurry fun p s => (‖(G i).toFun p s‖₊ : ℝ≥0∞) ^ 2) :=
        (measurable_coe_nnreal_ennreal.comp (measurable_nnnorm.comp
          (G i).measurable_uncurry)).pow_const 2
      rw [← lintegral_prod_swap_snd (ν := ν) hm]
      exact lt_top_iff_ne_top.2 (G i).energy_ne_top
  refine ⟨z, hzM2, fun Jz hJz => ?_⟩
  -- approximating step integrands, averaged over `Ω'`
  choose Hn hadapt henergy hconv using fun i =>
    HorizonIntegrand.exists_simple_tendsto (E.motion.W i) (hcoord i) hT (G i)
  set K : Fin d → ℕ → SimplePredictable Ω T := fun i n => (Hn i n).avgSnd P' with hK
  have hKa : ∀ i n (j : Fin (K i n).N),
      StronglyMeasurable[S.filtration ((K i n).partition j.castSucc)] ((K i n).ξ j) := by
    intro i n j
    have h1 := hadapt i n j
    rw [hℱt _ ((Hn i n).partition_mem _)] at h1
    exact stronglyMeasurable_integral_snd_aug (P' := P') h1
  have hsec : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ s ∂ν, Integrable (fun ω' => (G i).toFun (ω, ω') s) P' :=
    fun i => ae_ae_integrable_snd (G i).measurable_uncurry (G i).energy_ne_top
  have hKl : ∀ i, Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Icc 0 T,
      (‖(K i n).eval s ω - extendByZero T (z i) s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P) atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (henergy i)
      (fun _ => bot_le) fun n => ?_
    have hm : Measurable (Function.uncurry fun p s =>
        (‖(G i).toFun p s - (Hn i n).eval s p‖₊ : ℝ≥0∞) ^ 2) :=
      (measurable_coe_nnreal_ennreal.comp (measurable_nnnorm.comp
        ((G i).measurable_uncurry.sub (Hn i n).measurable_uncurry_eval))).pow_const 2
    change _ ≤ ∫⁻ p, ∫⁻ s, (‖(G i).toFun p s - (Hn i n).eval s p‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂(P.prod P')
    rw [lintegral_prod_swap_snd hm]
    refine lintegral_mono_ae ?_
    filter_upwards [hsec i] with ω hω
    refine lintegral_mono_ae ?_
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have heq : (K i n).eval s ω - extendByZero T (z i) s ω =
        ∫ ω', ((Hn i n).eval s (ω, ω') - (G i).toFun (ω, ω') s) ∂P' := by
      rw [integral_sub ((Hn i n).integrable_eval_snd s ω) hs, SimplePredictable.avgSnd_eval]
      simp [extendByZero, Set.indicator_of_mem hsI, hz]
    rw [heq]
    refine (enorm_integral_sq_le _).trans_eq ?_
    refine lintegral_congr fun ω' => ?_
    rw [← nnnorm_neg, neg_sub]
  -- the averaged elementary integrals converge to `J^i` and to the average of `∫ G^i dW^i`
  set A : Fin d → Ω → ℝ := fun i ω => ∫ ω', (G i).integral (E.motion.W i) (hcoord i) (ω, ω') ∂P'
    with hA
  have hAm : ∀ i, AEStronglyMeasurable (A i) P := fun i =>
    (HorizonIntegrand.memLp (E.motion.W i) (hcoord i) (G i)).1.integral_prod_right'
  have hIsec : ∀ i, ∀ᵐ ω ∂P, Integrable
      (fun ω' => (G i).integral (E.motion.W i) (hcoord i) (ω, ω')) P' := fun i =>
    ((HorizonIntegrand.memLp (E.motion.W i) (hcoord i) (G i)).integrable one_le_two).prod_right_ae
  have hJA : ∀ i, Jz i =ᵐ[P] A i := by
    intro i
    have hu : ∀ n, AEStronglyMeasurable (fun ω => elemIntegral (S.W i) (K i n) T ω) P := by
      intro n
      refine Measurable.aestronglyMeasurable ?_
      refine Finset.measurable_sum _ fun j _ => ?_
      have h1 := (K i n).partition_mem j.succ
      have h2 := (K i n).partition_mem j.castSucc
      exact ((K i n).ξ_measurable j).mul (((S.isBrownian i).measurable _ ⟨le_min h1.1 hT.le,
        min_le_right _ _⟩).sub ((S.isBrownian i).measurable _ ⟨le_min h2.1 hT.le,
        min_le_right _ _⟩))
    have h1 : Tendsto (fun n => ∫⁻ ω, ‖elemIntegral (S.W i) (K i n) T ω - Jz i ω‖ₑ ^ 2 ∂P)
        atTop (𝓝 0) := by
      have := (hJz i).2 (K i) (hKa i) (hKl i)
      simpa only [enorm_eq_nnnorm] using this
    have h2 : Tendsto (fun n => ∫⁻ ω, ‖elemIntegral (S.W i) (K i n) T ω - A i ω‖ₑ ^ 2 ∂P)
        atTop (𝓝 0) := by
      have hc := hconv i
      have hsq : Tendsto (fun n => eLpNorm (fun p => simpleIntegral (E.motion.W i) (Hn i n) T p
          - (G i).integral (E.motion.W i) (hcoord i) p) 2 (P.prod P') ^ 2) atTop (𝓝 0) := by
        have := ((ENNReal.continuous_pow 2).tendsto 0).comp hc
        rw [show ((0 : ℝ≥0∞)) ^ 2 = 0 by norm_num] at this
        exact this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
        (fun _ => bot_le) fun n => ?_
      rw [eLpNorm_sq_eq_lintegral]
      have hFm : AEMeasurable (fun p : Ω × Ω' => simpleIntegral (E.motion.W i) (Hn i n) T p
          - (G i).integral (E.motion.W i) (hcoord i) p) (P.prod P') := by
        refine (Measurable.aemeasurable ?_).sub
          (HorizonIntegrand.memLp (E.motion.W i) (hcoord i) (G i)).1.aemeasurable
        refine Finset.measurable_sum _ fun j _ => ?_
        exact ((Hn i n).ξ_measurable j).mul
          (((E.motion.W i).measurable_eval _).sub ((E.motion.W i).measurable_eval _))
      refine le_trans (le_of_eq ?_) (lintegral_sq_integral_snd_le hFm)
      refine lintegral_congr_ae ?_
      filter_upwards [hIsec i] with ω hω
      rw [enorm_eq_nnnorm, integral_sub (S.integrable_simpleIntegral_snd hT B i _ ω) hω,
        ← S.elemIntegral_avgSnd hT B i]
    exact ae_eq_of_lintegral_sq_tendsto hu (hJz i).1 (hAm i) h1 h2
  -- the sum of the averages is the average of the vector integral
  have hsum : (fun ω => ∑ i, A i ω) =ᵐ[P]
      fun ω => ∫ ω', MultidimBrownianMotion.vectorIntegral E.motion hcoord G (ω, ω') ∂P' := by
    filter_upwards [ae_all_iff.2 hIsec] with ω hω
    simp only [hA, MultidimBrownianMotion.vectorIntegral]
    rw [integral_finsetSum _ fun i _ => hω i]
  have hvec : (fun p => MultidimBrownianMotion.vectorIntegral E.motion hcoord G p) =ᵐ[P.prod P']
      fun p => ξ p.1 - P[ξ | S.filtration 0] p.1 := by
    have hc := condExp_comp_fst (P' := P') (S.rawFiltration.le 0) hξ.2.1
    rw [← hℱt 0 ⟨le_rfl, hT.le⟩] at hc
    filter_upwards [hG, hc] with p hp hcp
    rw [S.filtration_apply, ← hcp]
    linarith
  filter_upwards [ae_all_iff.2 hJA, hsum, ae_integral_snd_eq_of_ae_eq_comp_fst (P' := P')
    (f := fun ω => ξ ω - P[ξ | S.filtration 0] ω) hvec]
    with ω h1 h2 h3
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, h3]

/-- **Martingale representation on `[0, T]`.** For `ξ ∈ L²(𝓕_T; ℝ^m)` there are `Z ∈ ℳ²(0, T)`
and `J = ∫_0^T Z dW` (`IsMatItoIntegralAt`) with `ξ = 𝔼[ξ | 𝓕_0] + J` almost surely. -/
theorem exists_representation (hT : 0 < T) {m : ℕ} {ξ : Ω → Vec m}
    (hξ : MemL2At P (S.filtration T) ξ) :
    ∃ Z : ℝ → Ω → Mat m d, InM2 P S.filtration T Z ∧ ∃ J : Ω → Vec m,
      IsMatItoIntegralAt P S.filtration T S.W Z T J ∧
        ξ =ᵐ[P] fun ω => P[ξ | S.filtration 0] ω + J ω := by
  have hξa : ∀ a : Fin m, MemL2At P (S.filtration T) fun ω => ξ ω a := fun a =>
    ⟨(PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) a).comp_stronglyMeasurable hξ.1,
      (EuclideanSpace.proj a : Vec m →L[ℝ] ℝ).comp_memLp' hξ.2⟩
  choose z hz hrep using fun a => S.exists_row_representation hT (hξa a)
  set Z : ℝ → Ω → Mat m d := fun s ω => WithLp.toLp 2 fun q => z q.1 q.2 s ω with hZ
  have hZM2 : InM2 P S.filtration T Z := inM2_toLp fun q => hz q.1 q.2
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨J, hJ⟩ := S.exists_isMatItoIntegralAt hT hZM2 hTI
  refine ⟨Z, hZM2, J, hJ, ?_⟩
  obtain ⟨Jaj, hJaj, hJe⟩ := hJ
  have hentry : ∀ a i, (fun ω s => extendByZero T Z s ω (a, i)) =
      fun ω s => extendByZero T (z a i) s ω := by
    intro a i
    funext ω s
    by_cases hs : s ∈ Set.Icc 0 T
    · simp [extendByZero, Set.indicator_of_mem hs, hZ]
    · simp [extendByZero, Set.indicator_of_notMem hs]
  have hrow : ∀ a, (fun ω => ∑ i, Jaj a i ω) =ᵐ[P]
      fun ω => ξ ω a - P[fun ω => ξ ω a | S.filtration 0] ω := fun a =>
    hrep a (Jaj a) fun i => hentry a i ▸ hJaj a i
  have hcomp := fun a => condExp_apply_ae (m := S.filtration 0)
    (hξ.2.integrable one_le_two) a
  filter_upwards [hJe, ae_all_iff.2 hrow, ae_all_iff.2 hcomp] with ω h1 h2 h3
  ext a
  rw [PiLp.add_apply, h1, h3 a]
  change ξ ω a = _ + ∑ i, Jaj a i ω
  rw [h2 a]
  ring

/-- **Martingale representation on `[0, T]`, as a family.** For `ξ ∈ L²(𝓕_T; ℝ^m)` there is
`Z ∈ ℳ²(0, T)` with `𝔼[ξ | 𝓕_t] - 𝔼[ξ | 𝓕_0] = ∫_0^t Z dW` (`IsMatItoIntegralAt`) for every
`t ∈ [0, T]`. -/
theorem exists_representation_on (hT : 0 < T) {m : ℕ} {ξ : Ω → Vec m}
    (hξ : MemL2At P (S.filtration T) ξ) :
    ∃ Z : ℝ → Ω → Mat m d, InM2 P S.filtration T Z ∧ ∀ t ∈ Set.Icc 0 T,
      IsMatItoIntegralAt P S.filtration T S.W Z t
        (fun ω => P[ξ | S.filtration t] ω - P[ξ | S.filtration 0] ω) := by
  obtain ⟨Z, hZ, J, hJ, hξJ⟩ := S.exists_representation hT hξ
  obtain ⟨K, -, hK⟩ := S.exists_inM2_isMatItoIntegralAt hT hZ
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hKT : K T =ᵐ[P] fun ω => ξ ω - P[ξ | S.filtration 0] ω := by
    filter_upwards [S.isMatItoIntegralAt_unique hT hZ hTI (hK T hTI) hJ, hξJ] with ω h1 h2
    rw [h1, h2]
    abel
  refine ⟨Z, hZ, fun t ht => isMatItoIntegralAt_congr_ae (hK t ht) ?_⟩
  have hξi : Integrable ξ P := hξ.2.integrable one_le_two
  have hc0 : StronglyMeasurable[S.filtration t] (P[ξ | S.filtration 0]) :=
    stronglyMeasurable_condExp.mono (S.filtration.mono ht.1)
  have h1 := S.condExp_eq_of_isMatItoIntegralAt' hT hZ hK ht
  have h2 : P[K T | S.filtration t] =ᵐ[P]
      P[fun ω => ξ ω - P[ξ | S.filtration 0] ω | S.filtration t] := condExp_congr_ae hKT
  have h3 := condExp_sub hξi (integrable_condExp (m := S.filtration 0) (f := ξ))
    (S.filtration t)
  have h4 : P[P[ξ | S.filtration 0] | S.filtration t] = P[ξ | S.filtration 0] :=
    condExp_of_stronglyMeasurable (S.filtration.le t) hc0 integrable_condExp
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  rw [← e1, e2]
  change _ = (P[ξ - P[ξ | S.filtration 0] | S.filtration t]) ω
  rw [e3, Pi.sub_apply, h4]

end BrownianSettingOn

end Bridges

end MVFBSDE
