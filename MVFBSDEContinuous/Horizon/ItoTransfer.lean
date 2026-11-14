/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.Solution
import LevyStochCalc.Brownian.ItoAlgebraProduct
import LevyStochCalc.Brownian.ItoDriverLinear
import MVFBSDEContinuous.TimeError.Solution

/-!
# The Itô integral on `[0, T]` is the Itô integral of the extension

For a finite-horizon setting `S` and its extension `S.extend hT B`, an integrand `h` on `Ω`
read on the first factor has, at every `t ∈ [0, T]`, the Itô integral of `IsItoIntegralAt` on `Ω`
read on the first factor as its Itô integral in the extension (`ito_extend`,
`itoIntegral_extend`). The proof approximates `h` by adapted step integrands on `Ω`: their
elementary integrals against `W` are those of the extension (`W` and the extended motion agree on
`[0, T]`), they converge to the integral on `Ω` by definition, and to the integral of the
extension by the isometry of the elementary integral against the `L²` integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Brownian.Multidim
open LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

variable {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {d : ℕ}

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'

/-- A step integrand on `Ω`, read on the first factor of `Ω × Ω'`. -/
def _root_.LevyStochCalc.Brownian.Ito.SimplePredictable.compFst {T₀ : ℝ}
    (G : SimplePredictable Ω T₀) (Ω' : Type*)
    [MeasurableSpace Ω'] : SimplePredictable (Ω × Ω') T₀ where
  N := G.N
  partition := G.partition
  partition_zero := G.partition_zero
  partition_le_T := G.partition_le_T
  partition_strictMono := G.partition_strictMono
  ξ i p := G.ξ i p.1
  ξ_bounded i := let ⟨M, hM⟩ := G.ξ_bounded i; ⟨M, fun p => hM p.1⟩
  ξ_measurable i := (G.ξ_measurable i).comp measurable_fst

lemma _root_.LevyStochCalc.Brownian.Ito.SimplePredictable.partition_mem {T₀ : ℝ}
    (G : SimplePredictable Ω T₀) (i : Fin (G.N + 1)) :
    G.partition i ∈ Set.Icc 0 T₀ := by
  refine ⟨?_, ?_⟩
  · rw [← G.partition_zero]; exact G.partition_strictMono.monotone (Fin.zero_le i)
  · exact (G.partition_strictMono.monotone (Fin.le_last i)).trans G.partition_le_T

lemma tendsto_inv_add_one : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp [Nat.cast_add_one]

lemma tendsto_eLpNorm_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (h : Tendsto (fun n => ∫⁻ x, (‖f n x‖₊ : ℝ≥0∞) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have heq : ∀ n, eLpNorm (f n) 2 μ = (∫⁻ x, (‖f n x‖₊ : ℝ≥0∞) ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    intro n
    rw [← eLpNorm_two_rpow_eq_lintegral_sq, ENNReal.rpow_rpow_inv two_ne_zero]
  simp_rw [heq]
  have := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this.comp h

namespace Bridges

namespace BrownianSettingOn

variable {T : ℝ} (S : BrownianSettingOn P T d) (hT : 0 < T) (B : MultidimBrownianMotion P' d)

lemma simpleIntegral_compFst (j : Fin d) (G : SimplePredictable Ω T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (p : Ω × Ω') :
    simpleIntegral ((S.extend hT.le B).motion.W j) (G.compFst Ω') t p =
      elemIntegral (S.W j) G t p.1 := by
  unfold simpleIntegral elemIntegral
  refine Finset.sum_congr rfl fun i _ => ?_
  have hW : ∀ u ∈ Set.Icc 0 T, ((S.extend hT.le B).motion.W j).W u p = S.W j u p.1 := by
    intro u hu
    rw [S.extend_W hT.le B j hu]
  have h1 := G.partition_mem i.succ
  have h2 := G.partition_mem i.castSucc
  exact congrArg (G.ξ i p.1 * ·) (congrArg₂ (· - ·)
    (hW _ ⟨le_min h1.1 ht.1, (min_le_right _ _).trans ht.2⟩)
    (hW _ ⟨le_min h2.1 ht.1, (min_le_right _ _).trans ht.2⟩))

/-- **The scalar Itô integral on `[0, T]` is that of the extension.** For a progressively
measurable square-integrable integrand `h` on `Ω` and `t ∈ [0, T]`, if `J` is the Itô integral
of `h` against `W^j` on `Ω` (`IsItoIntegralAt`), then `J` read on the first factor is almost
surely the Itô integral of `h` read on the first factor against the extended motion. -/
theorem ito_extend (j : Fin d) {h : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (hp : ProgressivelyMeasurable S.filtration h)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm' : Measurable (Function.uncurry fun (p : Ω × Ω') s => h p.1 s))
    (hp' : ProgressivelyMeasurable (S.extend hT.le B).filtration fun (p : Ω × Ω') s => h p.1 s)
    (hq' : ∀ T', 0 < T' → ∫⁻ p, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖h (p : Ω × Ω').1 s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂PP < ⊤)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {J : Ω → ℝ}
    (hJ : IsItoIntegralAt P S.filtration T (S.W j) h t J) :
    (fun p : Ω × Ω' => J p.1) =ᵐ[PP] stochasticIntegralBrownian ((S.extend hT.le B).motion.W j)
      (S.extend hT.le B).filtration ((S.extend hT.le B).isBrownianFiltration j)
      (fun p s => h p.1 s) hm' hp' hq' t := by
  set E := S.extend hT.le B with hE
  set I := stochasticIntegralBrownian (E.motion.W j) E.filtration (E.isBrownianFiltration j)
    (fun p s => h p.1 s) hm' hp' hq' t with hI
  -- adapted step integrands approximating `h` on `[0, T]`
  have hε : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  choose G hGa hGl using fun n : ℕ =>
    exists_adaptedSimple_within S.filtration h hm hp hT hq (hε n)
  have hsub : ∀ n, ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, (‖(G n).eval s ω - h ω s‖₊ : ℝ≥0∞) ^ 2
      ∂volume ∂P ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    refine le_trans ?_ (hGl n).le
    refine lintegral_mono fun ω => ?_
    refine (lintegral_mono_set (Set.Icc_subset_Icc_right ht.2)).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    rw [← nnnorm_neg, neg_sub]
  have htend : Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t,
      (‖(G n).eval s ω - h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_inv_add_one (fun _ => bot_le) hsub
  have hJlim := hJ.2 G hGa htend
  -- the elementary integrals, read on the first factor
  set F : ℕ → Ω × Ω' → ℝ := fun n p => elemIntegral (S.W j) (G n) t p.1 with hF
  have hFm : ∀ n, AEStronglyMeasurable (F n) PP := by
    intro n
    refine (Measurable.aestronglyMeasurable ?_)
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 := (G n).partition_mem i.succ
    have h2 := (G n).partition_mem i.castSucc
    refine (((G n).ξ_measurable i).comp measurable_fst).mul
      ((((S.isBrownian j).measurable _ ⟨le_min h1.1 ht.1,
        (min_le_right _ _).trans ht.2⟩).sub ((S.isBrownian j).measurable _
        ⟨le_min h2.1 ht.1, (min_le_right _ _).trans ht.2⟩)).comp measurable_fst)
  have hJm : AEStronglyMeasurable (fun p : Ω × Ω' => J p.1) PP :=
    hJ.1.comp_measurePreserving measurePreserving_fst
  have hIm : AEStronglyMeasurable I PP :=
    ((stochasticIntegralBrownian_stronglyAdapted (E.motion.W j) E.filtration
      (E.isBrownianFiltration j) _ hm' hp' hq' t).mono (E.filtration.le t)).aestronglyMeasurable
  -- convergence to `J`
  have hFJ : Tendsto (fun n => eLpNorm (fun p => F n p - J p.1) 2 PP) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_lintegral ?_
    refine hJlim.congr fun n => ?_
    exact (lintegral_comp_fst (P' := P')
      (fun ω => (‖elemIntegral (S.W j) (G n) t ω - J ω‖₊ : ℝ≥0∞) ^ 2)).symm
  -- convergence to the integral of the extension
  have hGa' : ∀ n i, StronglyMeasurable[E.filtration (((G n).compFst Ω').partition
      (Fin.castSucc i))] (((G n).compFst Ω').ξ i) := fun n i =>
    S.stronglyMeasurable_extend hT.le B ((G n).partition_mem _) (hGa n i)
  have hiso : ∀ n, ∫⁻ p, (‖F n p - I p‖₊ : ℝ≥0∞) ^ 2 ∂PP ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    rcases ht.1.lt_or_eq with htp | ht0
    · have hi := isometry_simple_sub_stochasticIntegralBrownian (E.motion.W j) E.filtration
        (E.isBrownianFiltration j) ((G n).compFst Ω') (hGa' n) (fun p s => h p.1 s) hm' hp' hq'
        htp
      have hFe : ∀ p, F n p = simpleIntegral (E.motion.W j) ((G n).compFst Ω') t p :=
        fun p => (S.simpleIntegral_compFst hT B j (G n) ht p).symm
      simp_rw [hFe]
      rw [hI, hi]
      refine le_trans (le_of_eq ?_) (hsub n)
      exact lintegral_comp_fst (P' := P')
        (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) t, (‖(G n).eval s ω - h ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume)
    · subst ht0
      have hI0 : I =ᵐ[PP] 0 := stochasticIntegralBrownian_ae_zero_of_nonpos (E.motion.W j)
        E.filtration (E.isBrownianFiltration j) _ hm' hp' hq' le_rfl
      have hF0 : ∀ p, F n p = 0 := by
        intro p
        simp only [hF, elemIntegral]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [min_eq_right ((G n).partition_mem _).1, min_eq_right ((G n).partition_mem _).1]
        simp
      refine le_trans (le_of_eq ?_) bot_le
      rw [lintegral_congr_ae (g := fun _ => 0) (hI0.mono fun p hp => by simp [hF0 p, hp])]
      simp
  have hFI : Tendsto (fun n => eLpNorm (fun p => F n p - I p) 2 PP) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_lintegral (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_inv_add_one (fun _ => bot_le) hiso)
  exact ae_eq_of_tendsto_eLpNorm hFm hJm hIm hFJ hFI

lemma stochasticIntegralBrownian_congr_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (W : BrownianMotion μ) (ℱ : Filtration ℝ ‹MeasurableSpace α›)
    (hℱ : IsBrownianFiltration W ℱ) {f g : α → ℝ → ℝ} (hfg : f = g)
    (hm : Measurable (Function.uncurry f)) (hp : ProgressivelyMeasurable ℱ f)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖f ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂μ < ⊤)
    (hm' : Measurable (Function.uncurry g)) (hp' : ProgressivelyMeasurable ℱ g)
    (hq' : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖g ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂μ < ⊤)
    (t : ℝ) :
    stochasticIntegralBrownian W ℱ hℱ f hm hp hq t =
      stochasticIntegralBrownian W ℱ hℱ g hm' hp' hq' t := by
  subst hfg; rfl

lemma extendByZero_congr {α E : Type*} [NormedAddCommGroup E] {T : ℝ} {U V : ℝ → α → E}
    (h : ∀ s ∈ Set.Icc 0 T, U s = V s) : extendByZero T U = extendByZero T V := by
  funext s ω
  by_cases hs : s ∈ Set.Icc 0 T
  · simp [extendByZero, Set.indicator_of_mem hs, h s hs]
  · simp [extendByZero, Set.indicator_of_notMem hs]

/-- **The matrix Itô integral on `[0, T]` is that of the extension.** If `J` is the Itô integral
of `H` at `t ∈ [0, T]` on `Ω` (`IsMatItoIntegralAt`), then `J` read on the first factor is almost
surely the Itô integral, in the extension, of any integrand that agrees on `[0, T]` with `H` read
on the first factor. -/
theorem itoIntegral_extend {k : ℕ} {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H)
    {H' : ℝ → Ω × Ω' → Mat k d} (hH' : IsItoIntegrand PP (S.extend hT.le B).filtration T H')
    (hagree : ∀ s ∈ Set.Icc 0 T, H' s = fun p => H s p.1) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {J : Ω → Vec k} (hJ : IsMatItoIntegralAt P S.filtration T S.W H t J) :
    (fun p : Ω × Ω' => J p.1) =ᵐ[PP] (S.extend hT.le B).itoIntegral hH' t := by
  obtain ⟨Jaj, hJaj, hJe⟩ := hJ
  have hpull := S.isItoIntegrand_extend hT.le B hH
  have he : extendByZero T H' = extendByZero T (fun s (p : Ω × Ω') => H s p.1) :=
    extendByZero_congr hagree
  have h : ∀ a j, (fun p : Ω × Ω' => Jaj a j p.1) =ᵐ[PP]
      stochasticIntegralBrownian (((S.extend hT.le B).motion.W j))
        (S.extend hT.le B).filtration ((S.extend hT.le B).isBrownianFiltration j)
        (fun p s => extendByZero T H' s p (a, j)) (hH'.measurable_entry a j)
        (hH'.progressive_entry a j) (hH'.lintegral_entry_lt_top a j) t := by
    intro a j
    rw [stochasticIntegralBrownian_congr_fun _ _ _ (by rw [he]) _ _ _
      (hpull.measurable_entry a j) (hpull.progressive_entry a j)
      (hpull.lintegral_entry_lt_top a j)]
    exact S.ito_extend hT B j (hH.measurable_entry a j) (hH.progressive_entry a j)
      (hH.lintegral_entry_lt_top a j T hT) _ _ _ ht (hJaj a j)
  have hall := ae_all_iff.2 fun a => ae_all_iff.2 fun j => h a j
  filter_upwards [ae_eq_comp_fst (P' := P') hJe, hall] with p hp hall'
  rw [hp]
  ext a
  change ∑ j, Jaj a j p.1 = _
  exact Finset.sum_congr rfl fun j _ => hall' a j

section Solution

variable {n m : ℕ}

lemma measurable_tripleProcess {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hX : InM2 P S.filtration T X) (hY : InM2 P S.filtration T Y)
    (hZ : IsItoIntegrand P S.filtration T Z) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    Measurable (tripleProcess X Y Z s) := by
  have h := (ItoStep.measurable_tripleExt hX.measurable hY.measurable hZ.measurable).comp
    (measurable_id.prodMk (measurable_const (a := s)))
  convert h using 1
  funext ω
  exact ItoStep.tripleProcess_eq_tripleExt X Y Z hs ω

/-- **A solution on `[0, T]` is a solution in the extension.** If `(X, Y, Z)` solves (1.1) on
`[0, T]` in the finite-horizon setting `S`, then `(X, Y, Z)` read on the first factor solves
(1.1) in the extension, with the initial value and the generator read on the first factor. -/
theorem SolvesMVFBSDEOn.extend {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} (h : SolvesMVFBSDEOn S ξ₀ gen X Y Z) :
    SolvesMVFBSDE (S.extend hT.le B) T (fun p => ξ₀ p.1) (gen.compFst Ω')
      (fun s p => X s p.1) (fun s p => Y s p.1) (fun s p => Z s p.1) := by
  have hlaw : ∀ s ∈ Set.Icc 0 T, law PP (tripleProcess (fun s (p : Ω × Ω') => X s p.1)
      (fun s p => Y s p.1) (fun s p => Z s p.1) s) = law P (tripleProcess X Y Z s) :=
    fun s hs => law_comp_fst
      (S.measurable_tripleProcess h.X_mem h.Y_mem h.Z_mem hs).aemeasurable
  have hlawX : law PP (fun p : Ω × Ω' => X T p.1) = law P (X T) :=
    law_comp_fst (((h.X_mem.adapted T ⟨hT.le, le_rfl⟩).mono
      (S.filtration.le T)).measurable.aemeasurable)
  have hσ : ∀ s ∈ Set.Icc 0 T, (fun p : Ω × Ω' => (gen.compFst Ω').σ p s
      (tripleProcess (fun s (p : Ω × Ω') => X s p.1) (fun s p => Y s p.1)
        (fun s p => Z s p.1) s p)
      (law PP (tripleProcess (fun s (p : Ω × Ω') => X s p.1) (fun s p => Y s p.1)
        (fun s p => Z s p.1) s))) =
      fun p => gen.σ p.1 s (tripleProcess X Y Z s p.1) (law P (tripleProcess X Y Z s)) := by
    intro s hs
    funext p
    simp only [Generator.compFst]
    rw [hlaw s hs]
    rfl
  have hσmem : IsItoIntegrand PP (S.extend hT.le B).filtration T fun s (p : Ω × Ω') =>
      (gen.compFst Ω').σ p s
        (tripleProcess (fun s (p : Ω × Ω') => X s p.1) (fun s p => Y s p.1)
          (fun s p => Z s p.1) s p)
        (law PP (tripleProcess (fun s (p : Ω × Ω') => X s p.1) (fun s p => Y s p.1)
          (fun s p => Z s p.1) s)) :=
    IsItoIntegrand.congr (S.isItoIntegrand_extend hT.le B h.σ_mem) fun s hs => (hσ s hs).symm
  refine
    { X_mem := S.inM2_extend hT.le B h.X_mem
      Y_mem := S.inM2_extend hT.le B h.Y_mem
      Z_mem := S.isItoIntegrand_extend hT.le B h.Z_mem
      σ_mem := hσmem
      b_integrable := ?_
      f_integrable := ?_
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · have hb : ∀ᵐ p ∂PP, IntegrableOn (fun s => gen.b (p : Ω × Ω').1 s
        (tripleProcess X Y Z s p.1) (law P (tripleProcess X Y Z s))) (Set.Icc 0 T) :=
      (measurePreserving_fst (μ := P) (ν := P')).quasiMeasurePreserving.ae h.b_integrable
    refine hb.mono fun p hp => ?_
    refine hp.congr_fun (fun s hs => ?_) measurableSet_Icc
    simp only [Generator.compFst]
    rw [hlaw s hs]
    rfl
  · have hb : ∀ᵐ p ∂PP, IntegrableOn (fun s => gen.f (p : Ω × Ω').1 s
        (tripleProcess X Y Z s p.1) (law P (tripleProcess X Y Z s))) (Set.Icc 0 T) :=
      (measurePreserving_fst (μ := P) (ν := P')).quasiMeasurePreserving.ae h.f_integrable
    refine hb.mono fun p hp => ?_
    refine hp.congr_fun (fun s hs => ?_) measurableSet_Icc
    simp only [Generator.compFst]
    rw [hlaw s hs]
    rfl
  · obtain ⟨J, hJ, heq⟩ := h.forward t ht
    have hI := S.itoIntegral_extend hT B h.σ_mem hσmem hσ ht hJ
    filter_upwards [ae_eq_comp_fst (P' := P') heq, hI] with p hp hIp
    rw [hp, ← hIp]
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [Generator.compFst]
    rw [hlaw s ⟨hs.1, hs.2.trans ht.2⟩]
    rfl
  · obtain ⟨JT, Jt, hJT, hJt, heq⟩ := h.backward t ht
    have hZmem := S.isItoIntegrand_extend hT.le B h.Z_mem
    have hIT := S.itoIntegral_extend hT B h.Z_mem hZmem (fun _ _ => rfl) ⟨hT.le, le_rfl⟩ hJT
    have hIt := S.itoIntegral_extend hT B h.Z_mem hZmem (fun _ _ => rfl) ht hJt
    filter_upwards [ae_eq_comp_fst (P' := P') heq, hIT, hIt] with p hp hTp htp
    rw [hp, ← hTp, ← htp]
    simp only [Generator.compFst]
    rw [hlawX]
    congr 2
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [hlaw s ⟨ht.1.trans hs.1, hs.2⟩]
    rfl

end Solution

end BrownianSettingOn

end Bridges

end MVFBSDE
