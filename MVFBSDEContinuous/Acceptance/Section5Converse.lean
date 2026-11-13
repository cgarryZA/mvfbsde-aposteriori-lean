/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5
import MVFBSDEContinuous.Examples5.CuckerSmaleConverse
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDEContinuous.Acceptance.Section5Solutions

/-!
# The converse of the reduction of (5.8)

`cs_reduction_converse` (arXiv v3, lines 4006–4013): a solution `(V, Y², Z²)` of `csReduced`
extends to a solution of (5.8) with `β = 0`: positions `X¹_t = x_0 + ∫_0^t V_s ds`, velocities
`V`, `Y = (0, Y²)`, `Z = (0; Z²)`.

The positions are adapted because `∫_0^t V_s ds` agrees almost surely with its conditional
expectation given `𝓕_t` (`ae_eq_condExp_setIntegral`) and the filtration of the Brownian setting
contains every null set (`BrownianSetting.stronglyMeasurable_of_ae_eq`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace BrownianSetting

variable {d : ℕ} (S : BrownianSetting P d)

/-- Every measurable null set lies in each σ-algebra of the filtration of a Brownian setting. -/
lemma measurableSet_filtration_of_null (t : ℝ) {s : Set Ω} (hs : MeasurableSet s)
    (h0 : P s = 0) : MeasurableSet[S.filtration t] s := by
  have h : MeasurableSet[S.filtration 0] s :=
    LevyStochCalc.Brownian.measurableSet_augFiltration_of_null S.rawFiltration.rightCont P hs h0
  rcases le_total 0 t with ht | ht
  · exact S.filtration.mono ht _ h
  · change MeasurableSet[LevyStochCalc.Brownian.augFiltration S.rawFiltration.rightCont P t] s
    rw [LevyStochCalc.Brownian.augFiltration_of_nonpos _ _ ht]
    exact h

/-- A measurable function almost surely equal to an `𝓕_t`-measurable one is `𝓕_t`-measurable. -/
lemma stronglyMeasurable_of_ae_eq {t : ℝ} {k : ℕ} {f g : Ω → Vec k} (hf : Measurable f)
    (hg : StronglyMeasurable[S.filtration t] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[S.filtration t] f := by
  set N := toMeasurable P {ω | f ω ≠ g ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact hfg
  have hNt := S.measurableSet_filtration_of_null t hN hN0
  refine Measurable.stronglyMeasurable (fun B hB => ?_)
  have e : f ⁻¹' B = (g ⁻¹' B ∩ Nᶜ) ∪ (f ⁻¹' B ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have : f ω = g ω := by
        by_contra hne
        exact hω (subset_toMeasurable P _ hne)
      simp [hω, this]
  rw [e]
  exact ((hg.measurable hB).inter hNt.compl).union
    (S.measurableSet_filtration_of_null t (hf hB |>.inter hN)
      (measure_mono_null Set.inter_subset_right hN0))

/-- The first half of `∫_0^t H dW` is `∫_0^t H' dW` when `H'` is the upper block of `H`. -/
lemma fstHalf_itoIntegral {n : ℕ} {T : ℝ} {H : ℝ → Ω → Mat (n + n) d} {H' : ℝ → Ω → Mat n d}
    (hH : IsItoIntegrand P S.filtration T H) (hH' : IsItoIntegrand P S.filtration T H')
    (hrel : ∀ s ω (i : Fin n) (j : Fin d), H' s ω (i, j) = H s ω (Fin.castAdd n i, j))
    (t : ℝ) (ω : Ω) : fstHalf (S.itoIntegral hH t ω) = S.itoIntegral hH' t ω := by
  ext i
  simp only [fstHalf, BrownianSetting.itoIntegral, PiLp.toLp_apply]
  refine congrFun (stochasticIntegral_congr_fun _ _ _ ?_ _ _ _ _ _ _ t) ω
  funext s ω' j
  by_cases hs : s ∈ Icc 0 T <;> simp [extendByZero, hs, hrel]

end BrownianSetting

section Positions

variable {n : ℕ} {T : ℝ} {𝓕 : Filtration ℝ m0}

/-- The positions `x_0 + ∫_0^t V_s ds`, the integrand extended by zero outside `[0, T]`. -/
def csPositions (T : ℝ) (x0 : Ω → Vec n) (V : ℝ → Ω → Vec n) (t : ℝ) (ω : Ω) : Vec n :=
  x0 ω + ∫ s in Icc 0 t, extendByZero T V s ω

omit m0 [IsProbabilityMeasure P] in
lemma csPositions_eq (x0 : Ω → Vec n) (V : ℝ → Ω → Vec n) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    csPositions T x0 V t ω = x0 ω + ∫ s in Icc 0 t, V s ω := by
  unfold csPositions
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp [extendByZero, Set.indicator_of_mem (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]

omit [IsProbabilityMeasure P] in
lemma measurable_setIntegral_extendByZero {V : ℝ → Ω → Vec n}
    (hV : Measurable fun p : Ω × ℝ => extendByZero T V p.2 p.1) :
    Measurable fun p : Ω × ℝ => ∫ s in Icc 0 p.2, extendByZero T V s p.1 := by
  have e : (fun p : Ω × ℝ => ∫ s in Icc 0 p.2, extendByZero T V s p.1)
      = fun p => ∫ s, (Icc 0 p.2).indicator (fun s => extendByZero T V s p.1) s := by
    funext p; rw [integral_indicator measurableSet_Icc]
  rw [e]
  have hm : Measurable fun q : (Ω × ℝ) × ℝ =>
      (Icc 0 q.1.2).indicator (fun s => extendByZero T V s q.1.1) q.2 := by
    have hset : MeasurableSet {q : (Ω × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.2} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    have e2 : (fun q : (Ω × ℝ) × ℝ =>
        (Icc 0 q.1.2).indicator (fun s => extendByZero T V s q.1.1) q.2)
        = {q : (Ω × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.2}.indicator
          (fun q => extendByZero T V q.2 q.1.1) := by
      funext q
      by_cases hq : 0 ≤ q.2 ∧ q.2 ≤ q.1.2
      · rw [Set.indicator_of_mem (show q.2 ∈ Icc 0 q.1.2 from hq),
          Set.indicator_of_mem (show q ∈ {q : (Ω × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.2} from hq)]
      · rw [Set.indicator_of_notMem (show q.2 ∉ Icc 0 q.1.2 from hq),
          Set.indicator_of_notMem
            (show q ∉ {q : (Ω × ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.2} from hq)]
    rw [e2]
    exact (hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator hset
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

omit [IsProbabilityMeasure P] in
/-- A coordinate of a process of `ℳ²(0, T)` is square integrable on `Ω × [0, t]`, `t ≤ T`. -/
lemma InM2.memLp_apply_restrict {k : ℕ} {U : ℝ → Ω → Vec k} (hU : InM2 P 𝓕 T U) (a : Fin k)
    {t : ℝ} (htT : t ≤ T) :
    MemLp (fun p : Ω × ℝ => U p.2 p.1 a) 2 (P.prod (volume.restrict (Icc 0 t))) := by
  set μ := P.prod (volume.restrict (Icc (0 : ℝ) t))
  set F : Ω × ℝ → ℝ := fun p => extendByZero T U p.2 p.1 a
  have hFm : Measurable F :=
    (EuclideanSpace.proj a : Vec k →L[ℝ] ℝ).continuous.measurable.comp hU.measurable
  have hFeq : F =ᵐ[μ] fun p => U p.2 p.1 a := by
    filter_upwards [ae_snd_mem_Icc t] with p hp
    have hpT : p.2 ∈ Icc 0 T := ⟨hp.1, hp.2.trans htT⟩
    simp [F, extendByZero, Set.indicator_of_mem hpT]
  refine MemLp.ae_eq hFeq ?_
  have hlt : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ < ∞ := by
    rw [lintegral_prod _ (hFm.enorm.pow_const 2).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hU.sq_integrable
    refine (lintegral_mono_set (Icc_subset_Icc le_rfl htT)).trans ?_
    refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
    simp only [F, extendByZero, Set.indicator_of_mem hv]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (U v ω) a)
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne

/-- The vector `(a, b) ∈ ℝ^{n+n}`, as a continuous linear map of the pair. -/
def pairVecL : (Vec n × Vec n) →L[ℝ] Vec (n + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => pairVec p.1 p.2
      map_add' := fun p q => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
          simp [pairVec, -Fin.natAdd_eq_addNat]
      map_smul' := fun c p => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
          simp [pairVec, -Fin.natAdd_eq_addNat] }

omit m0 in
@[simp] lemma pairVecL_apply (p : Vec n × Vec n) : pairVecL p = pairVec p.1 p.2 := rfl

variable (S : BrownianSetting P n) {x0 : Ω → Vec n} {V : ℝ → Ω → Vec n}

/-- The positions are adapted. -/
lemma csPositions_adapted (hx0 : MemL2At P (S.filtration 0) x0)
    (hV : InM2 P S.filtration T V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    StronglyMeasurable[S.filtration t] (csPositions T x0 V t) := by
  have hx0m : Measurable x0 := hx0.1.measurable.mono (S.filtration.le 0) le_rfl
  have hfm : Measurable (csPositions T x0 V t) :=
    hx0m.add ((measurable_setIntegral_extendByZero hV.measurable).comp
      (measurable_id.prodMk measurable_const))
  set c : Fin n → Ω → ℝ := fun j => P[fun ω => ∫ s in Icc 0 t, V s ω j | S.filtration t]
  set g : Ω → Vec n := fun ω => x0 ω + WithLp.toLp 2 (fun j => c j ω)
  have hg : StronglyMeasurable[S.filtration t] g := by
    refine ((hx0.1.mono (S.filtration.mono ht.1)).add ?_)
    have h1 : Measurable[S.filtration t] (fun ω => fun j => c j ω) :=
      @measurable_pi_lambda Ω (Fin n) (fun _ => ℝ) (S.filtration t) _ _
        fun j => stronglyMeasurable_condExp.measurable
    have h2 : Measurable[S.filtration t] (fun ω => (WithLp.toLp 2 (fun j => c j ω) : Vec n)) :=
      (PiLp.continuous_toLp 2 _).measurable.comp h1
    exact h2.stronglyMeasurable
  have hc : ∀ j, (fun ω => ∫ s in Icc 0 t, V s ω j) =ᵐ[P] c j := fun j =>
    ae_eq_condExp_setIntegral (m := S.filtration t) (S.filtration.le t)
      (hV.memLp_apply_restrict j ht.2)
      fun s hs => (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
        ((hV.adapted s ⟨hs.1, hs.2.trans ht.2⟩).mono (S.filtration.mono hs.2))
  have hint : ∀ᵐ ω ∂P, Integrable (fun s => V s ω) (volume.restrict (Icc 0 t)) := by
    filter_upwards [hV.integrable_prod.prod_right_ae] with ω hω
    exact (show IntegrableOn (fun s => V s ω) (Icc 0 T) volume from hω).mono_set
      (Icc_subset_Icc le_rfl ht.2)
  refine S.stronglyMeasurable_of_ae_eq hfm hg ?_
  filter_upwards [hint, ae_all_iff.2 hc] with ω h1 h2
  rw [csPositions_eq x0 V ht ω]
  simp only [g]
  congr 1
  ext j
  change _ = c j ω
  rw [← h2 j]
  exact ((EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).integral_comp_comm h1).symm

/-- The positions and velocities `(x_0 + ∫_0^t V, V_t)` lie in `ℳ²(0, T)`. -/
lemma csState_inM2 (hx0 : MemL2At P (S.filtration 0) x0) (hV : InM2 P S.filtration T V) :
    InM2 P S.filtration T fun t ω => pairVec (csPositions T x0 V t ω) (V t ω) where
  adapted t ht := pairVecL.continuous.comp_stronglyMeasurable
    ((csPositions_adapted S hx0 hV ht).prodMk (hV.adapted t ht))
  measurable := by
    have hx0m : Measurable x0 := hx0.1.measurable.mono (S.filtration.le 0) le_rfl
    have e : (fun p : Ω × ℝ => extendByZero T
        (fun t ω => pairVec (csPositions T x0 V t ω) (V t ω)) p.2 p.1)
        = {p : Ω × ℝ | p.2 ∈ Icc 0 T}.indicator fun p => pairVecL
          (x0 p.1 + ∫ s in Icc 0 p.2, extendByZero T V s p.1, extendByZero T V p.2 p.1) := by
      funext p
      by_cases hp : p.2 ∈ Icc 0 T
      · rw [Set.indicator_of_mem (show p ∈ {p : Ω × ℝ | p.2 ∈ Icc 0 T} from hp)]
        simp [extendByZero, Set.indicator_of_mem hp, csPositions]
      · rw [Set.indicator_of_notMem (show p ∉ {p : Ω × ℝ | p.2 ∈ Icc 0 T} from hp)]
        simp [extendByZero, Set.indicator_of_notMem hp]
    rw [e]
    exact (pairVecL.continuous.measurable.comp (((hx0m.comp measurable_fst).add
      (measurable_setIntegral_extendByZero hV.measurable)).prodMk hV.measurable)).indicator
      (measurableSet_Icc.preimage measurable_snd)
  sq_integrable := by
    have hx0m : Measurable x0 := hx0.1.measurable.mono (S.filtration.le 0) le_rfl
    set A : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Icc 0 T, ‖V s ω‖ₑ ^ 2
    have hpt : ∀ ω, ∀ s ∈ Icc 0 T, ‖pairVec (csPositions T x0 V s ω) (V s ω)‖ₑ ^ 2
        ≤ (2 * ‖x0 ω‖ₑ ^ 2 + 2 * (ENNReal.ofReal T * A ω)) + ‖V s ω‖ₑ ^ 2 := by
      intro ω s hs
      rw [enorm_sq_pairVec]
      gcongr
      refine (enorm_add_sq_le _ _).trans ?_
      gcongr
      have hEm : Measurable fun s' => extendByZero T V s' ω :=
        hV.measurable.comp (measurable_const.prodMk measurable_id)
      have h1 : ‖∫ s' in Icc 0 s, extendByZero T V s' ω‖ₑ
          ≤ ∫⁻ s' in Icc 0 T, ‖extendByZero T V s' ω‖ₑ :=
        (enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono_set (Icc_subset_Icc le_rfl hs.2))
      refine (pow_le_pow_left' h1 2).trans ?_
      refine (ItoStep.sq_setLIntegral_le (volume.restrict (Icc 0 T))
        hEm.enorm.aemeasurable).trans (le_of_eq ?_)
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
      simp [extendByZero, Set.indicator_of_mem hv]
    have hbound : ∀ ω, ∫⁻ s in Icc 0 T, ‖pairVec (csPositions T x0 V s ω) (V s ω)‖ₑ ^ 2
        ≤ (ENNReal.ofReal T * 2) * ‖x0 ω‖ₑ ^ 2
          + (ENNReal.ofReal T * 2 * ENNReal.ofReal T + 1) * A ω := by
      intro ω
      refine (setLIntegral_mono' measurableSet_Icc (hpt ω)).trans (le_of_eq ?_)
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero]
      ring
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_add_left ((hx0m.enorm.pow_const 2).const_mul _),
      lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by finiteness) ?_,
      ENNReal.mul_lt_top (by finiteness) hV.sq_integrable⟩
    exact meanSq_lt_top_of_memLp hx0.2

end Positions

section Blocks

variable {n : ℕ}

/-- The first half of a vector of `ℝ^{n+n}`, as a continuous linear map. -/
def fstHalfL : Vec (n + n) →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fstHalf
      map_add' := fun u v => by ext i; simp [fstHalf]
      map_smul' := fun c u => by ext i; simp [fstHalf] }

@[simp] lemma fstHalfL_apply (u : Vec (n + n)) : fstHalfL u = fstHalf u := rfl

/-- The vector `(0, b)`, as a continuous linear map of `b`. -/
def pairZeroL : Vec n →L[ℝ] Vec (n + n) := pairVecL.comp (ContinuousLinearMap.inr ℝ _ _)

@[simp] lemma pairZeroL_apply (b : Vec n) : pairZeroL b = pairVec 0 b := rfl

/-- The matrix of `ℝ^{(n+n)×n}` with upper block `0` and lower block `z`. -/
def lowerEmbed (z : Mat n n) : Mat (n + n) n :=
  WithLp.toLp 2 fun q : Fin (n + n) × Fin n =>
    Fin.addCases (motive := fun _ => ℝ) (fun _ => 0) (fun i => z (i, q.2)) q.1

@[simp] lemma lowerEmbed_castAdd (z : Mat n n) (i k : Fin n) :
    lowerEmbed z (Fin.castAdd n i, k) = 0 := by
  simp [lowerEmbed]

@[simp] lemma lowerEmbed_natAdd (z : Mat n n) (i k : Fin n) :
    lowerEmbed z (Fin.natAdd n i, k) = z (i, k) := by
  simp [lowerEmbed, -Fin.natAdd_eq_addNat]

/-- `lowerEmbed`, as a continuous linear map. -/
def lowerEmbedL : Mat n n →L[ℝ] Mat (n + n) n :=
  LinearMap.toContinuousLinearMap
    { toFun := lowerEmbed
      map_add' := fun u v => by
        ext ⟨k, j⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [-Fin.natAdd_eq_addNat]
      map_smul' := fun c u => by
        ext ⟨k, j⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [-Fin.natAdd_eq_addNat] }

@[simp] lemma lowerEmbedL_apply (z : Mat n n) : lowerEmbedL z = lowerEmbed z := rfl

lemma eq_of_fstHalf_sndHalf {u v : Vec (n + n)} (h1 : fstHalf u = fstHalf v)
    (h2 : sndHalf u = sndHalf v) : u = v := by
  rw [← pairVec_fstHalf_sndHalf u, ← pairVec_fstHalf_sndHalf v, h1, h2]

end Blocks

end MVFBSDE

namespace MVFBSDE.Acceptance

open MVFBSDE

/-- The reduction of Section 5.2 (arXiv v3, lines 4006–4013), converse,
`cs_reduction_converse`. -/
theorem cs_reduction_converse : PaperSpec.cs_reduction_converse := by
  intro n _ T _ γ _ σ Ω _ P _ S x0 v0 hx0 _ V Y2 Z2 hred
  set X : ℝ → Ω → Vec (n + n) := fun t ω => pairVec (csPositions T x0 V t ω) (V t ω)
  set Y : ℝ → Ω → Vec (n + n) := fun t ω => pairVec 0 (Y2 t ω)
  set Z : ℝ → Ω → Mat (n + n) n := fun t ω => lowerEmbed (Z2 t ω)
  have hX : InM2 P S.filtration T X := csState_inM2 S hx0 hred.X_mem
  have hY : InM2 P S.filtration T Y := hred.Y_mem.map pairZeroL
  have hZ : IsItoIntegrand P S.filtration T Z := hred.Z_mem.map lowerEmbedL
  have hσ : IsItoIntegrand P S.filtration T fun s ω => (csGenerator Ω n 0 γ σ).σ ω s
      (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)) :=
    isItoIntegrand_const' (csDiffusion σ)
  have h0 : IsItoIntegrand P S.filtration T fun (_ : ℝ) (_ : Ω) => (0 : Mat n n) :=
    isItoIntegrand_const' 0
  have hVi := hred.X_mem.ae_integrable
  -- the drift and the driver along `(X, Y, Z)`, by halves
  have hb1 : ∀ s ω, fstHalf (driftAt P (csGenerator Ω n 0 γ σ) X Y Z s ω) = V s ω := by
    intro s ω
    simp [driftAt, csGenerator, tripleProcess, X]
  have hb2 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ ω,
      sndHalf (driftAt P (csGenerator Ω n 0 γ σ) X Y Z s ω)
        = driftAt P (csReduced Ω n γ σ) V Y2 Z2 s ω := by
    filter_upwards [hVi, ae_restrict_mem measurableSet_Icc] with s hs hsI ω
    simp only [driftAt, csGenerator_b_sndHalf, csReduced]
    rw [integral_law_tripleProcess hX hY hZ hsI
        (φ := fun θ => sndHalf θ.x - sndHalf (tripleProcess X Y Z s ω).x)
        ((continuous_sndHalf.comp Triple.continuous_x).sub continuous_const),
      integral_law_tripleProcess hred.X_mem hred.Y_mem hred.Z_mem hsI Triple.continuous_x]
    simp only [tripleProcess, Triple.x_mk, Triple.y_mk, X, Y, sndHalf_pairVec]
    rw [integral_sub hs (integrable_const _), integral_const, probReal_univ, one_smul]
  have hf1 : ∀ s ω, fstHalf (driverAt P (csGenerator Ω n 0 γ σ) X Y Z s ω) = 0 := by
    intro s ω
    ext i
    simpa [fstHalf, driverAt] using csGenerator_f_castAdd γ σ ω s _ _ i
  have hf2 : ∀ s ∈ Icc (0 : ℝ) T, ∀ ω,
      sndHalf (driverAt P (csGenerator Ω n 0 γ σ) X Y Z s ω)
        = driverAt P (csReduced Ω n γ σ) V Y2 Z2 s ω := by
    intro s hsI ω
    haveI := isProbabilityMeasure_law_tripleProcess hX hY hZ hsI
    simp only [driverAt, csGenerator_f_sndHalf, csReduced]
    rw [integral_law_tripleProcess hX hY hZ hsI
        (φ := fun θ => sndHalf θ.y) (continuous_sndHalf.comp Triple.continuous_y),
      integral_law_tripleProcess hX hY hZ hsI
        (φ := fun θ => sndHalf θ.x) (continuous_sndHalf.comp Triple.continuous_x),
      integral_law_tripleProcess hred.X_mem hred.Y_mem hred.Z_mem hsI Triple.continuous_y,
      integral_law_tripleProcess hred.X_mem hred.Y_mem hred.Z_mem hsI Triple.continuous_x,
      integral_const, probReal_univ, one_smul]
    simp only [tripleProcess, Triple.x_mk, Triple.y_mk, X, Y, sndHalf_pairVec, fstHalf_pairVec,
      zero_add]
  have hbeq : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ ω,
      driftAt P (csGenerator Ω n 0 γ σ) X Y Z s ω
        = pairVecL (V s ω, driftAt P (csReduced Ω n γ σ) V Y2 Z2 s ω) := by
    filter_upwards [hb2] with s hs ω
    exact eq_of_fstHalf_sndHalf (by simp [hb1]) (by simp [hs])
  have hfeq : ∀ s ∈ Icc (0 : ℝ) T, ∀ ω,
      driverAt P (csGenerator Ω n 0 γ σ) X Y Z s ω
        = pairZeroL (driverAt P (csReduced Ω n γ σ) V Y2 Z2 s ω) := by
    intro s hs ω
    exact eq_of_fstHalf_sndHalf (by simp [hf1]) (by simp [hf2 s hs])
  have hbint : ∀ᵐ ω ∂P, IntegrableOn
      (fun s => driftAt P (csGenerator Ω n 0 γ σ) X Y Z s ω) (Icc 0 T) := by
    filter_upwards [hred.b_integrable, hred.X_mem.integrable_prod.prod_right_ae] with ω h1 h2
    refine (pairVecL.integrable_comp (h2.prodMk h1)).congr ?_
    filter_upwards [hbeq] with s hs
    exact (hs ω).symm
  have hfint : ∀ᵐ ω ∂P, IntegrableOn
      (fun s => driverAt P (csGenerator Ω n 0 γ σ) X Y Z s ω) (Icc 0 T) := by
    filter_upwards [hred.f_integrable] with ω h1
    refine (pairZeroL.integrable_comp h1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hfeq s hs ω).symm
  have hsol : SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z :=
    { X_mem := hX
      Y_mem := hY
      Z_mem := hZ
      σ_mem := hσ
      b_integrable := hbint
      f_integrable := hfint
      forward := fun t ht => by
        filter_upwards [hred.forward t ht, hbint, itoIntegral_ae_zero S h0 (fun _ _ => rfl) t]
          with ω h1 h2 h3
        change X t ω = csInit x0 v0 ω
          + (∫ s in Icc 0 t, driftAt P (csGenerator Ω n 0 γ σ) X Y Z s ω)
          + S.itoIntegral hσ t ω
        have hfst := S.fstHalf_itoIntegral hσ h0 (fun s ω i j => by
          simp [csGenerator, csDiffusion, Mat.ofMatrix]) t ω
        have hsnd := S.sndHalf_itoIntegral hσ hred.σ_mem (fun s ω i j => by
          simp [csGenerator, csReduced, csDiffusion, Mat.ofMatrix, -Fin.natAdd_eq_addNat]) t ω
        have h2' := h2.mono_set (Icc_subset_Icc le_rfl ht.2)
        have c1 := (fstHalfL.integral_comp_comm h2').symm
        have c2 := (sndHalfL.integral_comp_comm h2').symm
        simp only [fstHalfL_apply, sndHalfL_apply] at c1 c2
        refine eq_of_fstHalf_sndHalf ?_ ?_
        · rw [← fstHalfL_apply (csInit x0 v0 ω + _ + _), map_add, map_add, fstHalfL_apply,
            fstHalfL_apply, fstHalfL_apply, c1, hfst, h3]
          simp [X, csInit, hb1, csPositions_eq x0 V ht ω]
        · rw [← sndHalfL_apply (csInit x0 v0 ω + _ + _), map_add, map_add, sndHalfL_apply,
            sndHalfL_apply, sndHalfL_apply, c2, hsnd]
          simp only [X, sndHalf_pairVec, csInit]
          rw [h1]
          congr 2
          refine integral_congr_ae ?_
          have := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hb2
          filter_upwards [this] with s hs
          exact (hs ω).symm
      backward := fun t ht => by
        filter_upwards [hred.backward t ht, hfint, itoIntegral_ae_zero S h0 (fun _ _ => rfl) T,
          itoIntegral_ae_zero S h0 (fun _ _ => rfl) t] with ω h1 h2 h3 h4
        change Y t ω = (csGenerator Ω n 0 γ σ).g ω (X T ω) (law P (X T))
          + (∫ s in Icc t T, driverAt P (csGenerator Ω n 0 γ σ) X Y Z s ω)
          - (S.itoIntegral hZ T ω - S.itoIntegral hZ t ω)
        have hfstZ := fun τ => S.fstHalf_itoIntegral hZ h0 (fun s ω i j => by simp [Z]) τ ω
        have hsndZ := fun τ => S.sndHalf_itoIntegral hZ hred.Z_mem
          (fun s ω i j => by simp [Z]) τ ω
        have h2' := h2.mono_set (Icc_subset_Icc ht.1 le_rfl)
        have c1 := (fstHalfL.integral_comp_comm h2').symm
        have c2 := (sndHalfL.integral_comp_comm h2').symm
        simp only [fstHalfL_apply, sndHalfL_apply] at c1 c2
        have hXT : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
        refine eq_of_fstHalf_sndHalf ?_ ?_
        · rw [← fstHalfL_apply (_ + _ - _), map_sub, map_add, map_sub, fstHalfL_apply,
            fstHalfL_apply, fstHalfL_apply, fstHalfL_apply, c1, hfstZ T, hfstZ t, h3, h4]
          simp only [hf1, integral_zero]
          simp [Y, csGenerator]
        · rw [← sndHalfL_apply (_ + _ - _), map_sub, map_add, map_sub, sndHalfL_apply,
            sndHalfL_apply, sndHalfL_apply, sndHalfL_apply, c2, hsndZ T, hsndZ t]
          simp only [Y, sndHalf_pairVec]
          rw [h1]
          congr 2
          · simp only [csGenerator, csReduced, sndHalf_pairVec]
            rw [integral_law (measurable_of_inM2 hX hXT).aemeasurable continuous_sndHalf,
              integral_law (measurable_of_inM2 hred.X_mem hXT).aemeasurable (φ := fun x => x)
                continuous_id]
            simp [X]
          · exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
              (hf2 s ⟨ht.1.trans hs.1, hs.2⟩ ω).symm }
  refine ⟨X, Y, Z, hsol, fun t ω => ⟨by simp [X], rfl⟩, fun t ω i k => ⟨?_, ?_⟩⟩
  · simp [Z]
  · simp [Z]

/-- The hypotheses of `cs_reduction_converse` hold together: `n = 1`, `T = 1`, `γ = 1`, `σ = 0`,
`x_0 = v_0 = 0` on a complete space, and the solution of `csReduced` obtained by the reduction
from the zero solution of (5.8). -/
theorem cs_reduction_converse_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => (0 : Vec 1)) ∧
      ∃ (V Y2 : ℝ → Ω → Vec 1) (Z2 : ℝ → Ω → Mat 1 1),
        SolvesMVFBSDE S 1 (fun _ => 0) (csReduced Ω 1 1 0) V Y2 Z2 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, memL2At_zero, _, _, _, cs_reduction_solves (cs_solves_zero S 1 1)⟩

end MVFBSDE.Acceptance
