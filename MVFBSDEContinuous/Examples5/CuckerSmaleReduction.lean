/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQGeneral
import MVFBSDEContinuous.Examples5.CuckerSmaleY1

/-!
# The reduction of (5.8) for `β = 0`

For `β = 0` the velocity `V`, the second adjoint `Y²` and the second control block `Z²` of a
solution of the Cucker–Smale MV-FBSDE (5.8) solve the `n`-dimensional linear MV-FBSDE
`csReduced` (arXiv v3, lines 4006–4013): the kernel is `v' - v`, its gradients in the
velocities are `-y²` and `y²'`, its gradients in the positions vanish, and `Y¹ = 0`
(`cs_Y1_eq_zero`).

* `InM2.map`, `IsItoIntegrand.map`: images under a continuous linear map.
* `sndHalfL`, `lowerBlockL`: the second half of a vector of `ℝ^{n+n}` and the lower `n × n` block
  of a matrix of `ℝ^{(n+n)×n}`, as continuous linear maps.
* `BrownianSetting.sndHalf_itoIntegral`: the second half of `∫ H dW` is the integral of the
  lower block of `H`.
* `cs_reduction_solves`: the reduction.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

section Map

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {𝓕 : Filtration ℝ m0} {T : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
lemma extendByZero_map (L : E →L[ℝ] F) (U : ℝ → Ω → E) (s : ℝ) (ω : Ω) :
    extendByZero T (fun t ω => L (U t ω)) s ω = L (extendByZero T U s ω) := by
  by_cases hs : s ∈ Icc 0 T <;> simp [extendByZero, hs]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
lemma lintegral_map_sq_le (L : E →L[ℝ] F) (U : ℝ → Ω → E) :
    ∫⁻ ω, ∫⁻ s in Icc 0 T, ‖L (U s ω)‖ₑ ^ 2 ∂volume ∂P
      ≤ ‖L‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ s in Icc 0 T, ‖U s ω‖ₑ ^ 2 ∂volume ∂P := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_mono fun s => ?_
  rw [← mul_pow]
  gcongr
  exact L.le_opENorm _

/-- The image of a process of `ℳ²(0, T)` under a continuous linear map is in `ℳ²(0, T)`. -/
lemma InM2.map {U : ℝ → Ω → E} (hU : InM2 P 𝓕 T U) (L : E →L[ℝ] F) :
    InM2 P 𝓕 T fun t ω => L (U t ω) where
  adapted t ht := L.continuous.comp_stronglyMeasurable (hU.adapted t ht)
  measurable := by
    simp only [extendByZero_map]
    exact L.continuous.measurable.comp hU.measurable
  sq_integrable := (lintegral_map_sq_le L U).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) hU.sq_integrable)

/-- The image of an Itô integrand under a continuous linear map is an Itô integrand. -/
lemma IsItoIntegrand.map {H : ℝ → Ω → E} (hH : IsItoIntegrand P 𝓕 T H) (L : E →L[ℝ] F) :
    IsItoIntegrand P 𝓕 T fun t ω => L (H t ω) where
  measurable := by
    simp only [extendByZero_map]
    exact L.continuous.measurable.comp hH.measurable
  progressive t ht := by
    have e : (fun p : Ω × ℝ => (Icc 0 t).indicator (fun s => L (H s p.1)) p.2)
        = fun p => L ((Icc 0 t).indicator (fun s => H s p.1) p.2) := by
      funext p; by_cases hs : p.2 ∈ Icc 0 t <;> simp [hs]
    rw [e]
    exact L.continuous.comp_stronglyMeasurable (hH.progressive t ht)
  sq_integrable := (lintegral_map_sq_le L H).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) hH.sq_integrable)

end Map

/-- A constant process is an integrand of the Itô integral on `[0, T]`. -/
lemma isItoIntegrand_const' [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ} {k d : ℕ}
    (c : Mat k d) : IsItoIntegrand P 𝓕 T fun _ _ => c where
  measurable := by
    have e : (fun p : Ω × ℝ => extendByZero T (fun _ _ => c) p.2 p.1)
        = {p : Ω × ℝ | p.2 ∈ Icc 0 T}.indicator fun _ => c := by
      funext p; simp only [extendByZero, Set.indicator_apply, Set.mem_setOf_eq]
    rw [e]
    exact measurable_const.indicator (measurableSet_Icc.preimage measurable_snd)
  progressive t _ := stronglyMeasurable_const.indicator
    (measurableSet_Icc.preimage (@measurable_snd _ _ (𝓕 t) _))
  sq_integrable := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, measure_univ,
      mul_one]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) ENNReal.ofReal_lt_top

variable {n : ℕ}

/-- The second half of a vector of `ℝ^{n+n}`, as a continuous linear map. -/
def sndHalfL : Vec (n + n) →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := sndHalf
      map_add' := fun u v => by ext i; simp [sndHalf]
      map_smul' := fun c u => by ext i; simp [sndHalf] }

@[simp] lemma sndHalfL_apply (u : Vec (n + n)) : sndHalfL u = sndHalf u := rfl

/-- The lower `n × n` block of a matrix of `ℝ^{(n+n)×n}`. -/
def lowerBlock (z : Mat (n + n) n) : Mat n n :=
  WithLp.toLp 2 fun q : Fin n × Fin n => z (Fin.natAdd n q.1, q.2)

/-- The lower block, as a continuous linear map. -/
def lowerBlockL : Mat (n + n) n →L[ℝ] Mat n n :=
  LinearMap.toContinuousLinearMap
    { toFun := lowerBlock
      map_add' := fun u v => by ext i; simp [lowerBlock]
      map_smul' := fun c u => by ext i; simp [lowerBlock] }

@[simp] lemma lowerBlockL_apply (z : Mat (n + n) n) : lowerBlockL z = lowerBlock z := rfl

@[simp] lemma lowerBlock_apply (z : Mat (n + n) n) (i k : Fin n) :
    lowerBlock z (i, k) = z (Fin.natAdd n i, k) := rfl

/-- The multidimensional stochastic integral depends only on the integrand. -/
lemma stochasticIntegral_congr_fun [IsProbabilityMeasure P] {d : ℕ}
    (W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d)
    (ℱ : Filtration ℝ m0) (hℱ : ∀ i, LevyStochCalc.Brownian.IsBrownianFiltration (W.W i) ℱ)
    {Z₁ Z₂ : ℝ → Ω → (Fin d → ℝ)} (h : Z₁ = Z₂) (hm₁ hp₁ hq₁ hm₂ hp₂ hq₂) (t : ℝ) :
    W.stochasticIntegral ℱ hℱ Z₁ hm₁ hp₁ hq₁ t = W.stochasticIntegral ℱ hℱ Z₂ hm₂ hp₂ hq₂ t := by
  subst h; rfl

namespace BrownianSetting

variable [IsProbabilityMeasure P] {d : ℕ} (S : BrownianSetting P d) {T : ℝ}

/-- The second half of `∫_0^t H dW` is `∫_0^t H' dW` when `H'` is the lower block of `H`. -/
lemma sndHalf_itoIntegral {H : ℝ → Ω → Mat (n + n) d} {H' : ℝ → Ω → Mat n d}
    (hH : IsItoIntegrand P S.filtration T H) (hH' : IsItoIntegrand P S.filtration T H')
    (hrel : ∀ s ω (i : Fin n) (j : Fin d), H' s ω (i, j) = H s ω (Fin.natAdd n i, j))
    (t : ℝ) (ω : Ω) : sndHalf (S.itoIntegral hH t ω) = S.itoIntegral hH' t ω := by
  ext i
  simp only [sndHalf, BrownianSetting.itoIntegral, PiLp.toLp_apply]
  refine congrFun (stochasticIntegral_congr_fun _ _ _ ?_ _ _ _ _ _ _ t) ω
  funext s ω' j
  by_cases hs : s ∈ Icc 0 T <;> simp [extendByZero, hs, hrel]

end BrownianSetting


/-- A process of `ℳ²(0, T)` is integrable on `Ω × [0, T]`. -/
lemma InM2.integrable_prod [IsProbabilityMeasure P] {k : ℕ} {𝓕 : Filtration ℝ m0} {T : ℝ}
    {U : ℝ → Ω → Vec k}
    (hU : InM2 P 𝓕 T U) :
    Integrable (fun p : Ω × ℝ => U p.2 p.1) (P.prod (volume.restrict (Icc 0 T))) := by
  set μ := P.prod (volume.restrict (Icc (0 : ℝ) T))
  set F : Ω × ℝ → Vec k := fun p => extendByZero T U p.2 p.1
  have hFeq : F =ᵐ[μ] fun p => U p.2 p.1 := by
    filter_upwards [ae_snd_mem_Icc T] with p hp
    simp [F, extendByZero, Set.indicator_of_mem hp]
  refine Integrable.congr ?_ hFeq
  have hlt : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ < ∞ := by
    rw [lintegral_prod _ (hU.measurable.enorm.pow_const 2).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hU.sq_integrable
    refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
    simp only [extendByZero, Set.indicator_of_mem hv, le_refl]
  have hmem : MemLp F 2 μ := by
    refine ⟨hU.measurable.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  exact hmem.integrable one_le_two

/-- For almost every `s ∈ [0, T]`, `U_s` is integrable. -/
lemma InM2.ae_integrable [IsProbabilityMeasure P] {k : ℕ} {𝓕 : Filtration ℝ m0} {T : ℝ}
    {U : ℝ → Ω → Vec k}
    (hU : InM2 P 𝓕 T U) : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), Integrable (U s) P :=
  hU.integrable_prod.prod_left_ae

/-- The gradient of `v ↦ ⟨a - v, y⟩` is `-y`. -/
lemma gradient_inner_const_sub (a y v : Vec n) : gradient (fun v => ⟪a - v, y⟫_ℝ) v = -y := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  have h1 := ((innerSL ℝ y).hasFDerivAt (x := v)).neg.const_add ⟪a, y⟫_ℝ
  have e : (fun v => ⟪a - v, y⟫_ℝ) = fun v => ⟪a, y⟫_ℝ + -(innerSL ℝ y) v := by
    funext w; simp [real_inner_comm, sub_eq_add_neg, inner_add_right, inner_neg_right]
  have e2 : (InnerProductSpace.toDual ℝ (Vec n)) (-y) = -(innerSL ℝ y) := by
    ext w; simp [InnerProductSpace.toDual_apply_apply]
  rw [e, e2]
  exact h1

/-- The gradient of `v ↦ ⟨v - a, y⟩` is `y`. -/
lemma gradient_inner_sub_const (a y v : Vec n) : gradient (fun v => ⟪v - a, y⟫_ℝ) v = y := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  have h1 := ((innerSL ℝ y).hasFDerivAt (x := v)).sub_const ⟪a, y⟫_ℝ
  have e : (fun v => ⟪v - a, y⟫_ℝ) = fun v => (innerSL ℝ y) v - ⟪a, y⟫_ℝ := by
    funext w; simp [inner_sub_left, real_inner_comm]
  have e2 : (InnerProductSpace.toDual ℝ (Vec n)) y = innerSL ℝ y := by
    ext w; simp [InnerProductSpace.toDual_apply_apply]
  rw [e, e2]
  exact h1

/-- For `β = 0`, the second half of the drift of (5.8). -/
lemma csGenerator_b_sndHalf (γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (ω : Ω) (s : ℝ)
    (θ : Triple (n + n) (n + n) n) (μ : Measure (Triple (n + n) (n + n) n)) :
    sndHalf ((csGenerator Ω n 0 γ σ).b ω s θ μ)
      = (∫ θ', (sndHalf θ'.x - sndHalf θ.x) ∂μ) - (1 / (2 * γ)) • sndHalf θ.y := by
  simp [csGenerator, csKernel_zero]

/-- For `β = 0`, the second half of the driver of (5.8). -/
lemma csGenerator_f_sndHalf (γ : ℝ) (σ : Matrix (Fin n) (Fin n) ℝ) (ω : Ω) (s : ℝ)
    (θ : Triple (n + n) (n + n) n) (μ : Measure (Triple (n + n) (n + n) n)) :
    sndHalf ((csGenerator Ω n 0 γ σ).f ω s θ μ)
      = fstHalf θ.y + (∫ _θ', -sndHalf θ.y ∂μ) + (∫ θ', sndHalf θ'.y ∂μ)
        + (2 : ℝ) • (sndHalf θ.x - ∫ θ', sndHalf θ'.x ∂μ) := by
  simp only [csGenerator, sndHalf_pairVec, csKernel_zero, gradient_inner_const_sub,
    gradient_inner_sub_const]

section Reduction

variable [IsProbabilityMeasure P] {T γ : ℝ} {σ : Matrix (Fin n) (Fin n) ℝ}
  {S : BrownianSetting P n} {x0 v0 : Ω → Vec n} {X Y : ℝ → Ω → Vec (n + n)}
  {Z : ℝ → Ω → Mat (n + n) n}

omit [IsProbabilityMeasure P] in
lemma integral_law_tripleProcess {k l d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : ℝ → Ω → Vec k} {Y : ℝ → Ω → Vec l} {Z : ℝ → Ω → Mat l d}
    {𝓕 : Filtration ℝ m0} (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y)
    (hZ : IsItoIntegrand P 𝓕 T Z) {u : ℝ} (hu : u ∈ Icc 0 T) {φ : Triple k l d → F}
    (hφ : Continuous φ) :
    ∫ θ, φ θ ∂(law P (tripleProcess X Y Z u)) = ∫ ω, φ (tripleProcess X Y Z u ω) ∂P := by
  have hm : AEMeasurable (tripleProcess X Y Z u) P :=
    (Triple.continuous_mk.measurable.comp ((measurable_of_inM2 hX hu).prodMk
      ((measurable_of_inM2 hY hu).prodMk (measurable_of_isItoIntegrand hZ hu)))).aemeasurable
  exact integral_law hm hφ

lemma isProbabilityMeasure_law_tripleProcess {k l d : ℕ} {X : ℝ → Ω → Vec k}
    {Y : ℝ → Ω → Vec l} {Z : ℝ → Ω → Mat l d} {𝓕 : Filtration ℝ m0} (hX : InM2 P 𝓕 T X)
    (hY : InM2 P 𝓕 T Y) (hZ : IsItoIntegrand P 𝓕 T Z) {u : ℝ} (hu : u ∈ Icc 0 T) :
    IsProbabilityMeasure (law P (tripleProcess X Y Z u)) :=
  Measure.isProbabilityMeasure_map
    (Triple.continuous_mk.measurable.comp ((measurable_of_inM2 hX hu).prodMk
      ((measurable_of_inM2 hY hu).prodMk (measurable_of_isItoIntegrand hZ hu)))).aemeasurable

variable (hsol : SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z)
include hsol

/-- For `β = 0`, almost surely `Y¹_s = 0` for almost every `s ∈ [0, T]`. -/
lemma cs_Y1_ae_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), fstHalf (Y s ω) = 0 := by
  have hmeas : MeasurableSet {p : Ω × ℝ | fstHalf (extendByZero T Y p.2 p.1) = 0} :=
    measurableSet_eq_fun (continuous_fstHalf.measurable.comp hsol.Y_mem.measurable)
      measurable_const
  have h1 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      fstHalf (extendByZero T Y s ω) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    filter_upwards [ae_all_iff.2 fun i => cs_Y1_eq_zero hsol hs i] with ω hω
    ext i
    simpa [fstHalf, extendByZero, Set.indicator_of_mem hs] using hω i
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := volume.restrict (Icc (0 : ℝ) T)) hmeas).2 h1
  filter_upwards [h2] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsI
  simpa [extendByZero, Set.indicator_of_mem hsI] using hs


/-- For `β = 0`, `(V, Y², Z²)` of a solution of (5.8) solves `csReduced` with initial value
`v_0`. -/
theorem cs_reduction_solves :
    SolvesMVFBSDE S T v0 (csReduced Ω n γ σ) (fun t ω => sndHalf (X t ω))
      (fun t ω => sndHalf (Y t ω)) (fun t ω => lowerBlock (Z t ω)) := by
  set V : ℝ → Ω → Vec n := fun t ω => sndHalf (X t ω)
  set Y2 : ℝ → Ω → Vec n := fun t ω => sndHalf (Y t ω)
  set Z2 : ℝ → Ω → Mat n n := fun t ω => lowerBlock (Z t ω)
  have hV : InM2 P S.filtration T V := hsol.X_mem.map sndHalfL
  have hY2 : InM2 P S.filtration T Y2 := hsol.Y_mem.map sndHalfL
  have hZ2 : IsItoIntegrand P S.filtration T Z2 := hsol.Z_mem.map lowerBlockL
  have hσ' : IsItoIntegrand P S.filtration T fun s ω => (csReduced Ω n γ σ).σ ω s
      (tripleProcess V Y2 Z2 s ω) (law P (tripleProcess V Y2 Z2 s)) :=
    isItoIntegrand_const' (Mat.ofMatrix σ)
  have hVi := hV.ae_integrable
  have hY1 := cs_Y1_ae_ae hsol
  -- the drifts agree for almost every `s`
  have hb : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ ω,
      sndHalf (driftAt P (csGenerator Ω n 0 γ σ) X Y Z s ω)
        = driftAt P (csReduced Ω n γ σ) V Y2 Z2 s ω := by
    filter_upwards [hVi, ae_restrict_mem measurableSet_Icc] with s hs hsI ω
    simp only [driftAt, csGenerator_b_sndHalf, csReduced]
    rw [integral_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hsI
        (φ := fun θ => sndHalf θ.x - sndHalf (tripleProcess X Y Z s ω).x)
        ((continuous_sndHalf.comp Triple.continuous_x).sub continuous_const),
      integral_law_tripleProcess hV hY2 hZ2 hsI Triple.continuous_x]
    simp only [tripleProcess, Triple.x_mk, Triple.y_mk]
    rw [integral_sub hs (integrable_const _), integral_const, probReal_univ, one_smul]
  -- the drivers agree for almost every `s` when `Y¹_s = 0`
  have hf : ∀ s ∈ Icc (0 : ℝ) T, ∀ ω, fstHalf (Y s ω) = 0 →
      sndHalf (driverAt P (csGenerator Ω n 0 γ σ) X Y Z s ω)
        = driverAt P (csReduced Ω n γ σ) V Y2 Z2 s ω := by
    intro s hsI ω h0
    haveI := isProbabilityMeasure_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hsI
    simp only [driverAt, csGenerator_f_sndHalf, csReduced]
    rw [integral_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hsI
        (φ := fun θ => sndHalf θ.y) (continuous_sndHalf.comp Triple.continuous_y),
      integral_law_tripleProcess hsol.X_mem hsol.Y_mem hsol.Z_mem hsI
        (φ := fun θ => sndHalf θ.x) (continuous_sndHalf.comp Triple.continuous_x),
      integral_law_tripleProcess hV hY2 hZ2 hsI Triple.continuous_y,
      integral_law_tripleProcess hV hY2 hZ2 hsI Triple.continuous_x, integral_const,
      probReal_univ, one_smul]
    simp only [tripleProcess, Triple.x_mk, Triple.y_mk, h0, zero_add]
    rfl
  have hbint : ∀ᵐ ω ∂P, IntegrableOn
      (fun s => driftAt P (csReduced Ω n γ σ) V Y2 Z2 s ω) (Icc 0 T) := by
    filter_upwards [hsol.b_integrable] with ω h2
    refine (sndHalfL.integrable_comp h2).congr ?_
    filter_upwards [hb] with s hs
    exact hs ω
  have hfint : ∀ᵐ ω ∂P, IntegrableOn
      (fun s => driverAt P (csReduced Ω n γ σ) V Y2 Z2 s ω) (Icc 0 T) := by
    filter_upwards [hsol.f_integrable, hY1] with ω h2 h3
    refine (sndHalfL.integrable_comp h2).congr ?_
    filter_upwards [h3, ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact hf s hsI ω hs
  refine
    { X_mem := hV
      Y_mem := hY2
      Z_mem := hZ2
      σ_mem := hσ'
      b_integrable := hbint
      f_integrable := hfint
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · filter_upwards [hsol.forward t ht, hsol.b_integrable] with ω h1 h2
    change sndHalf (X t ω) = _
    have hcomm := (sndHalfL.integral_comp_comm (h2.mono_set (Icc_subset_Icc le_rfl ht.2))).symm
    simp only [sndHalfL_apply] at hcomm
    rw [h1, ← sndHalfL_apply, map_add, map_add, sndHalfL_apply, sndHalfL_apply, sndHalfL_apply,
      hcomm]
    congr 1
    · congr 1
      · simp [csInit]
      · refine integral_congr_ae ?_
        have := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hb
        filter_upwards [this] with s hs
        exact hs ω
    · exact S.sndHalf_itoIntegral hsol.σ_mem hσ' (fun s ω i j => by
        simp [csGenerator, csReduced, csDiffusion, Mat.ofMatrix, -Fin.natAdd_eq_addNat]) t ω
  · filter_upwards [hsol.backward t ht, hsol.f_integrable, hY1] with ω h1 h2 h3
    change sndHalf (Y t ω) = _
    have hcomm := (sndHalfL.integral_comp_comm (h2.mono_set (Icc_subset_Icc ht.1 le_rfl))).symm
    simp only [sndHalfL_apply] at hcomm
    rw [h1, ← sndHalfL_apply, map_sub, map_add, map_sub, sndHalfL_apply, sndHalfL_apply,
      sndHalfL_apply, sndHalfL_apply, hcomm,
      S.sndHalf_itoIntegral hsol.Z_mem hZ2 (fun s ω i j => rfl) T ω,
      S.sndHalf_itoIntegral hsol.Z_mem hZ2 (fun s ω i j => rfl) t ω]
    congr 2
    · have hXT : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
      simp only [csGenerator, csReduced, sndHalf_pairVec]
      rw [integral_law (measurable_of_inM2 hsol.X_mem hXT).aemeasurable continuous_sndHalf,
        integral_law (measurable_of_inM2 hV hXT).aemeasurable (φ := fun x => x) continuous_id]
    · refine integral_congr_ae ?_
      have := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht.1 le_rfl) h3
      filter_upwards [this, ae_restrict_mem measurableSet_Icc] with s hs hsI
      exact hf s ⟨ht.1.trans hsI.1, hsI.2⟩ ω hs
end Reduction
end MVFBSDE
