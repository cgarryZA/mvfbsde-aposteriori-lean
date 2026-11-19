/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Real.Cardinality
import MVFBSDEContinuous.PaperSpec.UniqueAlongSol
import MVFBSDEContinuous.Acceptance.UniqueNoMeas
import MVFBSDEContinuous.Acceptance.WellPosedPrinted

/-!
# Two solutions of (1.1) with a drift that is not jointly measurable, under CH

Under the continuum hypothesis there is a Sierpiński set `R ⊆ ℝ × ℝ`: every section
`{s | (u, s) ∈ R}` is countable and every section `{u | (u, s) ∉ R}` is countable
(`exists_sierpinski`). With `U` an `𝓕₀`-measurable random variable whose law has no atoms, take,
in dimension one on `[0, 1]`,
`b(ω, s, θ) = -y` if `(U(ω), s) ∈ R` and `b(ω, s, θ) = y` otherwise, `σ = -z`, `f = 0`,
`g(x) = x`. At each time `s`, `b(·, s, θ) = -y` almost surely, so (H.1) holds with `G = 1`,
`α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1`, and the coefficients are adapted; along each path,
`b(ω, s, θ) = y` at almost every `s`, so for every `c` the triple `X_t = c t`, `Y ≡ c`, `Z = 0`
solves (1.1). Hence `fbsde_unique_alongSol` and `fbsde_unique_printed_alongSol` are false under
the continuum hypothesis (`fbsde_unique_alongSol_false_of_CH`,
`fbsde_unique_printed_alongSol_false_of_CH`); the continuum hypothesis being consistent, neither
is a theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open LevyStochCalc.Brownian.Multidim
open scoped ENNReal InnerProductSpace

namespace MVFBSDE.Acceptance

namespace UniqueAlongSolCH

section Sierpinski

/-- **A Sierpiński set under the continuum hypothesis.** If `𝔠 = ℵ₁`, there is `R ⊆ ℝ × ℝ` whose
sections `{s | (u, s) ∈ R}` are all countable and whose sections `{u | (u, s) ∉ R}` are all
countable. -/
theorem exists_sierpinski (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ R : Set (ℝ × ℝ), (∀ u, {s | (u, s) ∈ R}.Countable) ∧ ∀ s, {u | (u, s) ∉ R}.Countable := by
  have hc : Cardinal.mk ℝ = Cardinal.mk (Cardinal.aleph 1).ord.ToType := by
    rw [Cardinal.mk_real, hCH, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have hIio : ∀ i : (Cardinal.aleph 1).ord.ToType, (Set.Iio i).Countable := by
    intro i
    have h := Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType, Cardinal.lt_aleph_one_iff] at h
    exact Cardinal.le_aleph0_iff_set_countable.1 h
  refine ⟨{p | e p.2 < e p.1}, fun u => ?_, fun s => ?_⟩
  · exact (hIio (e u)).preimage e.injective
  · have h : {u | (u, s) ∉ {p : ℝ × ℝ | e p.2 < e p.1}} = e ⁻¹' Set.Iic (e s) := by
      ext u
      simp
    rw [h, ← Set.Iio_insert]
    exact ((hIio (e s)).insert (e s)).preimage e.injective

end Sierpinski

section Construction

set_option linter.unusedSectionVars false

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (R : Set (ℝ × ℝ)) (U : Ω → ℝ)

open scoped Classical in
/-- The generator `b = -y` on `{(U, s) ∈ R}` and `b = y` off it, `σ = -z`, `f = 0`, `g(x) = x`. -/
def gen : Generator Ω 1 1 1 where
  b ω s θ _ := if (U ω, s) ∈ R then -θ.y else θ.y
  σ _ _ θ _ := -θ.z
  f _ _ _ _ := 0
  g _ x _ := x

/-- The forward component `X_t = c t e₁` of the solution with `Y ≡ c e₁`. -/
def solX (c t : ℝ) (_ : Ω) : Vec 1 := (c * t) • unitVec

/-- The hypotheses on `R`: its sections in `s` are countable, its complement's sections in `u`
are countable. -/
structure Sierpinski (R : Set (ℝ × ℝ)) : Prop where
  path : ∀ u, {s | (u, s) ∈ R}.Countable
  time : ∀ s, {u | (u, s) ∉ R}.Countable

/-- The hypotheses on `U`: `𝓕₀`-measurable, with `P(U ∈ C) = 0` for every countable `C`. -/
structure Spread (S : BrownianSetting P 1) (U : Ω → ℝ) : Prop where
  measurable : Measurable[S.initial] U
  null : ∀ C : Set ℝ, C.Countable → P (U ⁻¹' C) = 0

variable {R U}

lemma measurableSet_section (hR : Sierpinski R) (t : ℝ) : MeasurableSet {u | (u, t) ∈ R} := by
  have h : {u | (u, t) ∈ R} = {u | (u, t) ∉ R}ᶜ := by ext u; simp
  rw [h]
  exact (hR.time t).measurableSet.compl

lemma measurable_b_at (hR : Sierpinski R) {m : MeasurableSpace Ω} (hU : Measurable[m] U)
    (t : ℝ) (μ : Measure (Triple 1 1 1)) :
    Measurable[m.prod inferInstance] fun p : Ω × Triple 1 1 1 => (gen R U).b p.1 t p.2 μ := by
  have hs : MeasurableSet[m.prod inferInstance] {p : Ω × Triple 1 1 1 | (U p.1, t) ∈ R} :=
    (measurableSet_section hR t).preimage (hU.comp (@measurable_fst _ _ m _))
  exact Measurable.ite hs (Triple.continuous_y.measurable.comp (@measurable_snd _ _ m _)).neg
    (Triple.continuous_y.measurable.comp (@measurable_snd _ _ m _))

lemma ae_b_eq (hR : Sierpinski R) (hU : ∀ C : Set ℝ, C.Countable → P (U ⁻¹' C) = 0) (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ θ μ, (gen R U).b ω t θ μ = -θ.y := by
  have h : ∀ᵐ ω ∂P, (U ω, t) ∈ R := by
    rw [ae_iff]
    exact hU _ (hR.time t)
  filter_upwards [h] with ω hω θ μ
  simp [gen, hω]

lemma ae_b_eq_path (hR : Sierpinski R) (ω : Ω) :
    ∀ᵐ s ∂volume, ∀ θ μ, (gen R U).b ω s θ μ = θ.y := by
  have h : ∀ᵐ s ∂volume, (U ω, s) ∉ R := by
    rw [ae_iff]
    simpa using (hR.path (U ω)).measure_zero volume
  filter_upwards [h] with s hs θ μ
  simp [gen, hs]

lemma gen_monotone (hR : Sierpinski R) (hU : ∀ C : Set ℝ, C.Countable → P (U ⁻¹' C) = 0) :
    MonotonicityH1 P 1 (gen R U) 1 0 1 0 where
  constants := monotonicityConstants_terminal
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    have e := ae_b_eq hR hU t
    have h1 : ∀ (A B : Ω → Triple 1 1 1) (μ ν : Measure (Triple 1 1 1)) (V : Ω → Vec 1),
        (∫ ω, ⟪(gen R U).b ω t (A ω) μ - (gen R U).b ω t (B ω) ν, V ω⟫_ℝ ∂P)
          = ∫ ω, ⟪(B ω).y - (A ω).y, V ω⟫_ℝ ∂P := fun A B μ ν V =>
      integral_congr_ae (e.mono fun ω hω => by dsimp only; rw [hω, hω, neg_sub_neg])
    dsimp only
    rw [h1]
    simp only [gen, Triple.y_mk, Triple.z_mk, Matrix.transpose_one, toEuclideanLin_one_apply,
      Mat.leftMul_one, neg_sub_neg]
    have hY : ∀ ω, ⟪Y₂ ω - Y₁ ω, Y₁ ω - Y₂ ω⟫_ℝ = -‖Y₁ ω - Y₂ ω‖ ^ 2 := fun ω => by
      rw [← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    have hZ : ∀ ω, ⟪Z₂ ω - Z₁ ω, Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2 := fun ω => by
      rw [← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hY, hZ, integral_neg, neg_zero, zero_add, inner_zero_left, integral_zero]
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [gen, zero_mul, toEuclideanLin_one_apply]
    exact integral_nonneg fun ω => real_inner_self_nonneg

lemma gen_lipschitz : LipschitzH1 P 1 (gen R U) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := Triple.norm_y_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      by_cases h : (U ω, t) ∈ R
      · simp only [gen, h, if_true, neg_sub_neg, norm_sub_rev (θ₂.y), Triple.y_sub] at *
        linarith
      · simp only [gen, h, if_false, Triple.y_sub] at *
        linarith
    · have := Triple.norm_z_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [gen, neg_sub_neg, norm_sub_rev (θ₂.z), Triple.z_sub] at *
      linarith
    · have := hW μ₁ μ₂
      simp only [gen, sub_self, norm_zero]
      positivity
    · have := hW ν₁ ν₂
      simp only [gen]
      linarith

variable {S : BrownianSetting P 1}

lemma measurable_restrict_filtration (hU : Spread S U) (t : ℝ) :
    Measurable[(S.restrict 1).filtration t] U :=
  hU.measurable.mono ((S.restrict 1).initial_le_filtration t) le_rfl

lemma measurable_U (hU : Spread S U) : Measurable U :=
  hU.measurable.mono S.initial_le le_rfl

lemma gen_b_origin (ω : Ω) (t : ℝ) : (gen R U).b ω t 0 (Measure.dirac 0) = 0 := by
  have hy0 : (0 : Triple 1 1 1).y = 0 := rfl
  simp [gen, hy0]

lemma gen_σ_origin (ω : Ω) (t : ℝ) : (gen R U).σ ω t 0 (Measure.dirac 0) = 0 := by
  have hz0 : (0 : Triple 1 1 1).z = 0 := rfl
  simp [gen, hz0]

theorem gen_assumptionH1 (hR : Sierpinski R) (hU : Spread S U) :
    AssumptionH1 P (S.restrict 1).filtration 1 0 (gen R U) 1 0 1 0 1 where
  measurable :=
    { b := fun t _ μ _ => measurable_b_at hR (measurable_U hU) t μ
      σ := fun _ _ _ _ => (Triple.continuous_z.measurable.comp measurable_snd).neg
      f := fun _ _ _ _ => measurable_const
      g := fun _ _ => measurable_snd }
  monotone := gen_monotone hR hU.null
  lipschitz := gen_lipschitz
  integrable :=
    { init := memL2At_zero
      coeff :=
        { b := fun t _ => by
            simp only [gen_b_origin]
            exact memL2At_zero
          σ := fun t _ => by
            simp only [gen_σ_origin]
            exact memL2At_zero
          f := fun _ _ => memL2At_zero
          g := memL2At_zero } }

theorem gen_isAdapted (hR : Sierpinski R) (hU : Spread S U) :
    (gen R U).IsAdapted (S.restrict 1).filtration 1 where
  b t _ μ _ := measurable_b_at hR (measurable_restrict_filtration hU t) t μ
  σ t _ _ _ := (Triple.continuous_z.measurable.comp
    (@measurable_snd _ _ ((S.restrict 1).filtration t) _)).neg
  f _ _ _ _ := measurable_const
  g _ _ := @measurable_snd _ _ ((S.restrict 1).filtration 1) _

theorem gen_sigmaMeasurableW2 : (gen R U).SigmaMeasurableW2 1 := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 1).indicator (fun _ => -q.2.1.z) q.1.2
  have h : (fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
      (Set.Icc 0 1).indicator (fun _ => -q.2.1.z) q.1.2) =
      {q | q.1.2 ∈ Set.Icc 0 1}.indicator fun q => -q.2.1.z := by
    funext q
    simp only [Set.indicator, Set.mem_setOf_eq]
  rw [h]
  refine Measurable.indicator ?_ (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst))
  exact (Triple.continuous_z.measurable.comp (measurable_fst.comp measurable_snd)).neg

theorem inM2_b_origin :
    InM2 P (S.restrict 1).filtration 1 fun t ω => (gen R U).b ω t 0 (Measure.dirac 0) := by
  simp only [gen_b_origin]
  exact Bridges.inM2_const 0

theorem inM2_σ_origin :
    InM2 P (S.restrict 1).filtration 1 fun t ω => (gen R U).σ ω t 0 (Measure.dirac 0) := by
  simp only [gen_σ_origin]
  exact Bridges.inM2_const 0

theorem inM2_f_origin :
    InM2 P (S.restrict 1).filtration 1 fun t ω => (gen R U).f ω t 0 (Measure.dirac 0) :=
  Bridges.inM2_const 0

lemma inM2_solX {c : ℝ} (hc : |c| ≤ 1) : InM2 P S.filtration 1 (solX (Ω := Ω) c) where
  adapted _ _ := stronglyMeasurable_const
  measurable := by
    rw [extendByZero_eq_indicator]
    exact (((measurable_const.mul measurable_id).comp measurable_snd).smul_const _).indicator
      (measurableSet_snd_Icc 1)
  sq_integrable := by
    calc ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, ‖solX (Ω := Ω) c s ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ _ : Ω, ∫⁻ _ in Set.Icc (0 : ℝ) 1, 1 ∂volume ∂P := by
          refine lintegral_mono fun ω => setLIntegral_mono measurable_const fun s hs => ?_
          rw [solX, enorm_smul_unitVec, Real.enorm_eq_ofReal_abs]
          refine pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 ?_)
          rw [abs_mul]
          have hs' : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
          nlinarith [abs_nonneg c, abs_nonneg s]
      _ < ∞ := by
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul,
            measure_univ, mul_one]
          exact ENNReal.ofReal_lt_top

lemma sigma_along (c : ℝ) :
    (fun s ω => (gen R U).σ ω s (tripleProcess (solX c) (fun _ _ => c • unitVec)
      (fun _ _ => (0 : Mat 1 1)) s ω) (law P (tripleProcess (solX (Ω := Ω) c)
        (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s))) = fun _ _ => 0 := by
  funext s ω
  simp [gen, tripleProcess]

lemma ae_b_along (hR : Sierpinski R) (c : ℝ) (ω : Ω) :
    ∀ᵐ s ∂volume, (gen R U).b ω s (tripleProcess (solX c) (fun _ _ => c • unitVec)
      (fun _ _ => (0 : Mat 1 1)) s ω) (law P (tripleProcess (solX (Ω := Ω) c)
        (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s)) = c • unitVec := by
  filter_upwards [ae_b_eq_path hR ω] with s hs
  rw [hs]
  simp [tripleProcess]

/-- For each `c` with `|c| ≤ 1`, `(c t e₁, c e₁, 0)` solves (1.1) on `[0, 1]`. -/
theorem solves (hR : Sierpinski R) {c : ℝ} (hc : |c| ≤ 1) :
    SolvesMVFBSDE S 1 0 (gen R U) (solX c) (fun _ _ => c • unitVec)
      (fun _ _ => (0 : Mat 1 1)) := by
  have hσmem : IsItoIntegrand P S.filtration 1 fun s ω => (gen R U).σ ω s
      (tripleProcess (solX c) (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (solX c) (fun _ _ => c • unitVec)
        (fun _ _ => (0 : Mat 1 1)) s)) := by
    rw [sigma_along]; exact isItoIntegrand_zero _ _
  have hZmem : IsItoIntegrand P S.filtration 1 fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1) :=
    isItoIntegrand_zero _ _
  have hint : ∀ ω t, (∫ s in Set.Icc 0 t, (gen R U).b ω s (tripleProcess (solX c)
      (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s ω) (law P (tripleProcess (solX c)
        (fun _ _ => c • unitVec) (fun _ _ => (0 : Mat 1 1)) s)))
      = ∫ s in Set.Icc 0 t, c • unitVec :=
    fun ω t => integral_congr_ae (ae_restrict_of_ae (ae_b_along hR c ω))
  refine
    { X_mem := inM2_solX hc
      Y_mem := Bridges.inM2_const _
      Z_mem := hZmem
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω =>
        (integrableOn_const (by simp)).congr_fun_ae
          (ae_restrict_of_ae ((ae_b_along hR c ω).mono fun s hs => hs.symm))
      f_integrable := ae_of_all _ fun ω => by
        simp only [gen]
        exact integrableOn_zero
      forward := fun t ht => ?_
      backward := fun t ht => ?_ }
  · filter_upwards [itoIntegral_ae_zero S hσmem
      (fun s ω => congrFun (congrFun (sigma_along c) s) ω) t] with ω hω
    rw [hω, hint, setIntegral_const, Real.volume_real_Icc_of_le ht.1, sub_zero, solX, smul_smul,
      mul_comm t c]
    simp
  · filter_upwards [itoIntegral_ae_zero S hZmem (fun _ _ => rfl) t,
      itoIntegral_ae_zero S hZmem (fun _ _ => rfl) 1] with ω ht' hT'
    rw [ht', hT']
    simp [gen, solX]

/-- Under `Sierpinski R`, `(0, 0, 0)` and `(t e₁, e₁, 0)` are solutions of (1.1) for `gen R U`
on `[0, 1]` in `PaperSolutionAE`. -/
theorem two_solutions (hR : Sierpinski R) :
    PaperSolutionAE (S.restrict 1) 0 (gen R U) (solX 0) (fun _ _ => (0 : ℝ) • unitVec)
        (fun _ _ => (0 : Mat 1 1)) ∧
      PaperSolutionAE (S.restrict 1) 0 (gen R U) (solX 1) (fun _ _ => (1 : ℝ) • unitVec)
        (fun _ _ => (0 : Mat 1 1)) := by
  have hsol : ∀ c : ℝ, |c| ≤ 1 →
      PaperSolutionAE (S.restrict 1) 0 (gen R U) (solX c) (fun _ _ => c • unitVec)
        (fun _ _ => (0 : Mat 1 1)) := fun c hc =>
    (paperSolution_iff.2 (solves (S := S) hR hc).restrict.solvesMVFBSDEOnM2).paperSolutionAE
  exact ⟨hsol 0 (by simp), hsol 1 (by simp)⟩

end Construction

section Setting

/-- The finite-horizon setting on `(ℝ, 𝒩(0, 1))` with horizon `0`, the zero motion and the Borel
initial σ-algebra. -/
def zeroOn : Bridges.BrownianSettingOn (gaussianReal 0 1) 0 1 where
  W _ _ _ := 0
  isBrownian _ :=
    { measurable := fun _ _ => measurable_const
      joint_measurable := measurable_const
      initial_zero := ae_of_all _ fun _ => rfl
      increment_gaussian := fun _ _ hs hst ht =>
        absurd (hs.trans_lt (hst.trans_le ht)) (lt_irrefl 0)
      continuous_paths := ae_of_all _ fun _ => continuousOn_const
      indep_increment := fun _ _ hs hst ht =>
        absurd (hs.trans_lt (hst.trans_le ht)) (lt_irrefl 0) }
  indep_components := iIndepFun.of_subsingleton
  initial := inferInstance
  initial_le := le_rfl
  indep_initial := by
    simp only [MeasurableSpace.comap_const, iSup_bot]
    exact indep_bot_right _

/-- A setting carrying a `U` as in `Spread`: `ℝ × Ω'` with `U(u, ω') = u`, `u` of law `𝒩(0, 1)`
and `𝓕₀`-measurable, and a Brownian motion on `Ω'`. -/
theorem exists_spread :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1) (U : Ω → ℝ), Spread S U := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} 1
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine ⟨ℝ × Ω', inferInstance, _, inferInstance, zeroOn.extend le_rfl B, Prod.fst,
    ⟨?_, fun C hC => ?_⟩⟩
  · exact comap_measurable Prod.fst
  · rw [show (Prod.fst : ℝ × Ω' → ℝ) ⁻¹' C = C ×ˢ Set.univ by ext; simp, Measure.prod_prod,
      hC.measure_zero, zero_mul]

/-- The counterexample of `fbsde_unique_alongSol_false_of_CH`: under the continuum hypothesis,
(H.1) with `G = 1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1`; adapted coefficients; `σ` jointly
measurable; `b, σ, f (·, ·, 0, δ₀) = 0 ∈ ℳ²`; two solutions of (1.1) in `PaperSolutionAE` whose
`Y` differ at every time. -/
theorem fbsde_unique_alongSol_false_setting (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1) (gen : Generator Ω 1 1 1) (X X' : ℝ → Ω → Vec 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 gen 1 0 1 0 1 ∧
      gen.IsAdapted (S.restrict 1).filtration 1 ∧ gen.SigmaMeasurableW2 1 ∧
      InM2 P (S.restrict 1).filtration 1 (fun t ω => gen.b ω t 0 (Measure.dirac 0)) ∧
      InM2 P (S.restrict 1).filtration 1 (fun t ω => gen.σ ω t 0 (Measure.dirac 0)) ∧
      InM2 P (S.restrict 1).filtration 1 (fun t ω => gen.f ω t 0 (Measure.dirac 0)) ∧
      PaperSolutionAE (S.restrict 1) 0 gen X (fun _ _ => 0) (fun _ _ => 0) ∧
      PaperSolutionAE (S.restrict 1) 0 gen X' (fun _ _ => unitVec) (fun _ _ => 0) := by
  obtain ⟨R, hR1, hR2⟩ := exists_sierpinski hCH
  have hR : Sierpinski R := ⟨hR1, hR2⟩
  obtain ⟨Ω, _, P, _, S, U, hU⟩ := exists_spread
  obtain ⟨h0, h1⟩ := two_solutions (S := S) (U := U) hR
  simp only [zero_smul, one_smul] at h0 h1
  exact ⟨Ω, _, P, _, S, gen R U, solX 0, solX 1, gen_assumptionH1 hR hU, gen_isAdapted hR hU,
    gen_sigmaMeasurableW2, inM2_b_origin, inM2_σ_origin, inM2_f_origin, h0, h1⟩

/-- **Under the continuum hypothesis, `fbsde_unique_alongSol` is false.** -/
theorem fbsde_unique_alongSol_false_of_CH (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬ PaperSpec.fbsde_unique_alongSol := by
  obtain ⟨Ω, _, P, _, S, gen, X, X', hH, hAd, hσ, hb0, -, -, h0, h1⟩ :=
    fbsde_unique_alongSol_false_setting hCH
  intro h
  obtain ⟨-, hY, -⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P (S.restrict 1) 0 gen
    1 0 1 0 1 hH hAd hσ hb0 _ _ _ _ _ _ h0 h1
  obtain ⟨ω, hω⟩ := (hY 0 ⟨le_rfl, zero_le_one⟩).exists
  have := congrArg (fun v : Vec 1 => v 0) hω
  simp [unitVec] at this

/-- **Under the continuum hypothesis, `fbsde_unique_printed_alongSol` is false.** -/
theorem fbsde_unique_printed_alongSol_false_of_CH
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬ PaperSpec.fbsde_unique_printed_alongSol := by
  obtain ⟨Ω, _, P, _, S, gen, X, X', hH, hAd, hσ, hb0, hσ0, hf0, h0, h1⟩ :=
    fbsde_unique_alongSol_false_setting hCH
  intro h
  obtain ⟨-, hY, -⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P (S.restrict 1) 0 gen
    1 0 1 0 1 hH.toPrinted hAd hσ hb0 hσ0 hf0 _ _ _ _ _ _ h0 h1
  obtain ⟨ω, hω⟩ := (hY 0 ⟨le_rfl, zero_le_one⟩).exists
  have := congrArg (fun v : Vec 1 => v 0) hω
  simp [unitVec] at this

end Setting

end UniqueAlongSolCH

end MVFBSDE.Acceptance
