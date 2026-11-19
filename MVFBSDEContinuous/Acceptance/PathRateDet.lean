/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.PathRateDet
import MVFBSDEContinuous.Acceptance.PathRateDetProfile
import MVFBSDEContinuous.Acceptance.PathRateDetIto
import MVFBSDEContinuous.Acceptance.ContLinearM2
import MVFBSDEContinuous.Acceptance.ContLinearDecoupled
import MVFBSDEContinuous.Acceptance.Section4HorizonWitnesses

/-!
# Remark 4.1: the first-order rate fails for deterministic coefficients

Remark 4.1 (the same number in the journal version) states that `R_π(X, Y, Z) = O(τ_N)` under
(H.1) and (H.2) when `b` and `σ` are independent of `Z` and of its law. This fails also for
deterministic coefficients (`PaperSpec.rmkR_rate_cited_deterministic`), on the completed Wiener
space in dimension one with `T = 1`.

The generator `pdGenerator` has `b = 0`, the time-dependent diffusion `σ(t) = s(t) / (2 - t)`,
`f(t, θ, μ) = x` and `g(x, ν) = x`, with the continuous profile `s` of `PathRateDetProfile`. It
satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, `L = 1`, its coefficients are
deterministic and adapted, it satisfies (H.2) with the modulus of continuity of `σ` on `[0, 1]`,
and `b`, `σ` read neither `z` nor any law. With `ξ₀ = 0` the triple `X_t = ∫_0^t σ dW`,
`Y_t = ∫_0^t s dW - ∫_0^t X_r dr` and the deterministic `Z_t = s(t) I_1` solves (1.1)
(`pdSolution_solves`); the backward equation rests on `∫_0^1 s dW = X_1 + ∫_0^1 X_r dr`
(`pd_itoIntegral_eq`). On the grid of `N_k = 2^{4k+4}` steps, `Z` is at squared `L²` distance at
least `2^{k-1} τ_{N_k}` from the step processes (`le_pathRegularity_pd`), so `R_π / τ_N` is
unbounded.

(H.2) asks of `σ` only a modulus of continuity in time; the cited theorem assumes `σ` to be
`1/2`-Hölder in time, and a `1/2`-Hölder `Z` would have `R_π = O(τ_N)` in its `Z` part.

* `pdSigma`, `pdGenerator`, `pdX`, `pdY`: the counterexample.
* `rmkR_rate_cited_deterministic_false`: the refutation;
  `rmkR_rate_cited_deterministic_false_setting`: the counterexample lies inside the standing
  assumptions of the paper and has deterministic coefficients.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace MVFBSDE.Acceptance

/-! ### The diffusion `σ(t) = s(t) / (2 - t)` -/

/-- The diffusion profile `σ(t) = s(t) / (2 - t)`. -/
def pdSigma (t : ℝ) : ℝ := pdProfile t / (2 - t)

lemma measurable_pdSigma : Measurable pdSigma :=
  measurable_pdProfile.div (measurable_const.sub measurable_id)

lemma continuousOn_pdSigma : ContinuousOn pdSigma (Icc 0 1) :=
  continuous_pdProfile.continuousOn.div (by fun_prop) fun t ht => by linarith [ht.2]

/-- `s(t) = (2 - t) σ(t)` on `[0, 1]`. -/
lemma pdProfile_eq {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : pdProfile v = (2 - v) * pdSigma v := by
  have : (2 - v) ≠ 0 := by linarith [hv.2]
  rw [pdSigma]
  field_simp

/-! ### The generator -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The generator in dimension one with `b = 0`, `σ(t, θ, μ) = σ(t) I_1`, `f(t, θ, μ) = x` and
`g(x, ν) = x`. -/
def pdGenerator : Generator Ω 1 1 1 where
  b _ _ _ _ := 0
  σ _ t _ _ := pdSigma t • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

lemma pdGenerator_isMeasurable (T : ℝ) :
    (pdGenerator (Ω := Ω)).IsMeasurable (m0 := ‹MeasurableSpace Ω›) T where
  b _ _ _ _ := measurable_const
  σ _ _ _ _ := measurable_const
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

lemma pdGenerator_isAdapted (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    (pdGenerator (Ω := Ω)).IsAdapted 𝓕 T where
  b _ _ _ _ := measurable_const
  σ _ _ _ _ := measurable_const
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := @measurable_snd _ _ (𝓕 T) _

omit [MeasurableSpace Ω] in
lemma pdGenerator_deterministic : PaperSpec.CoeffDeterministic (pdGenerator (Ω := Ω)) :=
  ⟨fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩

omit [IsProbabilityMeasure P] in
lemma pdGenerator_monotone (T : ℝ) :
    MonotonicityH1 P T (pdGenerator (Ω := Ω)) 1 1 0 1 where
  constants := monotonicityConstants_rc
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [pdGenerator, Triple.x_mk, Matrix.transpose_one, toEuclideanLin_one_apply,
      Mat.leftMul_one, sub_self, inner_zero_left, integral_zero, zero_add]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hX, integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [pdGenerator, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

omit [IsProbabilityMeasure P] in
lemma pdGenerator_lipschitz (T : ℝ) : LipschitzH1 P T (pdGenerator (Ω := Ω)) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := hW μ₁ μ₂
      simp only [pdGenerator, sub_self, norm_zero]
      positivity
    · have := hW μ₁ μ₂
      simp only [pdGenerator, sub_self, norm_zero]
      positivity
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [pdGenerator, Triple.x_sub] at *
      linarith
    · have := hW ν₁ ν₂
      simp only [pdGenerator]
      linarith

lemma pdGenerator_integrable (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    IntegrabilityH1 P 𝓕 T 0 (pdGenerator (Ω := Ω)) where
  init := memL2At_zero
  coeff :=
    { b := fun _ _ => memL2At_zero
      σ := fun _ _ => ⟨stronglyMeasurable_const, memLp_const _⟩
      f := fun _ _ => by simpa [pdGenerator] using (memL2At_zero (P := P) (m := 𝓕 _)
        (E := Vec 1))
      g := by simpa [pdGenerator] using (memL2At_zero (P := P) (m := 𝓕 T) (E := Vec 1)) }

/-- `pdGenerator` satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, `L = 1` and the
initial value `ξ₀ = 0`. -/
theorem pdGenerator_assumptionH1 (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T 0 (pdGenerator (Ω := Ω)) 1 1 0 1 1 where
  measurable := pdGenerator_isMeasurable T
  monotone := pdGenerator_monotone T
  lipschitz := pdGenerator_lipschitz T
  integrable := pdGenerator_integrable 𝓕 T

omit [IsProbabilityMeasure P] in
/-- `pdGenerator` satisfies (H.2) on `[0, 1]` with the modulus of continuity of `σ` on
`[0, 1]`. -/
lemma pdGenerator_timeRegularity :
    TimeRegularity P 1 (pdGenerator (Ω := Ω)) (pdModulus pdSigma) := by
  obtain ⟨hm, h0, hc⟩ := pdModulus_spec continuousOn_pdSigma
  refine ⟨hm, h0, hc, ae_of_all _ fun ω t ht s hs θ μ _ => ⟨?_, ?_, ?_⟩⟩
  · simp [pdGenerator]
  · have e : (pdGenerator (Ω := Ω)).σ ω t θ μ - (pdGenerator (Ω := Ω)).σ ω s θ μ
        = (pdSigma t - pdSigma s) • Mat.identity 1 := by
      simp only [pdGenerator, sub_smul]
    rw [e, rc_enorm_smul_identity]
    exact enorm_sub_le_pdModulus _ ht hs
  · simp [pdGenerator]

omit [MeasurableSpace Ω] in
/-- The drift and the diffusion of `pdGenerator` read neither the state nor the law. -/
lemma pdGenerator_freeOfZ (T : ℝ) : PaperSpec.DriftDiffusionFreeOfZ T (pdGenerator (Ω := Ω)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-! ### The solution -/

variable (S : BrownianSetting P 1)

lemma isItoIntegrand_pdSigma : IsItoIntegrand P S.filtration 1 (pdDet (Ω := Ω) pdSigma) :=
  isItoIntegrand_pdDet S measurable_pdSigma continuousOn_pdSigma

lemma isItoIntegrand_pdProfile : IsItoIntegrand P S.filtration 1 (pdDet (Ω := Ω) pdProfile) :=
  isItoIntegrand_pdDet S measurable_pdProfile continuous_pdProfile.continuousOn

/-- The forward component `X_t = ∫_0^t σ dW`, a right-continuous adapted version. -/
def pdX : ℝ → Ω → Vec 1 := pdVersion S (isItoIntegrand_pdSigma S)

/-- The backward component `Y_t = ∫_0^t s dW - ∫_0^t X_r dr`, with a right-continuous adapted
version of the Itô integral. -/
def pdY (t : ℝ) (ω : Ω) : Vec 1 :=
  pdVersion S (isItoIntegrand_pdProfile S) t ω - ∫ r in Icc (0 : ℝ) t, pdX S r ω

lemma inM2_pdX : InM2 P S.filtration 1 (pdX S) := inM2_pdVersion _

lemma inM2_pdY : InM2 P S.filtration 1 (pdY S) := by
  have hR : ∀ t : ℝ, t ≤ 1 → (S.restrict 1).filtration t = S.filtration t :=
    fun t ht => S.restrict_filtration 1 ht
  have h1 : InM2 P (S.restrict 1).filtration 1 (pdX S) :=
    (inM2_pdX S).congr_filtration fun t ht => hR t ht
  have h2 := (ContStep.inM2_setIntegral (S.restrict 1) zero_le_one h1).congr_filtration
    (𝓖 := S.filtration) fun t ht => (hR t ht).symm
  exact (inM2_pdVersion (isItoIntegrand_pdProfile S)).sub' h2

/-- `X`, `Y` and `Z_t = s(t) I_1` solve (1.1) for `pdGenerator` with `ξ₀ = 0` on `[0, 1]`. -/
theorem pdSolution_solves :
    SolvesMVFBSDE S 1 0 (pdGenerator (Ω := Ω)) (pdX S) (pdY S) (pdDet pdProfile) where
  X_mem := inM2_pdX S
  Y_mem := inM2_pdY S
  Z_mem := isItoIntegrand_pdProfile S
  σ_mem := isItoIntegrand_pdSigma S
  b_integrable := ae_of_all _ fun _ => integrableOn_zero
  f_integrable := by
    filter_upwards [pd_ae_integrableOn (inM2_pdX S)] with ω hω
    simpa [pdGenerator, tripleProcess, Triple.x_mk] using hω
  forward t ht := by
    filter_upwards [(pdVersion_spec (isItoIntegrand_pdSigma S)).2.2 t ht] with ω hω
    simp only [pdGenerator, Pi.zero_apply, integral_zero, zero_add]
    exact hω
  backward t ht := by
    have hσc := continuousOn_pdSigma
    have hsc := continuous_pdProfile.continuousOn (s := Icc (0 : ℝ) 1)
    filter_upwards [(pdVersion_spec (isItoIntegrand_pdProfile S)).2.2 t ht,
      pd_itoIntegral_eq (isItoIntegrand_pdSigma S) (isItoIntegrand_pdProfile S) hσc hsc
        fun v hv => pdProfile_eq hv,
      pd_ae_integrableOn (inM2_pdX S)] with ω h1 h2 hint
    simp only [pdGenerator, tripleProcess, Triple.x_mk]
    have hsplit : ∫ r in Icc (0 : ℝ) 1, pdX S r ω
        = (∫ r in Icc (0 : ℝ) t, pdX S r ω) + ∫ r in Icc t 1, pdX S r ω := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.2]
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
          (hint.mono_set (Icc_subset_Icc le_rfl ht.2))
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2
          (hint.mono_set (Icc_subset_Icc ht.1 le_rfl))
    have h2' : S.itoIntegral (isItoIntegrand_pdProfile S) 1 ω
        = pdX S 1 ω + ∫ r in Icc (0 : ℝ) 1, pdX S r ω := h2
    rw [pdY, h1, h2', hsplit]
    abel

/-! ### The lower bound of `R_π` -/

omit [IsProbabilityMeasure P] in
lemma gridTime_one_pdGrid (k n : ℕ) : gridTime 1 (pdGrid k) n = (n : ℝ) / pdGrid k := by
  simp [gridTime, stepSize, div_eq_mul_inv]

variable {S} in
/-- On the grid of `N_k = 2^{4k+4}` steps, the path regularity of every process with control
`Z_t = s(t) I_1` is at least `2^k / (2 N_k) = 2^{k-1} τ_{N_k}`. -/
theorem le_pathRegularity_pd (X : ℝ → Ω → Vec 1) (Y : ℝ → Ω → Vec 1) (k : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ k / (2 * pdGrid k)) ≤
      pathRegularity P S.filtration 1 (pdGrid k) X Y (pdDet pdProfile) := by
  set N := pdGrid k with hN
  set M := 2 ^ (3 * k + 2) with hM
  have hMN : M + M ≤ N := by
    rw [hM, hN, pdGrid, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  let e : Fin M → Fin N := fun j => ⟨M + j, by omega⟩
  have he : Function.Injective e := fun j j' h => by
    simp only [e, Fin.mk.injEq, add_right_inj] at h
    exact Fin.ext h
  set F : Fin N → ℝ≥0∞ := fun i => ∫⁻ ω, ∫⁻ t in Icc (gridTime 1 N i) (gridTime 1 N (i + 1)),
    ‖pdDet pdProfile t ω - zBar P S.filtration 1 N (pdDet pdProfile) i ω‖ₑ ^ 2 ∂volume ∂P
    with hF
  set b : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹ ^ 2 / (2 * pdGrid k) with hb
  have hcell : ∀ j : Fin M, ENNReal.ofReal b ≤ F (e j) := fun j => by
    have hi₁ : 2 ^ (3 * k + 2) ≤ M + (j : ℕ) := by omega
    have hi₂ : M + (j : ℕ) < 2 ^ (3 * k + 3) := by
      have : M + M = 2 ^ (3 * k + 3) := by rw [hM, ← two_mul, ← pow_succ']
      omega
    calc ENNReal.ofReal b = ∫⁻ _ : Ω, ENNReal.ofReal b ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ F (e j) := by
          refine lintegral_mono fun ω => ?_
          have hc := pdProfile_cell_lower k (M + j) hi₁ hi₂
            (zBar P S.filtration 1 N (pdDet pdProfile) (e j) ω (0, 0))
          have hg1 : gridTime 1 N ((e j : ℕ)) = ((M + j : ℕ) : ℝ) / pdGrid k :=
            gridTime_one_pdGrid k _
          have hg2 : gridTime 1 N ((e j : ℕ) + 1) = ((M + j + 1 : ℕ) : ℝ) / pdGrid k :=
            gridTime_one_pdGrid k _
          rw [hg1, hg2]
          refine hc.trans (setLIntegral_mono' measurableSet_Icc fun t _ => ?_)
          refine le_trans (le_of_eq ?_) (rc_ofReal_sq_apply_le_enorm_sq _)
          simp [pdDet, Mat.identity]
  have hsum : ∑ j : Fin M, F (e j) ≤ ∑ i : Fin N, F i := by
    rw [← Finset.sum_image fun j _ j' _ h => he h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hval : (M : ℝ) * b = (2 : ℝ) ^ k / (2 * pdGrid k) := by
    rw [hb, hM]
    push_cast
    have : (2 : ℝ) ^ (3 * k + 2) * (((2 : ℝ) ^ (k + 1))⁻¹ ^ 2) = 2 ^ k := by
      field_simp
      ring
    rw [mul_div_assoc', this]
  unfold pathRegularity
  refine le_trans ?_ le_add_self
  calc ENNReal.ofReal ((2 : ℝ) ^ k / (2 * pdGrid k))
      = ∑ _j : Fin M, ENNReal.ofReal b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hval,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑ j : Fin M, F (e j) := Finset.sum_le_sum fun j _ => hcell j
    _ ≤ _ := hsum

/-! ### The refutation -/

variable {S} in
/-- The instance of the counterexample: (H.1), adapted and deterministic coefficients, (H.2)
with the modulus of continuity of `σ`, `b` and `σ` free of `Z`, and the solution. -/
theorem pd_instance :
    AssumptionH1 P S.filtration 1 0 (pdGenerator (Ω := Ω)) 1 1 0 1 1 ∧
      (pdGenerator (Ω := Ω)).IsAdapted S.filtration 1 ∧
      PaperSpec.CoeffDeterministic (pdGenerator (Ω := Ω)) ∧
      TimeRegularity P 1 (pdGenerator (Ω := Ω)) (pdModulus pdSigma) ∧
      PaperSpec.DriftDiffusionFreeOfZ 1 (pdGenerator (Ω := Ω)) ∧
      SolvesMVFBSDE S 1 0 (pdGenerator (Ω := Ω)) (pdX S) (pdY S) (pdDet pdProfile) :=
  ⟨pdGenerator_assumptionH1 _ 1, pdGenerator_isAdapted _ 1, pdGenerator_deterministic,
    pdGenerator_timeRegularity, pdGenerator_freeOfZ 1, pdSolution_solves S⟩

/-- Remark 4.1, the first-order rate attributed to the literature, is false also for
deterministic coefficients: in dimension one with `T = 1`, the generator `b = 0`,
`σ(t) = s(t) / (2 - t)` with a continuous profile `s`, `f(θ) = x`,
`g(x) = x` satisfies (H.1), (H.2) and the standing assumptions, its coefficients do not depend on
`ω`, `b` and `σ` do not depend on `Z`, and the solution has `Z = s`, so that
`R_π(X, Y, Z) ≥ 2^{k-1} τ_N` on the grids `N = 2^{4k+4}`. -/
theorem rmkR_rate_cited_deterministic_false : ¬ PaperSpec.rmkR_rate_cited_deterministic := by
  intro H
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨hH1, hAd, hDet, hρ, hfree, hsol⟩ := pd_instance (S := S)
  obtain ⟨C, hC, N₀, hb⟩ := H 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S 0 _ 1 1 0 1 1 hH1
    hAd hDet _ hρ hfree _ _ _ hsol
  set k : ℕ := N₀ + ⌈2 * C⌉₊ with hk
  have hk2 : 2 * C < (2 : ℝ) ^ k := by
    have h1 : 2 * C ≤ (⌈2 * C⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * C⌉₊ : ℝ) ≤ k := by
      rw [hk]; push_cast; linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    have h3 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hN₀ : N₀ ≤ pdGrid k := by
    have h1 : N₀ ≤ k := by omega
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ pdGrid k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN1 : 1 ≤ pdGrid k := Nat.one_le_two_pow
  have hup := hb (pdGrid k) hN1 hN₀
  have hlow := le_pathRegularity_pd (S := S) (pdX S) (pdY S) k
  have hNpos : (0 : ℝ) < pdGrid k := by exact_mod_cast hN1
  have h := (ENNReal.ofReal_le_ofReal_iff (by unfold stepSize; positivity)).1 (hlow.trans hup)
  simp only [stepSize] at h
  rw [div_le_iff₀ (by positivity)] at h
  have : C * (1 / (pdGrid k : ℝ)) * (2 * pdGrid k) = 2 * C := by field_simp
  linarith

/-- The counterexample of `rmkR_rate_cited_deterministic_false` lies inside the standing
assumptions of the paper and has deterministic coefficients. The space is complete, every `𝔽_t`
contains the null sets, `𝔽` is right-continuous and is the completed Brownian filtration; the
coefficients of `pdGenerator` are measurable jointly in `(ω, t, θ, μ)`, adapted, do not depend on
`ω`, satisfy (H.1) and (H.2) with the modulus of continuity of `σ` on `[0, 1]`, and are
`b = 0`, `σ(t) = s(t) / (2 - t)`, `f = x`, `g = x` with `σ` continuous on `[0, 1]`; `X`, `Y` and
the deterministic `Z = s` solve (1.1); and `R_π(X, Y, Z) ≥ 2^k / (2 N_k)` for `N_k = 2^{4k+4}`. -/
theorem rmkR_rate_cited_deterministic_false_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1) (X : ℝ → Ω → Vec 1) (Y : ℝ → Ω → Vec 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (pdGenerator (Ω := Ω)).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (pdGenerator (Ω := Ω)).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (pdGenerator (Ω := Ω)).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (pdGenerator (Ω := Ω)).g p.1 p.2.1 p.2.2)) ∧
      (pdGenerator (Ω := Ω)).IsAdapted S.filtration 1 ∧
      PaperSpec.CoeffDeterministic (pdGenerator (Ω := Ω)) ∧
      AssumptionH1 P S.filtration 1 0 (pdGenerator (Ω := Ω)) 1 1 0 1 1 ∧
      TimeRegularity P 1 (pdGenerator (Ω := Ω)) (pdModulus pdSigma) ∧
      PaperSpec.DriftDiffusionFreeOfZ 1 (pdGenerator (Ω := Ω)) ∧
      (∀ ω t θ μ, (pdGenerator (Ω := Ω)).b ω t θ μ = 0 ∧
        (pdGenerator (Ω := Ω)).σ ω t θ μ = pdSigma t • Mat.identity 1 ∧
        (pdGenerator (Ω := Ω)).f ω t θ μ = θ.x) ∧
      (∀ ω x ν, (pdGenerator (Ω := Ω)).g ω x ν = x) ∧
      ContinuousOn pdSigma (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, pdProfile t = (2 - t) * pdSigma t) ∧
      SolvesMVFBSDE S 1 0 (pdGenerator (Ω := Ω)) X Y (pdDet pdProfile) ∧
      ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k / (2 * pdGrid k)) ≤
        pathRegularity P S.filtration 1 (pdGrid k) X Y (pdDet pdProfile) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨hH1, hAd, hDet, hρ, hfree, hsol⟩ := pd_instance (S := S)
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ⟨Ω, _, P, _, S, pdX S, pdY S, hc,
    fun t _ hA h0 => LevyStochCalc.Probability.measurableSet_aug_of_null hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    ⟨measurable_const, (measurable_pdSigma.comp (measurable_fst.comp measurable_snd)).smul_const _,
      Triple.continuous_x.measurable.comp hθ, measurable_fst.comp measurable_snd⟩,
    hAd, hDet, hH1, hρ, hfree, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl,
    continuousOn_pdSigma, fun _ ht => pdProfile_eq ht, hsol,
    fun k => le_pathRegularity_pd _ _ k⟩

end MVFBSDE.Acceptance
