/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.PathRateCited
import MVFBSDEContinuous.Acceptance.Section4Witnesses
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDEContinuous.Bridges.ProgressiveClosure
import MVFBSDEContinuous.Bridges.ProgressiveSigma
import MVFBSDEContinuous.Filtration.Blumenthal

/-!
# Remark 4.1: the first-order rate attributed to the literature fails

Remark 4.1 (the same number in the journal version) states that `R_π(X, Y, Z) = O(τ_N)` under
(H.1) and (H.2) when `b` and `σ` are independent of `Z` and of its law
(`PaperSpec.rmkR_rate_cited`). This fails, with adapted coefficients, on the completed Wiener
space in dimension one with `T = 1`.

The generator `rcGenerator ζ` has `b = 0`, `σ = 0`, `f(t, θ, μ) = x` and the random terminal
function `g(ω, x, ν) = x + ζ(ω)`, with `ζ` a version of `∫_0^1 s dW` for the deterministic
profile `s(t) = t^{-1/4}`, which is square integrable on `[0, 1]` and unbounded at `0`. It
satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, `L = 1`, its coefficients are
adapted, it satisfies (H.2) with the modulus `0`, and `b`, `σ` read nothing. With `ξ₀ = 0`,
the triple `X = 0`, `Y_t = ∫_0^t s dW` (a right-continuous adapted version) and the
deterministic `Z_t = s(t) I_1` solves (1.1). On the first cell `[0, τ_N]` of `π_N` the profile
is at squared `L²` distance at least `τ_N^{1/2} / 144` from every constant
(`rcProfile_cell_lower`), so `R_π(X, Y, Z) ≥ τ_N^{1/2} / 144` and `R_π / τ_N → ∞`.

* `rcProfile`, `rcZ`, `rcY`, `rcGenerator`: the counterexample.
* `rcSolution_solves`: the solution; `le_pathRegularity_rc`: the lower bound on `π_{M⁴}`.
* `rmkR_rate_cited_false`: the refutation; `rmkR_rate_cited_false_setting`: the counterexample
  lies inside the standing assumptions of the paper.

The corrected statement is `PaperSpec.rmkR_rate_of_zRegularity` (`PaperSpec/PathRate.lean`):
the rate from a second-moment bound and first-order `L²` time regularity of `Z`, which the
cited theorem derives under further hypotheses (deterministic coefficients, a diffusion
`1/2`-Hölder in time, a Lipschitz decoupling field). Here `Z` has neither property.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MVFBSDE.Acceptance

/-! ### The profile `s(t) = t^{-1/4}` -/

/-- The profile `s(t) = t^{-1/4}` (with `s(0) = 0`). -/
def rcProfile (t : ℝ) : ℝ := t ^ (-(1 / 4 : ℝ))

/-- `s(t)² = t^{-1/2}` for `t ≥ 0`. -/
lemma rcProfile_sq {t : ℝ} (ht : 0 ≤ t) : rcProfile t ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
  rw [rcProfile, ← Real.rpow_mul_natCast ht]
  norm_num

lemma measurable_rcProfile : Measurable rcProfile :=
  measurable_id.pow_const _

/-- The profile is square integrable on `[0, 1]`. -/
lemma integrableOn_rcProfile_sq : IntegrableOn (fun t => rcProfile t ^ 2) (Set.Icc 0 1) := by
  have h : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact h.congr_fun (fun t ht => (rcProfile_sq ht.1.le).symm) measurableSet_Ioc

lemma rc_rpow_fourth_neg {u : ℝ} (hu : 0 < u) : (u ^ 4) ^ (-(1 / 4 : ℝ)) = u⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  norm_num [Real.rpow_neg_one]

/-- `s(t) ≥ 2 / v` for `0 < t ≤ v⁴ / 16`. -/
lemma le_rcProfile {v t : ℝ} (hv : 0 < v) (ht0 : 0 < t) (ht : t ≤ v ^ 4 / 16) :
    2 / v ≤ rcProfile t := by
  have h := Real.rpow_le_rpow_of_nonpos ht0 ht (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  rw [show v ^ 4 / 16 = (v / 2) ^ 4 by ring, rc_rpow_fourth_neg (by positivity)] at h
  rw [rcProfile]
  calc 2 / v = (v / 2)⁻¹ := by field_simp
    _ ≤ _ := h

/-- `s(t) ≤ 4 / (3 v)` for `t ≥ 81 v⁴ / 256`. -/
lemma rcProfile_le {v t : ℝ} (hv : 0 < v) (ht : 81 * v ^ 4 / 256 ≤ t) :
    rcProfile t ≤ 4 / (3 * v) := by
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) ht (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  rw [show 81 * v ^ 4 / 256 = (3 * v / 4) ^ 4 by ring, rc_rpow_fourth_neg (by positivity)] at h
  rw [rcProfile]
  calc _ ≤ (3 * v / 4)⁻¹ := h
    _ = 4 / (3 * v) := by field_simp

/-- On the cell `[0, v⁴]`, the profile is at squared `L²` distance at least `v² / 144` from
every constant. -/
lemma rcProfile_cell_lower {v : ℝ} (hv : 0 < v) (c : ℝ) :
    ENNReal.ofReal (v ^ 2 / 144) ≤
      ∫⁻ t in Set.Icc 0 (v ^ 4), ENNReal.ofReal ((rcProfile t - c) ^ 2) := by
  have hv2 : 0 < v ^ 2 := by positivity
  have hsq : ∀ a : ℝ, 1 / (3 * v) ≤ a → 1 / (9 * v ^ 2) ≤ a ^ 2 := fun a ha => by
    have h0 : 0 ≤ 1 / (3 * v) := by positivity
    calc 1 / (9 * v ^ 2) = (1 / (3 * v)) ^ 2 := by field_simp; ring
      _ ≤ a ^ 2 := by gcongr
  by_cases hc : c ≤ 5 / (3 * v)
  · calc ENNReal.ofReal (v ^ 2 / 144)
        = ∫⁻ _ in Set.Ioc 0 (v ^ 4 / 16), ENNReal.ofReal (1 / (9 * v ^ 2)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ ∫⁻ t in Set.Ioc 0 (v ^ 4 / 16), ENNReal.ofReal ((rcProfile t - c) ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
          refine hsq _ ?_
          have h1 := le_rcProfile hv ht.1 ht.2
          have h2 : 2 / v - 5 / (3 * v) = 1 / (3 * v) := by field_simp; ring
          linarith
      _ ≤ _ := lintegral_mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc le_rfl (by linarith [pow_pos hv 4])))
  · replace hc := (not_le.1 hc).le
    calc ENNReal.ofReal (v ^ 2 / 144)
        ≤ ∫⁻ _ in Set.Icc (81 * v ^ 4 / 256) (v ^ 4), ENNReal.ofReal (1 / (9 * v ^ 2)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 1 / (9 * v ^ 2) * (v ^ 4 - 81 * v ^ 4 / 256) = 175 * v ^ 2 / 2304 := by
            field_simp; ring
          rw [this]
          nlinarith
      _ ≤ ∫⁻ t in Set.Icc (81 * v ^ 4 / 256) (v ^ 4),
            ENNReal.ofReal ((rcProfile t - c) ^ 2) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
          have h1 := rcProfile_le hv ht.1
          have h2 : 5 / (3 * v) - 4 / (3 * v) = 1 / (3 * v) := by field_simp; ring
          have := hsq (c - rcProfile t) (by linarith)
          nlinarith
      _ ≤ _ := lintegral_mono_set (Set.Icc_subset_Icc (by positivity) le_rfl)

/-! ### The control `Z_t = s(t)` -/

lemma rc_norm_identity_one : ‖Mat.identity 1‖ = 1 := by
  have h : ‖Mat.identity 1‖ ^ 2 = 1 := by
    rw [Mat.norm_sq_eq]
    simp [Mat.identity]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma rc_enorm_smul_identity (r : ℝ) : ‖r • Mat.identity 1‖ₑ = ‖r‖ₑ := by
  rw [enorm_smul, ← ofReal_norm (Mat.identity 1), rc_norm_identity_one, ENNReal.ofReal_one,
    mul_one]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The deterministic control `Z_t = s(t) I_1` of the counterexample. -/
def rcZ : ℝ → Ω → Mat 1 1 := fun t _ => rcProfile t • Mat.identity 1

lemma lintegral_rcZ_sq :
    ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖rcProfile s • Mat.identity 1‖ₑ ^ 2 < ∞ := by
  have h : ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖rcProfile s ^ 2‖ₑ < ∞ := integrableOn_rcProfile_sq.2
  simp only [enorm_pow] at h
  simpa only [rc_enorm_smul_identity] using h

variable (S : BrownianSetting P 1)

/-- The deterministic control is an integrand of the Itô integral on `[0, 1]`. -/
lemma isItoIntegrand_rcZ : IsItoIntegrand P S.filtration 1 (rcZ (Ω := Ω)) where
  measurable := by
    rw [extendByZero_eq_indicator]
    exact ((measurable_rcProfile.comp measurable_snd).smul_const _).indicator
      (measurableSet_snd_Icc 1)
  progressive t _ := by
    have hm : Measurable ((Set.Icc 0 t).indicator fun s => rcProfile s • Mat.identity 1) :=
      (measurable_rcProfile.smul_const _).indicator measurableSet_Icc
    exact (hm.comp (@measurable_snd _ _ (S.filtration t) _)).stronglyMeasurable
  sq_integrable := by
    simp only [rcZ, lintegral_const, measure_univ, mul_one]
    exact lintegral_rcZ_sq

/-- A version of `t ↦ ∫_0^t Z dW` with `Z = rcZ`, adapted on `[0, 1]` and right-continuous. -/
def rcY : ℝ → Ω → Vec 1 :=
  (S.exists_rightCont_itoIntegral (isItoIntegrand_rcZ S)).choose

lemma rcY_spec :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, StronglyMeasurable[S.filtration t] (rcY S t)) ∧
      (∀ ω, ∀ t, 0 ≤ t → Tendsto (fun s => rcY S s ω) (𝓝[>] t) (𝓝 (rcY S t ω))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, rcY S t =ᵐ[P] S.itoIntegral (isItoIntegrand_rcZ S) t :=
  (S.exists_rightCont_itoIntegral (isItoIntegrand_rcZ S)).choose_spec

/-- `Y_1 ∈ L²(𝓕_1)`. -/
lemma memL2At_rcY_one : MemL2At P (S.filtration 1) (rcY S 1) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨(rcY_spec S).1 1 h1,
    (S.memLp_itoIntegral (isItoIntegrand_rcZ S) h1).ae_eq ((rcY_spec S).2.2 1 h1).symm⟩

/-- The version `Y` lies in `ℳ²(0, 1)`. -/
lemma inM2_rcY : InM2 P S.filtration 1 (rcY S) := by
  obtain ⟨had, hrc, hae⟩ := rcY_spec S
  have hp : ProgressiveOn S.filtration 1 (rcY S) :=
    progressiveOn_of_rightContinuous had fun ω t ht => hrc ω t ht.1
  have hm := hp.measurable_extendByZero zero_le_one
  refine ⟨had, hm, ?_⟩
  set K := ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖rcZ (Ω := Ω) s ω‖ₑ ^ 2 ∂volume ∂P with hK
  have hKlt : K < ∞ := (isItoIntegrand_rcZ S).sq_integrable
  have hmom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖rcY S t ω‖ₑ ^ 2 ∂P ≤ K := by
    intro t ht
    have h1 := PathReg.meanSq_itoIntegral_sub_le S (isItoIntegrand_rcZ S) le_rfl ht.1 ht.2
    have heq : (fun ω => ‖rcY S t ω‖ₑ ^ 2) =ᵐ[P] fun ω =>
        ‖S.itoIntegral (isItoIntegrand_rcZ S) t ω
          - S.itoIntegral (isItoIntegrand_rcZ S) 0 ω‖ₑ ^ 2 := by
      filter_upwards [hae t ht, ItoStep.itoIntegral_zero_ae S (isItoIntegrand_rcZ S)]
        with ω h1 h2
      rw [h1, h2, Pi.zero_apply, sub_zero]
    rw [lintegral_congr_ae heq]
    refine h1.trans ?_
    simp only [Nat.cast_one, one_mul]
    exact lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2)
  have hswap : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖rcY S s ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖extendByZero 1 (rcY S) s ω‖ₑ ^ 2 ∂volume ∂P := by
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [extendByZero, Set.indicator_of_mem hs]
  rw [hswap, lintegral_lintegral_swap ((hm.enorm.pow_const 2).aemeasurable)]
  calc ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ ω, ‖extendByZero 1 (rcY S) s ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, K := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        simp only [extendByZero, Set.indicator_of_mem hs]
        exact hmom s hs
    _ < ∞ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top hKlt ENNReal.ofReal_lt_top

/-! ### The generator -/

/-- The generator in dimension one with `b = 0`, `σ = 0`, `f(θ) = x` and
`g(ω, x, ν) = x + ζ(ω)` for a random variable `ζ`. -/
def rcGenerator (ζ : Ω → Vec 1) : Generator Ω 1 1 1 where
  b _ _ _ _ := 0
  σ _ _ _ _ := 0
  f _ _ θ _ := θ.x
  g ω x _ := x + ζ ω

variable {S}

lemma rcGenerator_isMeasurable {ζ : Ω → Vec 1} (hζ : Measurable ζ) (T : ℝ) :
    (rcGenerator ζ).IsMeasurable (m0 := ‹MeasurableSpace Ω›) T where
  b _ _ _ _ := measurable_const
  σ _ _ _ _ := measurable_const
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd.add (hζ.comp measurable_fst)

/-- The coefficients of `rcGenerator ζ` are adapted when `ζ` is `𝓕_T`-measurable. -/
lemma rcGenerator_isAdapted {ζ : Ω → Vec 1} {T : ℝ} (hζ : Measurable[S.filtration T] ζ) :
    (rcGenerator ζ).IsAdapted S.filtration T where
  b _ _ _ _ := measurable_const
  σ _ _ _ _ := measurable_const
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (S.filtration t) _)
  g _ _ := (@measurable_snd _ _ (S.filtration T) _).add
    (hζ.comp (@measurable_fst _ _ (S.filtration T) _))

/-- The constants `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_rc :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 where
  rank := by simp
  alpha_nonneg := zero_le_one
  beta₁_nonneg := le_rfl
  beta₂_nonneg := zero_le_one
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

omit [IsProbabilityMeasure P] in
lemma rcGenerator_monotone (ζ : Ω → Vec 1) (T : ℝ) :
    MonotonicityH1 P T (rcGenerator ζ) 1 1 0 1 where
  constants := monotonicityConstants_rc
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [rcGenerator, Triple.x_mk, Matrix.transpose_one, toEuclideanLin_one_apply,
      Mat.leftMul_one, sub_self, inner_zero_left, integral_zero, zero_add]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hX, integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [rcGenerator, toEuclideanLin_one_apply, add_sub_add_right_eq_sub,
      real_inner_self_eq_norm_sq, one_mul, le_refl]

omit [IsProbabilityMeasure P] in
lemma rcGenerator_lipschitz (ζ : Ω → Vec 1) (T : ℝ) : LipschitzH1 P T (rcGenerator ζ) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := hW μ₁ μ₂
      simp only [rcGenerator, sub_self, norm_zero]
      positivity
    · have := hW μ₁ μ₂
      simp only [rcGenerator, sub_self, norm_zero]
      positivity
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [rcGenerator, Triple.x_sub] at *
      linarith
    · have := hW ν₁ ν₂
      simp only [rcGenerator, add_sub_add_right_eq_sub]
      linarith

lemma rcGenerator_integrable {ζ : Ω → Vec 1} {T : ℝ} (hζ : MemL2At P (S.filtration T) ζ) :
    IntegrabilityH1 P S.filtration T 0 (rcGenerator ζ) where
  init := memL2At_zero
  coeff :=
    { b := fun _ _ => memL2At_zero
      σ := fun _ _ => memL2At_zero
      f := fun _ _ => by simpa [rcGenerator] using (memL2At_zero (P := P) (m := S.filtration _)
        (E := Vec 1))
      g := by simpa [rcGenerator] using hζ }

/-- `rcGenerator ζ` satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, `L = 1` and the
initial value `ξ₀ = 0`, for `ζ ∈ L²(𝓕_T)`. -/
theorem rcGenerator_assumptionH1 {ζ : Ω → Vec 1} {T : ℝ} (hζ : MemL2At P (S.filtration T) ζ) :
    AssumptionH1 P S.filtration T 0 (rcGenerator ζ) 1 1 0 1 1 where
  measurable := rcGenerator_isMeasurable (hζ.1.measurable.mono (S.filtration.le T) le_rfl) T
  monotone := rcGenerator_monotone ζ T
  lipschitz := rcGenerator_lipschitz ζ T
  integrable := rcGenerator_integrable hζ

omit [IsProbabilityMeasure P] in
/-- The coefficients of `rcGenerator ζ` do not depend on time: (H.2) with the modulus `0`. -/
lemma rcGenerator_timeRegularity (ζ : Ω → Vec 1) (T : ℝ) :
    TimeRegularity P T (rcGenerator ζ) fun _ => 0 :=
  timeRegularity_of_const T _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The drift and the diffusion of `rcGenerator ζ` vanish, so they are free of `Z`. -/
lemma rcGenerator_freeOfZ (ζ : Ω → Vec 1) (T : ℝ) :
    PaperSpec.DriftDiffusionFreeOfZ T (rcGenerator ζ) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-! ### The solution -/

variable (S)

lemma rc_inM2_zero : InM2 P S.filtration 1 fun _ _ => (0 : Vec 1) where
  adapted _ _ := stronglyMeasurable_const
  measurable := by
    rw [extendByZero_eq_indicator]
    exact measurable_const.indicator (measurableSet_snd_Icc 1)
  sq_integrable := by simp

/-- `X = 0`, `Y` a version of `∫_0^· s dW` and `Z = s` solve (1.1) for
`rcGenerator (rcY S 1)`, whose terminal function is `g(ω, x, ν) = x + Y_1(ω)`. -/
theorem rcSolution_solves :
    SolvesMVFBSDE S 1 0 (rcGenerator (rcY S 1)) (fun _ _ => 0) (rcY S) rcZ where
  X_mem := rc_inM2_zero S
  Y_mem := inM2_rcY S
  Z_mem := isItoIntegrand_rcZ S
  σ_mem := isItoIntegrand_const S 1 (0 : Mat 1 1)
  b_integrable := ae_of_all _ fun _ => integrableOn_zero
  f_integrable := ae_of_all _ fun _ => by
    simp only [rcGenerator, tripleProcess, Triple.x_mk]
    exact integrableOn_zero
  forward t _ := by
    filter_upwards [itoIntegral_ae_zero S (isItoIntegrand_const S 1 (0 : Mat 1 1))
      (fun _ _ => rfl) t] with ω hω
    simp only [rcGenerator, Pi.zero_apply, integral_zero, zero_add]
    exact hω.symm
  backward t ht := by
    filter_upwards [(rcY_spec S).2.2 t ht, (rcY_spec S).2.2 1 ⟨zero_le_one, le_rfl⟩]
      with ω h1 h2
    simp only [rcGenerator, tripleProcess, Triple.x_mk, integral_zero, zero_add, add_zero]
    rw [h1, h2]
    abel

/-! ### The lower bound of `R_π` -/

omit [MeasurableSpace Ω] in
/-- `|w₁₁|² ≤ |w|²` for `w ∈ ℝ^{1×1}`. -/
lemma rc_ofReal_sq_apply_le_enorm_sq (w : Mat 1 1) :
    ENNReal.ofReal (w (0, 0) ^ 2) ≤ ‖w‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
  rw [abs_norm]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0, 0)

variable {S} in
/-- On the grid `π_N` with `N = M⁴`, the path regularity of every process with control `rcZ` is
at least `1 / (144 M²) = τ_N^{1/2} / 144`: the first cell alone contributes this much. -/
theorem le_pathRegularity_rc (X : ℝ → Ω → Vec 1) (Y : ℝ → Ω → Vec 1) {M : ℕ} (hM : 1 ≤ M) :
    ENNReal.ofReal (1 / (144 * (M : ℝ) ^ 2)) ≤
      pathRegularity P S.filtration 1 (M ^ 4) X Y rcZ := by
  have hN : 0 < M ^ 4 := pow_pos hM 4
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.2 hMr
  set i₀ : Fin (M ^ 4) := ⟨0, hN⟩
  have hg0 : gridTime 1 (M ^ 4) (i₀ : ℕ) = 0 := by simp [gridTime, i₀]
  have hg1 : gridTime 1 (M ^ 4) ((i₀ : ℕ) + 1) = ((M : ℝ)⁻¹) ^ 4 := by
    simp [gridTime, stepSize, i₀]
  unfold pathRegularity
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ i₀))
  rw [hg0, hg1]
  calc ENNReal.ofReal (1 / (144 * (M : ℝ) ^ 2))
      = ∫⁻ _ : Ω, ENNReal.ofReal ((M : ℝ)⁻¹ ^ 2 / 144) ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
        congr 1
        field_simp
    _ ≤ _ := lintegral_mono fun ω =>
        (rcProfile_cell_lower hv (zBar P S.filtration 1 (M ^ 4) rcZ i₀ ω (0, 0))).trans
          (setLIntegral_mono' measurableSet_Icc fun t _ => by
            refine le_trans (le_of_eq ?_) (rc_ofReal_sq_apply_le_enorm_sq _)
            simp [rcZ, Mat.identity])

/-! ### The refutation -/

variable {S} in
/-- The instance of the counterexample: (H.1), adapted coefficients, (H.2) with the modulus `0`,
`b` and `σ` free of `Z`, and the solution. -/
theorem rc_instance :
    AssumptionH1 P S.filtration 1 0 (rcGenerator (rcY S 1)) 1 1 0 1 1 ∧
      (rcGenerator (rcY S 1)).IsAdapted S.filtration 1 ∧
      TimeRegularity P 1 (rcGenerator (rcY S 1)) (fun _ => 0) ∧
      PaperSpec.DriftDiffusionFreeOfZ 1 (rcGenerator (rcY S 1)) ∧
      SolvesMVFBSDE S 1 0 (rcGenerator (rcY S 1)) (fun _ _ => 0) (rcY S) rcZ :=
  ⟨rcGenerator_assumptionH1 (memL2At_rcY_one S),
    rcGenerator_isAdapted ((memL2At_rcY_one S).1.measurable),
    rcGenerator_timeRegularity _ 1, rcGenerator_freeOfZ _ 1, rcSolution_solves S⟩

/-- Remark 4.1, the first-order rate attributed to the literature, is false as printed, even
with adapted coefficients: in dimension one with `T = 1`, the generator `b = 0`, `σ = 0`,
`f(θ) = x`, `g(ω, x, ν) = x + ∫_0^1 s dW` with `s(t) = t^{-1/4}` satisfies (H.1), (H.2) and the
standing assumptions, `b` and `σ` do not depend on `Z`, and the solution has `Z = s`, so that
`R_π(X, Y, Z) ≥ τ_N^{1/2} / 144` on the grids `N = M⁴`. -/
theorem rmkR_rate_cited_false : ¬ PaperSpec.rmkR_rate_cited := by
  intro H
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨hH1, hAd, hρ, hfree, hsol⟩ := rc_instance (S := S)
  obtain ⟨C, hC, N₀, hb⟩ := H 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S 0 _ 1 1 0 1 1 hH1
    hAd _ hρ hfree _ _ _ hsol
  set M : ℕ := N₀ + ⌈144 * C⌉₊ + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMC : 144 * C < M := by
    have h1 : 144 * C ≤ ⌈144 * C⌉₊ := Nat.le_ceil _
    have h2 : (⌈144 * C⌉₊ : ℝ) + 1 ≤ M := by
      rw [hMdef]; push_cast; linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    linarith
  have hN₀ : N₀ ≤ M ^ 4 := (show N₀ ≤ M by omega).trans (Nat.le_self_pow (by norm_num) M)
  have hup := hb (M ^ 4) (Nat.one_le_pow _ _ hM) hN₀
  have hlow := le_pathRegularity_rc (S := S) (fun _ _ => 0) (rcY S) hM
  have h := (ENNReal.ofReal_le_ofReal_iff (by unfold stepSize; positivity)).1 (hlow.trans hup)
  simp only [stepSize] at h
  push_cast at h
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]
  have key : (M : ℝ) ^ 2 ≤ 144 * C := by
    have h4 : 0 < (M : ℝ) ^ 4 := by positivity
    rw [div_le_iff₀ (by positivity)] at h
    field_simp at h
    nlinarith
  linarith

/-- The counterexample of `rmkR_rate_cited_false` lies inside the standing assumptions of the
paper. The space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is
the completed Brownian filtration; the coefficients of `rcGenerator ζ` are measurable jointly in
`(ω, t, θ, μ)`, adapted, satisfy (H.1) and (H.2) with the modulus `0`, and `b = σ = 0`; the
random variable `ζ` in the terminal function is a version of `∫_0^1 s dW`; `X = 0`, `Y` and the
deterministic `Z = s` solve (1.1); and `R_π(X, Y, Z) ≥ τ_N^{1/2} / 144` for `N = M⁴`. -/
theorem rmkR_rate_cited_false_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1) (ζ : Ω → Vec 1) (Y : ℝ → Ω → Vec 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (rcGenerator ζ).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (rcGenerator ζ).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (rcGenerator ζ).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (rcGenerator ζ).g p.1 p.2.1 p.2.2)) ∧
      (rcGenerator ζ).IsAdapted S.filtration 1 ∧
      AssumptionH1 P S.filtration 1 0 (rcGenerator ζ) 1 1 0 1 1 ∧
      TimeRegularity P 1 (rcGenerator ζ) (fun _ => 0) ∧
      PaperSpec.DriftDiffusionFreeOfZ 1 (rcGenerator ζ) ∧
      (∀ ω t θ μ, (rcGenerator ζ).b ω t θ μ = 0 ∧ (rcGenerator ζ).σ ω t θ μ = 0) ∧
      ζ =ᵐ[P] S.itoIntegral (isItoIntegrand_rcZ S) 1 ∧
      SolvesMVFBSDE S 1 0 (rcGenerator ζ) (fun _ _ => 0) Y rcZ ∧
      ∀ M : ℕ, 1 ≤ M → ENNReal.ofReal (1 / (144 * (M : ℝ) ^ 2)) ≤
        pathRegularity P S.filtration 1 (M ^ 4) (fun _ _ => (0 : Vec 1)) Y rcZ := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  obtain ⟨hH1, hAd, hρ, hfree, hsol⟩ := rc_instance (S := S)
  have hζ : Measurable (rcY S 1) :=
    (memL2At_rcY_one S).1.measurable.mono (S.filtration.le 1) le_rfl
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ⟨Ω, _, P, _, S, rcY S 1, rcY S, hc,
    fun t _ hA h0 => LevyStochCalc.Probability.measurableSet_aug_of_null hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    ⟨measurable_const, measurable_const, Triple.continuous_x.measurable.comp hθ,
      (measurable_fst.comp measurable_snd).add (hζ.comp measurable_fst)⟩,
    hAd, hH1, hρ, hfree, fun _ _ _ _ => ⟨rfl, rfl⟩,
    (rcY_spec S).2.2 1 ⟨zero_le_one, le_rfl⟩, hsol,
    fun _ hM => le_pathRegularity_rc _ _ hM⟩

end MVFBSDE.Acceptance
