/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.ContExistence
import MVFBSDEContinuous.Acceptance.ContStability

/-!
# Existence for (1.1) by the continuation method: the reduction

* `not_fbsde_exists`: the existence statement `fbsde_exists`, which reads (H.1)(3) pointwise in
  time, is false. The generator `invDriftGenerator` (deterministic drift `t⁻¹ e₁`, `σ = 0`,
  `f(θ) = x`, `g(x) = x`) satisfies (H.1) as encoded, with adapted coefficients and a jointly
  measurable diffusion, and no process has an almost surely integrable drift `s ↦ s⁻¹ e₁` on
  `[0, 1]`. The drift at the origin is not in `ℳ²`, so the counterexample lies outside the
  `ℳ²` reading of (H.1)(3) that the paper prints.
* `interp_one_zero`: at `λ = 1` with zero sources the interpolated system is (1.1).
* `exists_of_base_step`, `fbsde_exists_M2_of`: existence under (H.1) with the measurability of
  its preamble and its item (3) read in `ℳ²` follows from the base case `linear_fbsde_solvable`
  and the continuation step `cont_step`, by `⌈1 / c₀⌉` steps.
* `fbsde_exists_M2_rankN_of_decoupled`: in the second case of (H.1)(1) the generator satisfies
  (H.1) with `β₁ = 0`, and the continuation can start from the decoupled linear system
  `linear_fbsde_solvable_decoupled`.
* `fbsde_exists_M2_hypotheses`: the hypotheses of `fbsde_exists_M2` hold together.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace MVFBSDE

namespace Acceptance

section Refutation

set_option linter.unusedSectionVars false

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The generator in dimension one with deterministic drift `b(ω, t, θ, μ) = t⁻¹ e₁` (`0` at
`t = 0`), `σ = 0`, `f(ω, t, θ, μ) = x` and `g(ω, x, ν) = x`. -/
def invDriftGenerator (Ω : Type) : Generator Ω 1 1 1 where
  b _ t _ _ := t⁻¹ • EuclideanSpace.single 0 1
  σ _ _ _ _ := 0
  f _ _ θ _ := θ.x
  g _ x _ := x

lemma invDriftGenerator_isMeasurable (T : ℝ) :
    (invDriftGenerator Ω).IsMeasurable (m0 := ‹MeasurableSpace Ω›) T where
  b _ _ _ _ := measurable_const
  σ _ _ _ _ := measurable_const
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- The coefficients of `invDriftGenerator` are adapted to every filtration. -/
lemma invDriftGenerator_isAdapted (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    (invDriftGenerator Ω).IsAdapted 𝓕 T where
  b _ _ _ _ := measurable_const
  σ _ _ _ _ := measurable_const
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := @measurable_snd _ _ (𝓕 T) _

/-- The constants `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_invDrift :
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

lemma invDriftGenerator_monotone (T : ℝ) :
    MonotonicityH1 P T (invDriftGenerator Ω) 1 1 0 1 where
  constants := monotonicityConstants_invDrift
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ _ _ _ _ _ _ := by
    simp only [invDriftGenerator, Triple.x_mk, Matrix.transpose_one, toEuclideanLin_one_apply,
      sub_self, inner_zero_left, integral_zero, zero_add]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [show -X₁ ω + X₂ ω = -(X₁ ω - X₂ ω) by abel, inner_neg_left,
        real_inner_self_eq_norm_sq]
    simp only [hX, integral_neg]
    linarith
  terminal X₁ X₂ _ _ := by
    simp [invDriftGenerator]

lemma invDriftGenerator_lipschitz (T : ℝ) : LipschitzH1 P T (invDriftGenerator Ω) 1 where
  nonneg := zero_le_one
  ae := Filter.Eventually.of_forall fun _ => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun _ _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := hW μ₁ μ₂
      simp only [invDriftGenerator, sub_self, norm_zero]
      positivity
    · have := hW μ₁ μ₂
      simp only [invDriftGenerator, sub_self, norm_zero]
      positivity
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      simp only [invDriftGenerator, Triple.x_sub] at *
      linarith
    · have := hW ν₁ ν₂
      simp only [invDriftGenerator]
      linarith

lemma invDriftGenerator_integrable (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    IntegrabilityH1 P 𝓕 T 0 (invDriftGenerator Ω) where
  init := memL2At_zero
  coeff :=
    { b := fun t _ => memL2At_const (P := P) (m := 𝓕 t) _
      σ := fun _ _ => memL2At_zero
      f := fun t _ => by
        have h : (fun ω => (invDriftGenerator Ω).f ω t (0 : Triple 1 1 1) (Measure.dirac 0))
            = fun _ => (0 : Vec 1) := by
          funext ω; ext i; rfl
        rw [h]; exact memL2At_zero
      g := memL2At_zero }

/-- `invDriftGenerator` satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 1`, `L = 1` and
the initial value `ξ₀ = 0`. -/
theorem invDriftGenerator_assumptionH1 (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    AssumptionH1 P 𝓕 T 0 (invDriftGenerator Ω) 1 1 0 1 1 where
  measurable := invDriftGenerator_isMeasurable T
  monotone := invDriftGenerator_monotone T
  lipschitz := invDriftGenerator_lipschitz T
  integrable := invDriftGenerator_integrable 𝓕 T

/-- The diffusion `σ = 0` of `invDriftGenerator` is jointly measurable. -/
lemma invDriftGenerator_sigmaMeasurableW2 (T : ℝ) :
    (invDriftGenerator Ω).SigmaMeasurableW2 T := by
  letI : MeasurableSpace {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)} :=
    p2W2Borel 1 1 1
  change Measurable fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
    (Set.Icc 0 T).indicator (fun _ => (0 : Mat 1 1)) q.1.2
  have h : (fun q : (Ω × ℝ) × (Triple 1 1 1 ×
      {μ : Measure (Triple 1 1 1) // μ ∈ P2 (Triple 1 1 1)}) =>
      (Set.Icc 0 T).indicator (fun _ => (0 : Mat 1 1)) q.1.2) = fun _ => 0 := by
    funext q
    simp [Set.indicator_apply]
  rw [h]
  exact measurable_const

/-- `s ↦ s⁻¹ e₁` is not integrable on `[0, 1]`. -/
lemma not_integrableOn_inv_smul :
    ¬ IntegrableOn (fun s : ℝ => s⁻¹ • (EuclideanSpace.single 0 1 : Vec 1)) (Set.Icc 0 1) := by
  intro h
  have h1 : IntegrableOn (fun s : ℝ => ‖s⁻¹ • (EuclideanSpace.single 0 1 : Vec 1)‖)
      (Set.Ioc 0 1) :=
    (show IntegrableOn (fun s : ℝ => ‖s⁻¹ • (EuclideanSpace.single 0 1 : Vec 1)‖) (Set.Icc 0 1)
      volume from h.norm).mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun s : ℝ => s⁻¹) (Set.Ioc 0 1) := by
    refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioc
    change ‖s⁻¹ • (EuclideanSpace.single 0 1 : Vec 1)‖ = s⁻¹
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs.1)]
  have h3 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h2
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · exact zero_ne_one h3
  · exact h3 (Set.left_mem_uIcc)

/-- **The existence statement `fbsde_exists` is false.** On a Brownian setting in dimension one
on `[0, 1]`, `invDriftGenerator` satisfies (H.1) as encoded (with (H.1)(3) read pointwise in
time), with adapted coefficients and a jointly measurable diffusion, and (1.1) has no solution
in `PaperSolutionAE`: its drift `s ↦ s⁻¹ e₁` is not integrable on `[0, 1]`. -/
theorem not_fbsde_exists : ¬ PaperSpec.fbsde_exists := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := fbsde_unique_measurable_hypotheses
  obtain ⟨X, Y, Z, hsol⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P (S.restrict 1) 0
    (invDriftGenerator Ω) 1 1 0 1 1 (invDriftGenerator_assumptionH1 _ 1)
    (invDriftGenerator_isAdapted _ 1) (invDriftGenerator_sigmaMeasurableW2 1)
  obtain ⟨ω, hω⟩ := hsol.b_integrable.exists
  exact not_integrableOn_inv_smul hω

end Refutation

section Reduction

variable {Ω : Type*} {n m d : ℕ}

/-- At `λ = 1` with zero sources the interpolated generator is the generator. -/
lemma interp_one_zero (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) :
    gen.interp G β₁ β₂ 1 0 = gen := by
  have hφ : ∀ t ω, (0 : ContSources Ω n m d).φ t ω = 0 := fun _ _ => rfl
  have hψ : ∀ t ω, (0 : ContSources Ω n m d).ψ t ω = 0 := fun _ _ => rfl
  have hγ : ∀ t ω, (0 : ContSources Ω n m d).γ t ω = 0 := fun _ _ => rfl
  have hη : ∀ ω, (0 : ContSources Ω n m d).η ω = 0 := fun _ => rfl
  cases gen
  simp [Generator.interp, hφ, hψ, hγ, hη]

/-- The zero sources are admissible. -/
lemma zero_admissible {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ m0) (T : ℝ) : (0 : ContSources Ω n m d).Admissible P 𝓕 T :=
  ⟨Bridges.inM2_const 0, Bridges.inM2_const 0, Bridges.inM2_const 0, memL2At_zero⟩

/-- With (H.1)(3) read at each time, the well-posedness assertion of Section 4 fails. -/
theorem not_fbsde_wellposed : ¬ PaperSpec.fbsde_wellposed := fun h => not_fbsde_exists h.1

/-- **The iteration of the continuation step.** If the continuation step holds and the
interpolated system with the constants `G, β₁, β₂` is solvable at `λ = 0` for every initial
value and source, then for a generator satisfying (H.1) with `G, α, β₁, β₂, L` and the
measurability and integrability of `cont_step`, (1.1) has a solution in `ℳ²` from every
`ξ₀ ∈ L²(𝓕_0)`. -/
theorem exists_of_base_step (hstep : PaperSpec.cont_step) {n m d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hd : 0 < d) {T : ℝ} (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
    {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}
    (hH0 : AssumptionH1 P S.filtration T 0 gen G α β₁ β₂ L) (hAd : gen.IsAdapted S.filtration T)
    (hσm : gen.SigmaMeasurableW2 T) (hbm : gen.DriftMeasurableW2 T)
    (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    (hσ0 : InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)))
    (hf0 : InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)))
    (hbase : ∀ (ξ : Ω → Vec n) (src : ContSources Ω n m d), MemL2At P (S.filtration 0) ξ →
      src.Admissible P S.filtration T →
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
        PaperSolutionLambda S G β₁ β₂ 0 ξ gen src X Y Z)
    {ξ₀ : Ω → Vec n} (hξ₀ : MemL2At P (S.filtration 0) ξ₀) :
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z := by
  obtain ⟨c₀, hc₀, hst⟩ := hstep n m d hn hm hd T hT G α β₁ β₂ L
  have hst' := hst Ω P S gen hH0 hAd hσm hbm hfm hb0 hσ0 hf0
  -- solvability at `min 1 (k c₀)` for every `k`
  have hk : ∀ k : ℕ, ∀ (ξ : Ω → Vec n) (src : ContSources Ω n m d),
      MemL2At P (S.filtration 0) ξ → src.Admissible P S.filtration T →
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
        PaperSolutionLambda S G β₁ β₂ (min 1 (k * c₀)) ξ gen src X Y Z := by
    intro k
    induction k with
    | zero =>
      intro ξ src hξ hsrc
      have e : min (1 : ℝ) ((0 : ℕ) * c₀) = 0 := by simp
      rw [e]
      exact hbase ξ src hξ hsrc
    | succ k ih =>
      by_cases h1 : 1 ≤ (k : ℝ) * c₀
      · have e1 : min (1 : ℝ) (k * c₀) = 1 := min_eq_left h1
        have e2 : min (1 : ℝ) ((k + 1 : ℕ) * c₀) = 1 := by
          refine min_eq_left (h1.trans ?_)
          push_cast
          nlinarith
        rw [e2]
        rw [e1] at ih
        exact ih
      · push Not at h1
        have e1 : min (1 : ℝ) (k * c₀) = k * c₀ := min_eq_right h1.le
        rw [e1] at ih
        have h0 : (0 : ℝ) ≤ k * c₀ := by positivity
        refine hst' (k * c₀) ⟨h0, h1⟩ ih (min 1 ((k + 1 : ℕ) * c₀)) ⟨?_, ?_⟩ (min_le_left _ _)
        · push_cast
          exact le_min h1.le (by nlinarith)
        · push_cast
          exact (min_le_right _ _).trans (by linarith)
  -- `⌈1 / c₀⌉` steps reach `λ = 1`
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / c₀)
  have hK1 : 1 ≤ (K : ℝ) * c₀ := by
    have := mul_le_mul_of_nonneg_right hK hc₀.le
    rwa [div_mul_cancel₀ _ hc₀.ne'] at this
  obtain ⟨X, Y, Z, hsol⟩ := hk K ξ₀ 0 hξ₀ (zero_admissible _ T)
  rw [min_eq_left hK1] at hsol
  refine ⟨X, Y, Z, ?_⟩
  have h' : PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ 1 0) X Y Z := hsol
  rwa [interp_one_zero] at h'

/-- **Existence by the continuation method.** The base case `linear_fbsde_solvable` and the
continuation step `cont_step` give existence for (1.1) under (H.1) with adapted coefficients,
the measurability of (H.1)'s preamble and (H.1)(3) read in `ℳ²`. -/
theorem fbsde_exists_M2_of (hbase : PaperSpec.linear_fbsde_solvable)
    (hstep : PaperSpec.cont_step) : PaperSpec.fbsde_exists_M2 := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσm hbm hfm hb0 hσ0 hf0
  have hH0 : AssumptionH1 P S.filtration T 0 gen G α β₁ β₂ L :=
    ⟨hH.measurable, hH.monotone, hH.lipschitz, ⟨memL2At_zero, hH.integrable.coeff⟩⟩
  exact exists_of_base_step hstep hn hm hd hT hH0 hAd hσm hbm hfm hb0 hσ0 hf0
    (fun ξ src hξ hsrc => hbase n m d hn hm hd T hT G α β₁ β₂ hH.monotone.constants Ω P S gen
      ξ src hξ hsrc) hH.integrable.init

/-- In the second case of (H.1)(1) (`0 < α`, `0 < β₂`, `G` of rank `n`), a generator satisfying
(H.1) with `β₁` satisfies it with `β₁` replaced by `0`. -/
lemma assumptionH1_beta₁_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} {n m d : ℕ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ} (hα : 0 < α)
    (hβ₂ : 0 < β₂) (hrk : G.rank = n) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L) :
    AssumptionH1 P 𝓕 T ξ₀ gen G α 0 β₂ L := by
  have hc := hH.monotone.constants
  have hnm : n ≤ m := by
    have := hc.rank
    rw [hrk] at this
    exact this ▸ min_le_left m n
  refine ⟨hH.measurable, ⟨⟨hc.rank, hc.alpha_nonneg, le_rfl, hc.beta₂_nonneg, by linarith,
    by linarith, fun h => absurd h (not_lt.2 hnm), hc.alpha_pos_of_gt, hc.beta₂_pos_of_gt⟩,
    fun t ht X₁ X₂ Y₁ Y₂ Z₁ Z₂ h1 h2 h3 h4 h5 h6 => ?_, hH.monotone.terminal⟩, hH.lipschitz,
    hH.integrable⟩
  have h := hH.monotone.coeff t ht X₁ X₂ Y₁ Y₂ Z₁ Z₂ h1 h2 h3 h4 h5 h6
  refine h.trans ?_
  have hy : 0 ≤ (∫ ω, ‖Matrix.toEuclideanLin G.transpose (Y₁ ω - Y₂ ω)‖ ^ 2 ∂P)
      + ∫ ω, ‖Mat.leftMul G.transpose (Z₁ ω - Z₂ ω)‖ ^ 2 ∂P :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  nlinarith [mul_nonneg hc.beta₁_nonneg hy]

/-- **Existence in the second case of (H.1)(1) from the decoupled base case.** With `0 < α`,
`0 < β₂` and `G` of rank `n`, the generator satisfies (H.1) with `β₁ = 0`, and the continuation
can start from the decoupled linear system (`linear_fbsde_solvable_decoupled`). -/
theorem fbsde_exists_M2_rankN_of_decoupled (hbase : PaperSpec.linear_fbsde_solvable_decoupled)
    (hstep : PaperSpec.cont_step) : PaperSpec.fbsde_exists_M2_rankN := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hα hβ₂ hrk hH hAd hσm hbm hfm hb0
    hσ0 hf0
  have hH' := assumptionH1_beta₁_zero hα hβ₂ hrk hH
  have hH0 : AssumptionH1 P S.filtration T 0 gen G α 0 β₂ L :=
    ⟨hH'.measurable, hH'.monotone, hH'.lipschitz, ⟨memL2At_zero, hH'.integrable.coeff⟩⟩
  exact exists_of_base_step hstep hn hm hd hT hH0 hAd hσm hbm hfm hb0 hσ0 hf0
    (fun ξ src hξ hsrc => hbase n m d hn hm hd T hT G β₂ hβ₂.le Ω P S gen ξ src hξ hsrc)
    hH.integrable.init

end Reduction

section Witness

/-- The hypotheses of `fbsde_exists_M2` hold together: on a Brownian setting `S` in dimension one
read on `[0, 1]`, `terminalGenerator S 1` satisfies (H.1), has adapted, jointly measurable
coefficients, and `b, σ, f (·, ·, 0, δ₀) ∈ ℳ²`. -/
theorem fbsde_exists_M2_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      (terminalGenerator S 1).DriftMeasurableW2 1 ∧
      (terminalGenerator S 1).DriverMeasurableW2 1 ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).b ω t 0 (Measure.dirac 0)) ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).σ ω t 0 (Measure.dirac 0)) ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).f ω t 0 (Measure.dirac 0)) := by
  obtain ⟨Ω, _, P, _, S, h1, ha, hσ, hb, hf, hb0, -⟩ := fbsde_unique_measurable_hypotheses
  have hσe : (fun t ω => (terminalGenerator S 1).σ ω t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : Ω) => Mat.identity 1 := by
    funext t ω
    ext i
    simp [terminalGenerator, Triple.z]
  have hfe : (fun t ω => (terminalGenerator S 1).f ω t 0 (Measure.dirac 0))
      = fun (_ : ℝ) (_ : Ω) => (0 : Vec 1) := rfl
  refine ⟨Ω, _, P, _, S, h1, ha, hσ, hb, hf, hb0, ?_, ?_⟩
  · rw [hσe]; exact Bridges.inM2_const _
  · rw [hfe]; exact Bridges.inM2_const _

/-- The hypotheses of `cont_stability` hold together, with one solution taken twice: on a
Brownian setting `S` in dimension one read on `[0, 1]`, `terminalGenerator S 1` satisfies (H.1),
has adapted, jointly measurable coefficients and `b(·, ·, 0, δ₀) ∈ ℳ²`, the zero sources are
admissible, and `(termX S, termY S, termZ)` solves the interpolated system at `λ = 1` with the
zero sources. -/
theorem cont_stability_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P (S.restrict 1).filtration 1 0 (terminalGenerator S 1) 1 0 1 0 1 ∧
      MemL2At P ((S.restrict 1).filtration 0) (0 : Ω → Vec 1) ∧
      (terminalGenerator S 1).IsAdapted (S.restrict 1).filtration 1 ∧
      (terminalGenerator S 1).SigmaMeasurableW2 1 ∧
      (terminalGenerator S 1).DriftMeasurableW2 1 ∧
      (terminalGenerator S 1).DriverMeasurableW2 1 ∧
      InM2 P (S.restrict 1).filtration 1
        (fun t ω => (terminalGenerator S 1).b ω t 0 (Measure.dirac 0)) ∧
      (0 : ContSources Ω 1 1 1).Admissible P (S.restrict 1).filtration 1 ∧
      PaperSolutionLambda (S.restrict 1) 1 0 0 1 0 (terminalGenerator S 1) 0 (termX S) (termY S)
        termZ := by
  obtain ⟨Ω, _, P, _, S, h1, ha, hσ, hb, hf, hb0, hsol⟩ := fbsde_unique_measurable_hypotheses
  refine ⟨Ω, _, P, _, S, h1, memL2At_zero, ha, hσ, hb, hf, hb0, zero_admissible _ 1, ?_⟩
  change PaperSolutionAE (S.restrict 1) 0 ((terminalGenerator S 1).interp 1 0 0 1 0) (termX S)
    (termY S) termZ
  rw [interp_one_zero]
  exact hsol

end Witness

end Acceptance

end MVFBSDE
