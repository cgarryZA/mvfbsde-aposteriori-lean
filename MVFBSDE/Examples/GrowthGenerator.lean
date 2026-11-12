/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.FutureDrift

/-!
# A diffusion coefficient that turns the noise into a drift of order `√τ`

On the coin space, in dimensions `n = m = d = 1`, the generator `growthGenerator` has `b = 0`,
`σ(ω, t, x, y, z, μ) = -z + coinSign t ω · x`, `f = x` and `g = x`. At a grid time `t_i` the
coin of index `t_i` drives the step `ΔW_i = √τ_N coinSign t_i` of the coin walk, so
`σ ΔW_i = -z ΔW_i + √τ_N x`: the coefficient reads the coin of the current step, and the forward
equation grows like `(1 + √τ_N)^i`. The coefficient vanishes at the origin, and the generator
satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`
(`growthGenerator_assumptionH1`).

* `growTuple N` is the deterministic solution of (2.1) with initial value `1`
  (`growTuple_isSolution`): `X_i = (1 + √τ_N)^i`, `Y_i = (1 + √τ_N)^{N+1} - √τ_N (1 + √τ_N)^i`,
  `Z = 0`, `M = 0`.
* With `T = 1`, the zero tuple has estimator `1` for the initial value `1`
  (`estimator_zero_growthGenerator`), and its squared error against `growTuple N` is at least `N`
  (`errorSq_zero_growTuple_ge`).

The coin filtration is neither right-continuous nor complete, and `σ` is not shown measurable
jointly in `(ω, t)`, all of which the paper assumes: this example lies in the class of the Lean
definitions, which is wider than the paper's.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE

/-- The generator in dimension one with `b = 0`, `σ = -z + coinSign t · x`, `f = x`, `g = x`. -/
def growthGenerator : Generator CoinSpace 1 1 1 where
  b _ _ _ _ := 0
  σ ω t θ _ := -θ.z + (coinSign t ω * θ.x 0) • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

lemma continuous_coord : Continuous fun v : Vec 1 => v 0 :=
  (EuclideanSpace.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ).continuous

lemma abs_coord_le (v : Vec 1) : |v 0| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0

/-- `growthGenerator` is measurable. -/
lemma growthGenerator_isMeasurable (T : ℝ) :
    growthGenerator.IsMeasurable (m0 := MeasurableSpace.pi) T where
  b _ _ _ _ := measurable_const
  σ t _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg.add
    (Measurable.smul_const (((measurable_coinSign_pi t).comp measurable_fst).mul
      (continuous_coord.measurable.comp (Triple.continuous_x.measurable.comp measurable_snd))) _)
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

/-- `growthGenerator` satisfies (H.1)(2) with `L = 2`. -/
lemma growthGenerator_lipschitz (P : Measure CoinSpace) (T : ℝ) :
    LipschitzH1 P T growthGenerator 2 where
  nonneg := zero_le_two
  ae := Filter.Eventually.of_forall fun ω => by
    have hW : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ₁ μ₂ : Measure E),
        0 ≤ (wasserstein2 μ₁ μ₂).toReal := fun _ _ => ENNReal.toReal_nonneg
    refine ⟨fun t _ => ⟨fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_, fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_,
      fun θ₁ θ₂ μ₁ _ μ₂ _ => ?_⟩, fun x₁ x₂ ν₁ _ ν₂ _ => ?_⟩
    · have := hW μ₁ μ₂
      change ‖(0 : Vec 1) - 0‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · have hz := Triple.norm_z_le (θ₁ - θ₂)
      have hx := Triple.norm_x_le (θ₁ - θ₂)
      have hc := abs_coord_le (θ₁ - θ₂).x
      have := hW μ₁ μ₂
      have heq : (-θ₁.z + (coinSign t ω * θ₁.x 0) • Mat.identity 1)
          - (-θ₂.z + (coinSign t ω * θ₂.x 0) • Mat.identity 1)
          = -(θ₁ - θ₂).z + (coinSign t ω * (θ₁ - θ₂).x 0) • Mat.identity 1 := by
        simp only [Triple.z_sub, Triple.x_sub, PiLp.sub_apply, mul_sub, sub_smul]; abel
      change ‖(-θ₁.z + (coinSign t ω * θ₁.x 0) • Mat.identity 1)
          - (-θ₂.z + (coinSign t ω * θ₂.x 0) • Mat.identity 1)‖ ≤ _
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_identity_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_coinSign, one_mul]
      linarith
    · have := Triple.norm_x_le (θ₁ - θ₂)
      have := hW μ₁ μ₂
      change ‖θ₁.x - θ₂.x‖ ≤ _
      rw [← Triple.x_sub]
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    · have := hW ν₁ ν₂
      change ‖x₁ - x₂‖ ≤ _
      nlinarith [norm_nonneg (x₁ - x₂)]

/-- The constants `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4` satisfy the conditions of (H.1)(1). -/
lemma monotonicityConstants_growth :
    MonotonicityConstants (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 4) where
  rank := by simp
  alpha_nonneg := zero_le_one
  beta₁_nonneg := le_rfl
  beta₂_nonneg := by norm_num
  alpha_add_beta₁_pos := by norm_num
  beta₁_add_beta₂_pos := by norm_num
  beta₁_pos_of_lt h := absurd h (lt_irrefl 1)
  alpha_pos_of_gt h := absurd h (lt_irrefl 1)
  beta₂_pos_of_gt h := absurd h (lt_irrefl 1)

/-- `growthGenerator` satisfies (H.1)(1) with `G = I_1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`. -/
lemma growthGenerator_monotone (P : Measure CoinSpace) (T : ℝ) :
    MonotonicityH1 P T growthGenerator 1 1 0 (3 / 4) where
  constants := monotonicityConstants_growth
  coeff t _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX₁ hX₂ hY₁ hY₂ hZ₁ hZ₂ := by
    simp only [growthGenerator, Triple.x_mk, Triple.z_mk, Matrix.transpose_one,
      toEuclideanLin_one_apply, Mat.leftMul_one, sub_self, inner_zero_left, integral_zero,
      zero_add, neg_zero, zero_mul, zero_sub]
    set I := Mat.identity 1
    have hσ : ∀ ω, ⟪(-Z₁ ω + (coinSign t ω * X₁ ω 0) • I) - (-Z₂ ω + (coinSign t ω * X₂ ω 0) • I),
        Z₁ ω - Z₂ ω⟫_ℝ = -‖Z₁ ω - Z₂ ω‖ ^ 2
          + (coinSign t ω * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ := fun ω => by
      have : (-Z₁ ω + (coinSign t ω * X₁ ω 0) • I) - (-Z₂ ω + (coinSign t ω * X₂ ω 0) • I)
          = -(Z₁ ω - Z₂ ω) + (coinSign t ω * (X₁ ω 0 - X₂ ω 0)) • I := by
        rw [mul_sub, sub_smul]; abel
      rw [this, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hX : ∀ ω, ⟪-X₁ ω + X₂ ω, X₁ ω - X₂ ω⟫_ℝ = -‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      rw [neg_add_eq_sub, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq]
    simp only [hσ, hX, integral_neg]
    have iX := integrable_norm_sq_sub hX₁ hX₂
    have iZ := integrable_norm_sq_sub hZ₁ hZ₂
    have hb : ∀ ω, |(coinSign t ω * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ|
        ≤ ‖X₁ ω - X₂ ω‖ * ‖Z₁ ω - Z₂ ω‖ := fun ω => by
      rw [abs_mul, abs_mul, abs_coinSign, one_mul]
      have h1 := abs_coord_le (X₁ ω - X₂ ω)
      have h2 := abs_real_inner_le_norm I (Z₁ ω - Z₂ ω)
      rw [norm_identity_one, one_mul] at h2
      simp only [PiLp.sub_apply] at h1
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hpt : ∀ ω, -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (coinSign t ω * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ
        ≤ (1 / 4) * ‖X₁ ω - X₂ ω‖ ^ 2 := fun ω => by
      nlinarith [abs_le.1 (hb ω), sq_nonneg (‖X₁ ω - X₂ ω‖ / 2 - ‖Z₁ ω - Z₂ ω‖)]
    have hmeas : AEStronglyMeasurable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (coinSign t ω * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P :=
      iZ.1.neg.add (((measurable_coinSign_pi t).aestronglyMeasurable.mul
        (continuous_coord.comp_aestronglyMeasurable (hX₁.sub hX₂).1)).mul
        (aestronglyMeasurable_const.inner (hZ₁.sub hZ₂).1))
    have ia : Integrable (fun ω => -‖Z₁ ω - Z₂ ω‖ ^ 2
        + (coinSign t ω * (X₁ ω 0 - X₂ ω 0)) * ⟪I, Z₁ ω - Z₂ ω⟫_ℝ) P := by
      refine Integrable.mono' ((iX.add iZ).add iZ) hmeas (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hb ω, sq_nonneg (‖X₁ ω - X₂ ω‖ - ‖Z₁ ω - Z₂ ω‖)]
    have hmono := integral_mono ia (iX.const_mul (1 / 4)) hpt
    rw [integral_const_mul] at hmono
    linarith
  terminal X₁ X₂ _ _ := by
    simp only [growthGenerator, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul,
      le_refl]

/-- `growthGenerator` satisfies (H.1)(3) with the initial value `oneInit`. -/
lemma growthGenerator_integrable (T : ℝ) :
    IntegrabilityH1 coinMeasure coinFiltration T oneInit growthGenerator where
  init := memL2At_const _
  coeff :=
    { b := fun _ _ => memL2At_const _
      σ := fun _ _ => by simpa [growthGenerator] using memL2At_const (0 : Mat 1 1)
      f := fun _ _ => by simpa [growthGenerator] using memL2At_const (0 : Vec 1)
      g := memL2At_const _ }

/-- `growthGenerator` satisfies (H.1) with `oneInit`, `G = I_1`, `α = 1`, `β₁ = 0`,
`β₂ = 3/4` and `L = 2`. -/
theorem growthGenerator_assumptionH1 (T : ℝ) :
    AssumptionH1 coinMeasure coinFiltration T oneInit growthGenerator 1 1 0 (3 / 4) 2 where
  measurable := growthGenerator_isMeasurable T
  monotone := growthGenerator_monotone _ T
  lipschitz := growthGenerator_lipschitz _ T
  integrable := growthGenerator_integrable T

/-- The deterministic 4-tuple `X_i = r^i`, `Y_i = r^{N+1} - √τ_N r^i`, `Z = 0`, `M = 0` with
`r = 1 + √τ_N`, for `T = 1`. -/
def growTuple (N : ℕ) : Tuple CoinSpace 1 1 1 N where
  X i _ := (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ) • EuclideanSpace.single 0 1
  Y i _ := ((1 + Real.sqrt (stepSize 1 N)) ^ (N + 1)
    - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ))
      • EuclideanSpace.single 0 1
  Z _ _ := 0
  M _ _ := 0

lemma growTuple_inSN (N : ℕ) (W : Fin (N + 1) → CoinSpace → Vec 1) :
    InSN coinMeasure coinFiltration 1 N W (growTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) coinMeasure coinFiltration 1 N W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

/-- `growTuple N` solves (2.1) for `growthGenerator`, the coin walk and the initial value `1`. -/
lemma growTuple_solvesScheme (N : ℕ) :
    SolvesScheme coinMeasure 1 N oneInit growthGenerator (coinWalk 1 N) (growTuple N) where
  forward i := ae_of_all _ fun ω => by
    rw [increment_coinWalk]
    ext k; fin_cases k
    have h1 := coinSign_sq (gridTime 1 N i) ω
    simp [growthGenerator, Tuple.Θ, growTuple, Mat.identity, pow_succ]
    linear_combination (-(Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ))) * h1
  backward i := ae_of_all _ fun ω => by
    have h2 := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
    ext k; fin_cases k
    simp [growthGenerator, Tuple.Θ, growTuple, pow_succ]
    linear_combination (-(1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)) * h2
  initial := ae_of_all _ fun ω => by simp [growTuple, oneInit]
  terminal := ae_of_all _ fun ω => by
    ext k; fin_cases k
    simp [growthGenerator, growTuple, pow_succ]
    ring

lemma growTuple_isSolution (N : ℕ) :
    IsSolution coinMeasure coinFiltration 1 N oneInit growthGenerator (coinWalk 1 N)
      (growTuple N) :=
  ⟨growTuple_inSN N _, growTuple_solvesScheme N⟩

/-- A solution of (2.1) solves (2.3) with `λ = 1` and zero sources, for any `G, β₁, β₂`. -/
lemma solvesLambda_one_of_solvesScheme {Ω : Type*} {_ : MeasurableSpace Ω} {n m d N : ℕ}
    {P : Measure Ω} {T : ℝ}
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d}
    {u : Tuple Ω n m d N} (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (h : SolvesScheme P T N ξ₀ gen W u) : SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen 0 W u where
  forward i := (h.forward i).mono fun ω hω => by rw [hω]; simp
  backward i := (h.backward i).mono fun ω hω => by rw [hω]; simp
  initial := h.initial
  terminal := h.terminal.mono fun ω hω => by rw [hω]; simp

lemma meanSq_single_one {P : Measure CoinSpace} [IsProbabilityMeasure P] (c : ℝ) :
    meanSq P (fun _ => c • (EuclideanSpace.single 0 1 : Vec 1)) = ENNReal.ofReal (c ^ 2) := by
  unfold meanSq
  rw [lintegral_const, measure_univ, mul_one, enorm_sq_eq_ofReal, norm_smul, mul_pow,
    PiLp.norm_single, norm_one, one_pow, mul_one, Real.norm_eq_abs, sq_abs]

/-- The estimator of the zero tuple for `growthGenerator` and the initial value `1` is `1`. -/
lemma estimator_zero_growthGenerator (T : ℝ) (N : ℕ) (W : Fin (N + 1) → CoinSpace → Vec 1) :
    estimator coinMeasure T N oneInit growthGenerator W 0 = 1 := by
  have he : meanSq coinMeasure (fun ω => (0 : Tuple CoinSpace 1 1 1 N).X 0 ω - oneInit ω) = 1 := by
    have := meanSq_single_one (P := coinMeasure) (-1)
    simp only [neg_one_sq, ENNReal.ofReal_one, neg_smul, one_smul] at this
    simpa [oneInit] using this
  unfold estimator
  rw [he]
  simp [growthGenerator, meanSq]

/-- With `T = 1`, the squared error of the zero tuple against `growTuple N` is at least `N`: its
forward term at `t_N` is `(1 + √τ_N)^{2N} ≥ (N √τ_N)² = N`. -/
lemma errorSq_zero_growTuple_ge {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal N ≤ errorSq coinMeasure 1 N 0 (growTuple N) := by
  set s := Real.sqrt (stepSize 1 N)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 / N := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (N : ℝ) * s ≤ (1 + s) ^ N := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ s by linarith) N
    linarith
  have hsq : (N : ℝ) ≤ ((1 + s) ^ N) ^ 2 := by
    have h1 : (N : ℝ) = ((N : ℝ) * s) ^ 2 := by
      rw [mul_pow, hs2]; field_simp
    rw [h1]
    exact pow_le_pow_left₀ (by positivity) hpow 2
  have hX : meanSq coinMeasure (fun ω => (0 : Tuple CoinSpace 1 1 1 N).X (Fin.last N) ω
      - (growTuple N).X (Fin.last N) ω) = ENNReal.ofReal (((1 + s) ^ N) ^ 2) := by
    have := meanSq_single_one (P := coinMeasure) (-(1 + s) ^ N)
    rw [neg_sq] at this
    rw [← this]
    congr 1
    funext ω
    simp [growTuple, s, neg_smul]
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [← hX]
  unfold errorSq
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_self_add)
  refine le_trans ?_ (le_iSup _ (Fin.last N))
  exact le_self_add

/-- The zero tuple solves (2.1) for `growthGenerator` with initial value `0`. -/
lemma zero_solvesScheme_growthGenerator (N : ℕ) (W : Fin (N + 1) → CoinSpace → Vec 1) :
    SolvesScheme coinMeasure 1 N 0 growthGenerator W 0 where
  forward _ := ae_of_all _ fun ω => by simp [growthGenerator]
  backward _ := ae_of_all _ fun ω => by simp [growthGenerator]
  initial := ae_of_all _ fun _ => rfl
  terminal := ae_of_all _ fun _ => rfl

/-- No real `C` bounds the squared error of the zero tuple against `growTuple N` for all large
`N`. -/
lemma not_errorSq_zero_growTuple_le (C : ℝ) (N₀ : ℕ)
    (h : ∀ N : ℕ, 1 ≤ N → N₀ ≤ N → errorSq coinMeasure 1 N 0 (growTuple N) ≤ ENNReal.ofReal C) :
    False := by
  set N := N₀ + ⌈C⌉₊ + 1
  have hN : 1 ≤ N := by omega
  have h1 := (errorSq_zero_growTuple_ge hN).trans (h N hN (by omega))
  rw [ENNReal.ofReal_le_ofReal_iff'] at h1
  have hC : C < N := by
    have := Nat.le_ceil C
    simp only [N]; push_cast; linarith
  rcases h1 with h1 | h1
  · linarith
  · have : (0 : ℝ) < N := by exact_mod_cast hN
    linarith

end MVFBSDE
