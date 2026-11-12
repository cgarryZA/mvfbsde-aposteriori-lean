/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section4
import MVFBSDE.Examples.LinearGenerator
import LevyStochCalc.Brownian.StandardBorel
import LevyStochCalc.Brownian.ItoL2CompletionQuadVar

/-!
# The bound of the estimator by `ERR` in Theorem 4.2 fails

The display (4.reliable_T) of Theorem 4.2 bounds `ℰ_π(X̂, Ŷ, Ẑ)` by
`C (ω̄(τ_N)² + R_π(X, Y, Z) + ERR(X̂, Ŷ, Ẑ))`. The values `X̂_N, Ŷ_N` never enter `ERR`, while the
terminal term of `ℰ_π` contains them. In dimension one, with `ξ₀ = 0` and the linear generator
`b = -y`, `σ = -z`, `f = x`, `g = x` (constant in time, so (H.2) holds with `ω̄ = 0`), the zero
triple solves (1.1); the deterministic triple that is zero except `X̂_N = 1` lies in `𝒮_N^0`,
has `ERR = R_π = 0` and `ℰ_π ≥ 𝔼|Ŷ_N - g(X̂_N)|² = 1`.

* `reliable_T_counterexample`: on every probability space with a Brownian setting in dimension
  one, the printed bound fails for every `C` and every `N`.
* `completedSetting`: the Brownian setting on the completion of a space carrying a Brownian
  motion, with `𝓕₀` trivial; `reliable_T_counterexample_complete` gives the failure on such a
  complete space, with the right-continuous augmented filtration.
* `reliable_T`, `a_posterior_conts`: the printed display (4.reliable_T) and the printed
  Theorem 4.2 are false, refuted on that setting.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Zero

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma extendByZero_zero (T : ℝ) : extendByZero T (fun (_ : ℝ) (_ : Ω) => (0 : E)) = 0 := by
  funext s ω
  simp [extendByZero]

lemma inM2_zero (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    InM2 P 𝓕 T (fun (_ : ℝ) (_ : Ω) => (0 : E)) where
  adapted _ _ := stronglyMeasurable_const
  measurable := by simp only [extendByZero_zero]; exact measurable_const
  sq_integrable := by simp

lemma isItoIntegrand_zero (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) {k d : ℕ} :
    IsItoIntegrand P 𝓕 T (fun (_ : ℝ) (_ : Ω) => (0 : Mat k d)) where
  measurable := by simp only [extendByZero_zero]; exact measurable_const
  progressive t _ := by
    beta_reduce
    have h : (fun p : Ω × ℝ => (Set.Icc 0 t).indicator (fun _ => (0 : Mat k d)) p.2) =
        fun _ => 0 := by
      funext p; by_cases hp : p.2 ∈ Set.Icc 0 t <;> simp [hp]
    rw [h]; exact stronglyMeasurable_const
  sq_integrable := by simp

end Zero

omit [IsProbabilityMeasure P] in
/-- A one-dimensional Itô integral of the zero integrand is zero almost surely. -/
lemma ito_ae_zero [IsProbabilityMeasure P] (W : BrownianMotion P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ) (H : Ω → ℝ → ℝ)
    (hm : Measurable (Function.uncurry H))
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ H)
    (hs : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (h0 : ∀ ω s, H ω s = 0) (t : ℝ) :
    LevyStochCalc.Brownian.Ito.stochasticIntegral W ℱ hℱ H hm hp hs t =ᵐ[P] 0 := by
  unfold LevyStochCalc.Brownian.Ito.stochasticIntegral
  rcases le_or_gt t 0 with ht | ht
  · exact LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos W ℱ hℱ H hm hp
      hs ht
  · have hsq := LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_lintegral_sq W ℱ hℱ H hm
      hp hs ht.le
    simp only [h0, nnnorm_zero, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, lintegral_zero] at hsq
    have hmeas := (LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_memLp W ℱ hℱ H hm hp hs
      t).aestronglyMeasurable
    have h2 := (lintegral_eq_zero_iff' (hmeas.aemeasurable.nnnorm.coe_nnreal_ennreal.pow_const
      2)).1 hsq
    filter_upwards [h2] with ω hω
    simpa using hω

/-- The Itô integral of an integrand that vanishes identically is zero almost surely. -/
lemma itoIntegral_ae_zero {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) (h0 : ∀ s ω, H s ω = 0) (t : ℝ) :
    S.itoIntegral hH t =ᵐ[P] 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ (a : Fin k) (j : Fin d),
      LevyStochCalc.Brownian.Ito.stochasticIntegral (S.motion.W j) S.filtration
        (S.isBrownianFiltration j) (fun ω' s => extendByZero T H s ω' (a, j))
        ((hH.measurable_entry a) j) ((hH.progressive_entry a) j)
        ((hH.lintegral_entry_lt_top a) j) t ω = 0 := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j
    exact ito_ae_zero _ _ _ _ _ _ _ (fun ω' s => by simp [extendByZero, h0]) t
  filter_upwards [hall] with ω hω
  ext a
  simp [BrownianSetting.itoIntegral, MultidimBrownianMotion.stochasticIntegral, hω]

/-- The zero triple solves (1.1) for the linear generator in dimension one with `ξ₀ = 0`. -/
lemma solves_zero (S : BrownianSetting P 1) (T : ℝ) :
    SolvesMVFBSDE S T 0 (linearGenerator Ω 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have hσ : (fun s ω => (linearGenerator Ω 1).σ ω s
      (tripleProcess (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
        (fun _ _ => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
        (fun _ _ => (0 : Mat 1 1)) s))) = fun _ _ => 0 := by
    funext s ω
    simp [linearGenerator, tripleProcess, Triple.mk, Triple.z]
    rfl
  have hσmem : IsItoIntegrand P S.filtration T fun s ω => (linearGenerator Ω 1).σ ω s
      (tripleProcess (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
        (fun _ _ => (0 : Mat 1 1)) s ω)
      (law P (tripleProcess (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
        (fun _ _ => (0 : Mat 1 1)) s)) := by
    rw [hσ]; exact isItoIntegrand_zero _ _
  refine
    { X_mem := inM2_zero _ _
      Y_mem := inM2_zero _ _
      Z_mem := isItoIntegrand_zero _ _
      σ_mem := hσmem
      b_integrable := ae_of_all _ fun ω => by
        simp [linearGenerator, tripleProcess, Triple.mk, Triple.y]
      f_integrable := ae_of_all _ fun ω => by
        simp [linearGenerator, tripleProcess, Triple.mk, Triple.x]
      forward := fun t _ => ?_
      backward := fun t _ => ?_ }
  · filter_upwards [itoIntegral_ae_zero S hσmem (fun s ω => congrFun (congrFun hσ s) ω) t]
      with ω hω
    have hz : (WithLp.toLp 2 fun _ : Fin 1 => (0 : ℝ)) = 0 := rfl
    simp only [linearGenerator, tripleProcess, Triple.mk, Triple.y] at hω ⊢
    rw [hω]
    simp [hz]
  · filter_upwards [itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T)
        (fun _ _ => rfl) t,
      itoIntegral_ae_zero S (isItoIntegrand_zero (P := P) S.filtration T) (fun _ _ => rfl) T]
      with ω hω hωT
    have hz : (WithLp.toLp 2 fun _ : Fin 1 => (0 : ℝ)) = 0 := rfl
    rw [hω, hωT]
    simp [hz, linearGenerator, tripleProcess, Triple.mk, Triple.x]

/-- The unit vector of `ℝ¹`. -/
def e₁ : Vec 1 := EuclideanSpace.single 0 1

/-- The forward component of the counterexample: zero except `X̂_N = e₁`. -/
def bumpX (N : ℕ) : Fin (N + 1) → Ω → Vec 1 := fun i _ => if i = Fin.last N then e₁ else 0

lemma inSN0_bump (S : BrownianSetting P 1) (T : ℝ) (N : ℕ) :
    InSN0 P S.filtration T N (S.gridW T N)
      (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => (0 : Mat 1 1))) := by
  have hc : ∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] (U : Fin k → E),
      GridAdaptedL2 P S.filtration T N (fun i (_ : Ω) => U i) :=
    fun U i => ⟨stronglyMeasurable_const, memLp_const (U i)⟩
  have h0 := MVFBSDE.zero_inSN (n := 1) (m := 1) P S.filtration T N (S.gridW T N)
  refine ⟨⟨hc (fun i => if i = Fin.last N then e₁ else 0), hc (fun _ => 0), hc (fun _ => 0),
    h0.M, h0.M_zero, h0.martingale, h0.orthogonal⟩, fun _ => ae_of_all _ fun _ => rfl⟩

omit [IsProbabilityMeasure P] in
lemma zBar_zero (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) (N : ℕ) (i : Fin N) :
    zBar P 𝓕 T N (fun (_ : ℝ) (_ : Ω) => (0 : Mat 1 1)) i = 0 := by
  funext ω
  simp [zBar]

/-- On every Brownian setting in dimension one, the bound (4.reliable_T) fails for the linear
generator, the zero solution and the triple that is zero except `X̂_N = e₁`, for every `C` and
every `N ≥ 1`. -/
theorem reliable_T_counterexample (S : BrownianSetting P 1) (C : ℝ) (N : ℕ) :
    ¬ estimator P 1 N 0 (linearGenerator Ω 1) (S.gridW 1 N)
          (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => 0))
        ≤ ENNReal.ofReal C * ((fun _ : ℝ≥0∞ => (0 : ℝ≥0∞)) (ENNReal.ofReal (stepSize 1 N)) ^ 2
          + pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
              (fun _ _ => (0 : Mat 1 1))
          + errCont P 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
              (fun _ _ => (0 : Mat 1 1)) (bumpX N) (fun _ _ => 0) (fun _ _ => 0)) := by
  have hR : pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1)) = 0 := by
    simp [pathRegularity, zBar_zero, meanSq]
  have hE : errCont P 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
      (fun _ _ => (0 : Mat 1 1)) (bumpX N) (fun _ _ => 0) (fun _ _ => 0) = 0 := by
    have : ∀ i : Fin N, bumpX (Ω := Ω) N i.castSucc = fun _ => 0 := by
      intro i; funext ω; simp [bumpX, Fin.castSucc_ne_last]
    simp [errCont, meanSq, this]
  have hterm : (1 : ℝ≥0∞) ≤ estimator P 1 N 0 (linearGenerator Ω 1) (S.gridW 1 N)
      (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => 0)) := by
    unfold estimator
    refine le_trans ?_ (le_add_right (le_add_right (le_add_left le_rfl)))
    simp [meanSq, Tuple.ofTriple, bumpX, linearGenerator, e₁, enorm_eq_nnnorm]
  rw [hR, hE]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    nonpos_iff_eq_zero]
  intro h
  rw [h] at hterm
  exact absurd hterm (by simp)

section Completion

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]

instance isProbabilityMeasure_completion : IsProbabilityMeasure P₀.completion :=
  ⟨by rw [Measure.completion_apply]; exact measure_univ⟩

omit [IsProbabilityMeasure P₀] in
/-- The identity from the completed space to the space is measure preserving. -/
lemma measurePreserving_completion :
    @MeasurePreserving (NullMeasurableSpace Ω₀ P₀) Ω₀ NullMeasurableSpace.instMeasurableSpace _
      id P₀.completion P₀ := by
  have hm : @Measurable (NullMeasurableSpace Ω₀ P₀) Ω₀ NullMeasurableSpace.instMeasurableSpace _
      id := fun s hs => MeasurableSet.nullMeasurableSet (μ := P₀) hs
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  rfl

/-- The Brownian setting on the completion of a space carrying a Brownian motion `W`, with the
trivial initial σ-algebra. -/
def completedSetting {d : ℕ} (W : MultidimBrownianMotion P₀ d) :
    BrownianSetting P₀.completion d where
  motion := W.comap measurePreserving_completion
  initial := ⊥
  initial_le := bot_le
  indep_initial := by exact indep_bot_left _

end Completion

/-- In the paper's class: on a complete probability space carrying a one-dimensional Brownian
motion, with the trivial initial σ-algebra and the right-continuous augmented filtration of
`S.filtration`, the bound (4.reliable_T) fails for every `C` and every `N`. -/
theorem reliable_T_counterexample_complete :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      P.IsComplete ∧ ∃ S : BrownianSetting P 1, S.initial = ⊥ ∧
        S.filtration.IsRightContinuous ∧ ∀ (C : ℝ) (N : ℕ),
        ¬ estimator P 1 N 0 (linearGenerator Ω 1) (S.gridW 1 N)
            (Tuple.ofTriple (bumpX N) (fun _ _ => 0) (fun _ _ => 0))
          ≤ ENNReal.ofReal C * ((fun _ : ℝ≥0∞ => (0 : ℝ≥0∞)) (ENNReal.ofReal (stepSize 1 N)) ^ 2
            + pathRegularity P S.filtration 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1))
            + errCont P 1 N (fun _ _ => (0 : Vec 1)) (fun _ _ => (0 : Vec 1))
                (fun _ _ => (0 : Mat 1 1)) (bumpX N) (fun _ _ => 0) (fun _ _ => 0)) := by
  obtain ⟨Ω₀, _, P₀, _, -, ⟨W⟩⟩ := MultidimBrownianMotion.exists_standardBorel.{0} 1
  exact ⟨NullMeasurableSpace Ω₀ P₀, inferInstance, P₀.completion, inferInstance,
    Measure.completion.isComplete P₀, completedSetting W, rfl,
    (completedSetting W).isRightContinuous_filtration,
    fun C N => reliable_T_counterexample _ C N⟩

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), the bound
of the estimator by `ERR`, is false. -/
theorem reliable_T : ¬ PaperSpec.reliable_T := by
  intro h
  obtain ⟨Ω, _, P, _, -, S, -, -, hS⟩ := reliable_T_counterexample_complete
  obtain ⟨C, -, N₀, hN⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S 0
    (linearGenerator Ω 1) 1 1 1 1 1
    (linearGenerator_assumptionH1 P S.filtration 1 memL2At_zero) (fun _ => 0)
    (timeRegularity_of_const 1 _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl))
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (solves_zero S 1)
  exact hS C (max N₀ 1) (hN (max N₀ 1) (le_max_right _ _) (le_max_left _ _) (bumpX _)
    (fun _ _ => 0) (fun _ _ => 0) (inSN0_bump S 1 _))

/-- Theorem 4.2 (Theorem 4.3 of the journal version) as printed, its four inequalities under one
constant, is false: its second inequality is the bound (4.reliable_T). -/
theorem a_posterior_conts : ¬ PaperSpec.a_posterior_conts := by
  intro h
  obtain ⟨Ω, _, P, _, -, S, -, -, hS⟩ := reliable_T_counterexample_complete
  obtain ⟨C, -, N₀, hN⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S 0
    (linearGenerator Ω 1) 1 1 1 1 1
    (linearGenerator_assumptionH1 P S.filtration 1 memL2At_zero) (fun _ => 0)
    (timeRegularity_of_const 1 _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl))
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (solves_zero S 1)
  exact hS C (max N₀ 1) (hN (max N₀ 1) (le_max_right _ _) (le_max_left _ _) (bumpX _)
    (fun _ _ => 0) (fun _ _ => 0) (inSN0_bump S 1 _)).2.1

end MVFBSDE.Acceptance
