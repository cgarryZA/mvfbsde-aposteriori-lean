/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5
import MVFBSDEContinuous.Examples5.Measurable
import MVFBSDEContinuous.Examples5.CuckerSmaleY1
import MVFBSDEContinuous.Acceptance.Section4Witnesses
import MVFBSDEContinuous.Acceptance.Section4DeepBSDE

/-!
# Proofs and witnesses for Section 5

Proofs of the statements of `MVFBSDEContinuous.PaperSpec.Section5` that are proved, refutations
of the two false printed claims, and witnesses (`<name>_hypotheses`) for the hypotheses of the
statements proved. A refutation exhibits one Brownian setting (`exists_complete_setting`) and
parameters at which the printed claim fails:

* `lq_H1`: with `c_g = 0` the printed constants `α = c_g`, `β₁ = 0` violate `α + β₁ > 0`.
* `cs_linear_H1_H2`: (H.1)(1) fails for (5.8) with every choice of constants
  (`csGenerator_not_monotone`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

/-! ### Section 5.1 -/

/-- Section 5.1 (lines 3294–3305) as printed is false: at `c_g = 0` (with
`x_0 = T = c_α = σ = c_x = h̄ = 1`) the printed constants `α = c_g = 0`, `β₁ = 0` violate the
condition `α + β₁ > 0` of (H.1)(1). -/
theorem lq_H1 : ¬ PaperSpec.lq_H1 := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨L, hL⟩ := h 1 1 1 1 1 1 0 one_pos one_pos one_pos one_pos one_pos one_pos
    (by norm_num) Ω P S
  exact lt_irrefl _ (pos_of_lq_monotonicityConstants hL.monotone.constants)

theorem lq_H1_pos_cg : PaperSpec.lq_H1_pos_cg := by
  intro x0 T cα s cx h cg _ _ hcα _ hcx hh hcg hcond Ω _ P _ S
  exact ⟨_, lqGenerator_assumptionH1 P S.filtration hcα hcx hh hcg hcond⟩

theorem lq_H2 : PaperSpec.lq_H2 := by
  intro x0 T cα s cx h cg _ _ _ _ _ _ Ω _ P _ _
  exact ⟨_, lqGenerator_timeRegularity P T cα s cx h cg⟩

theorem lq_euler_milstein : PaperSpec.lq_euler_milstein := by
  intro cα s cx h cg T m t x τ dw
  simp [milsteinStep, eulerStep]

theorem lq_parameters : PaperSpec.lq_parameters := by
  refine ⟨by norm_num, fun Ω _ P _ S => ?_⟩
  exact ⟨_, lqGenerator_assumptionH1 P S.filtration (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

lemma meanSq_oneVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℝ) :
    meanSq P (fun ω => oneVec (F ω)) = meanSq P F := by
  simp [meanSq]

lemma integral_oneVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℝ) :
    ∫ ω, oneVec (F ω) ∂P = oneVec (∫ ω, F ω ∂P) := by
  have e : (fun ω => oneVec (F ω)) = fun ω => F ω • oneVec 1 :=
    funext fun ω => by rw [← oneVec_smul, mul_one]
  rw [e, integral_smul_const, ← oneVec_smul, mul_one]

theorem lq_error_estimate : PaperSpec.lq_error_estimate := by
  intro x0 T cα s cx h cg _ _ _ _ _ _ N _ K _ xmin xmax a b Ω _ P _ S w yh zh Xh Yh Zh
  have hw : ∀ i, Measurable (w i) := fun i =>
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp (S.measurable_W _)
  have hy : ∀ i, Measurable (yh i) := fun i =>
    measurable_weightField (measurable_indicatorBasis xmin xmax K) _
  have hz : ∀ i, Measurable (zh i) := fun i =>
    measurable_weightField (measurable_indicatorBasis xmin xmax K) _
  have hX : ∀ i, Measurable (Xh i) := measurable_hybridX hy hw
  have hY : ∀ i, Measurable (Yh i) := measurable_hybridY hy hw
  have hZ : ∀ i, Measurable (Zh i) := measurable_hybridZ hy hz hw
  have hXs : ∀ j : Fin N, Xh j.succ = fun ω => Xh j.castSucc ω
      - 1 / cα * yh j (Xh j.castSucc ω) * stepSize T N
      + s * (w j.succ ω - w j.castSucc ω) := fun j => by
    simp only [Xh, hybridX, Fin.induction_succ]
  have hYc : ∀ j : Fin N, Yh j.castSucc = fun ω => yh j (Xh j.castSucc ω) := fun j => by
    simp only [Yh, hybridY, Fin.lastCases_castSucc]; rfl
  have hYl : Yh (Fin.last N) = fun ω => cg * Xh (Fin.last N) ω := by
    simp only [Yh, hybridY, Fin.lastCases_last]; rfl
  have hX0 : Xh 0 = fun _ => x0 := by simp only [Xh, hybridX, Fin.induction_zero]
  have hdt : ∀ j : Fin N, gridTime T N ((j.succ : Fin (N + 1)) : ℕ)
      - gridTime T N ((j.castSucc : Fin (N + 1)) : ℕ) = stepSize T N := gridTime_succ_sub
  have hΔ : ∀ (j : Fin N) (ω : Ω), increment (S.gridW T N) j ω
      = oneVec (w j.succ ω - w j.castSucc ω) := fun j ω => by
    rw [eq_oneVec (increment (S.gridW T N) j ω)]
    simp [w, increment]
  have hmeas : ∀ j : Fin N, AEMeasurable (Tuple.Θ (Tuple.ofTriple (fun i ω => oneVec (Xh i ω))
      (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))) j) P := fun j =>
    (Triple.continuous_mk.measurable.comp ((continuous_oneVec.measurable.comp (hX _)).prodMk
      ((continuous_oneVec.measurable.comp (hY _)).prodMk
        ((by unfold oneMat; fun_prop : Continuous oneMat).measurable.comp (hZ _))))).aemeasurable
  have hz0 : ∀ {E : Type} [NormedAddCommGroup E] {U : Ω → E}, (∀ ω, U ω = 0) → meanSq P U = 0 :=
    fun hU => by simp [meanSq, hU]
  unfold introEstimator
  have t1 : meanSq P (fun ω => oneVec (Xh 0 ω) - lqInit x0 ω) = 0 :=
    hz0 fun ω => by simp [hX0, lqInit]
  have t2 : meanSq P (fun ω => oneVec (Yh (Fin.last N) ω) - (lqGenerator Ω cα s cx h cg).g ω
      (oneVec (Xh (Fin.last N) ω)) (law P fun ω => oneVec (Xh (Fin.last N) ω))) = 0 :=
    hz0 fun ω => by simp [lqGenerator, hYl, oneVec_smul]
  rw [t1, t2, zero_add, zero_add]
  have t3 : ∀ i : Fin N, meanSq P (fun ω => oneVec (Xh i.succ ω) - oneVec (Xh 0 ω)
      - ∑ j ∈ Finset.Iic i, (((fun k : ℕ => gridTime T N k) j.succ
          - (fun k : ℕ => gridTime T N k) j.castSucc) • (lqGenerator Ω cα s cx h cg).b ω
          ((fun k : ℕ => gridTime T N k) j.castSucc)
          ((Tuple.ofTriple (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
            (fun i ω => oneMat (Zh i ω))).Θ j ω)
          (law P ((Tuple.ofTriple (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
            (fun i ω => oneMat (Zh i ω))).Θ j))
        + Mat.mulVec ((lqGenerator Ω cα s cx h cg).σ ω
          ((fun k : ℕ => gridTime T N k) j.castSucc)
          ((Tuple.ofTriple (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
            (fun i ω => oneMat (Zh i ω))).Θ j ω)
          (law P ((Tuple.ofTriple (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
            (fun i ω => oneMat (Zh i ω))).Θ j)))
          (increment (S.gridW T N) j ω))) = 0 := by
    intro i
    refine hz0 fun ω => ?_
    rw [sub_eq_zero, ← Fin.sum_Iic_sub i (fun k => oneVec (Xh k ω))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hdt, lqGenerator, Tuple.Θ, Tuple.ofTriple, Triple.y_mk, hΔ, mulVec_oneMat,
      oneVec_apply, hYc, hXs]
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, oneVec_apply,
      smul_eq_mul]
    ring
  simp only [t3, ENNReal.iSup_zero, zero_add]
  congr 1
  funext i
  rw [← meanSq_oneVec]
  congr 1
  funext ω
  have hf : ∀ j : Fin N, (lqGenerator Ω cα s cx h cg).f ω
      (gridTime T N ((j.castSucc : Fin (N + 1)) : ℕ))
      ((Tuple.ofTriple (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
        (fun i ω => oneMat (Zh i ω))).Θ j ω)
      (law P ((Tuple.ofTriple (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
        (fun i ω => oneMat (Zh i ω))).Θ j))
      = oneVec (cx * Xh j.castSucc ω + h / cα * ∫ ω', Yh j.castSucc ω' ∂P) := fun j => by
    simp only [lqGenerator]
    rw [integral_law (hmeas j) Triple.continuous_y]
    simp only [Tuple.Θ, Tuple.ofTriple, Triple.y_mk, Triple.x_mk, integral_oneVec]
    rw [oneVec_add, oneVec_smul, oneVec_smul]
  simp only [hf, hdt, hΔ, mulVec_oneMat]
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, oneVec_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Section 5.2 -/

/-- Section 5.2 (lines 3889–3891) as printed is false: for `n = 1`, `T = γ = 1`, `σ = 1` and
`x_0 = v_0 = 0`, (5.8) with `β = 0` violates (H.1)(1) for every choice of constants. -/
theorem cs_linear_H1_H2 : ¬ PaperSpec.cs_linear_H1_H2 := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨⟨G, α, β₁, β₂, L, hH⟩, -⟩ := h 1 one_pos 1 one_pos 1 one_pos 1 Ω P S 0 0
    memL2At_zero memL2At_zero
  exact csGenerator_not_monotone one_pos P zero_le_one 0 1 1 G α β₁ β₂ hH.monotone

theorem cs_linear_H2_not_H1 : PaperSpec.cs_linear_H2_not_H1 := by
  intro n hn T hT γ _ σ Ω _ P _ S x0 v0 _ _
  exact ⟨⟨_, csGenerator_timeRegularity P T 0 γ σ⟩, fun G α β₁ β₂ L hH =>
    csGenerator_not_monotone hn P hT.le 0 γ σ G α β₁ β₂ hH.monotone⟩

/-- The estimator (1.2) of the output of the deep BSDE scheme on the uniform grid is its terminal
loss. -/
lemma introEstimator_deep {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ} (P : Measure Ω) (T : ℝ)
    (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d)
    (c : Trial n m d N) :
    introEstimator P (fun k => gridTime T N k) ξ₀ gen W (deepX P T N ξ₀ gen W c)
        (deepY P T N ξ₀ gen W c) (deepZ P T N ξ₀ gen W c)
      = terminalLoss P T N ξ₀ gen W c := by
  have hΔ : ∀ j : Fin N, gridTime T N (j.succ : ℕ) - gridTime T N (j : ℕ) = stepSize T N := by
    intro j
    simp only [gridTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [← estimator_deepTuple P T ξ₀ gen W c]
  simp only [introEstimator, Fin.val_castSucc, hΔ]
  simp only [estimator, deepTuple, Tuple.ofTriple, sub_zero]

lemma measurable_of_memL2At {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ m0} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} {X : Ω → E} (h : MemL2At P (𝓕 t) X) : Measurable X :=
  h.1.measurable.mono (𝓕.le t) le_rfl

theorem cs_Y1_zero : PaperSpec.cs_Y1_zero := by
  intro n _ T hT γ _ σ Ω _ P _ S x0 v0 _ _ X Y Z hsol
  refine ⟨fun t ht => ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 fun i => cs_Y1_eq_zero hsol ht i] with ω hω
    ext i
    simpa [fstHalf] using hω i
  · filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun k => cs_Z1_eq_zero hT hsol i k]
      with p hp
    exact hp

theorem cs_terminal_3d : PaperSpec.cs_terminal_3d := by
  intro n _ T _ γ _ σ Ω _ P _ S v0 hv0 N _ c hc gen Vh Yh
  rw [introEstimator_deep]
  have hmeas : Measurable (Vh (Fin.last N)) := by
    refine measurable_deepX (fun t μ _ => ?_) (fun t μ _ => measurable_const) (fun t μ _ => ?_)
      (measurable_of_memL2At hv0) (fun i => S.measurable_W _) hc _
    · change Measurable fun p : Ω × Triple n n n =>
        (∫ θ', θ'.x ∂μ) - p.2.x - (1 / (2 * γ)) • p.2.y
      exact (((continuous_const.sub (Triple.continuous_x (n := n) (m := n) (d := n))).sub
        ((Triple.continuous_y (n := n) (m := n) (d := n)).const_smul
          (1 / (2 * γ)))).measurable).comp measurable_snd
    · change Measurable fun p : Ω × Triple n n n =>
        -p.2.y + (∫ θ', θ'.y ∂μ) + (2 : ℝ) • (p.2.x - ∫ θ', θ'.x ∂μ)
      exact (((((Triple.continuous_y (n := n) (m := n) (d := n)).neg).add continuous_const).add
        ((Triple.continuous_x.sub continuous_const).const_smul (2 : ℝ))).measurable).comp
        measurable_snd
  change meanSq P (fun ω => Yh (Fin.last N) ω
    - (2 : ℝ) • (Vh (Fin.last N) ω - ∫ x', x' ∂(law P (Vh (Fin.last N))))) = _
  rw [integral_law hmeas.aemeasurable (φ := fun x => x) continuous_id]

theorem cs_terminal : PaperSpec.cs_terminal := by
  intro β _ T _ γ _ σ Ω _ P _ S x0 v0 hx0 hv0 N _ c hc gen Xh Yh
  rw [introEstimator_deep]
  have hinit : Measurable (csInit x0 v0) :=
    continuous_pairVec.measurable.comp
      ((measurable_of_memL2At hx0).prodMk (measurable_of_memL2At hv0))
  have hst : Measurable (deepState P T N (csInit x0 v0) gen (S.gridW T N) c (Fin.last N)) :=
    measurable_deepState (fun t μ _ => csGenerator_b_measurable β γ σ t μ)
      (fun t μ _ => measurable_const) (fun t μ _ => csGenerator_f_measurable β γ σ t μ) hinit
      (fun i => S.measurable_W _) hc _
  have hX : Measurable (Xh (Fin.last N)) := hst.fst
  have hY : Measurable (Yh (Fin.last N)) := hst.snd
  change meanSq P (fun ω => Yh (Fin.last N) ω - pairVec 0 ((2 : ℝ) • (sndHalf (Xh (Fin.last N) ω)
    - ∫ x', sndHalf x' ∂(law P (Xh (Fin.last N)))))) = _
  rw [integral_law hX.aemeasurable continuous_sndHalf]
  have e : ∀ ω, Yh (Fin.last N) ω - pairVec 0 ((2 : ℝ) • (sndHalf (Xh (Fin.last N) ω)
      - ∫ ω', sndHalf (Xh (Fin.last N) ω') ∂P))
      = pairVec (fstHalf (Yh (Fin.last N) ω)) (sndHalf (Yh (Fin.last N) ω)
        - (2 : ℝ) • (sndHalf (Xh (Fin.last N) ω) - ∫ ω', sndHalf (Xh (Fin.last N) ω') ∂P)) := by
    intro ω
    conv_lhs => rw [← pairVec_fstHalf_sndHalf (Yh (Fin.last N) ω)]
    rw [pairVec_sub, sub_zero]
  unfold meanSq
  simp only [e, enorm_sq_pairVec]
  exact lintegral_add_left' ((continuous_fstHalf.measurable.comp hY).enorm.pow_const 2).aemeasurable
    _

/-! ### Witnesses -/

/-- The hypotheses of `lq_H1_pos_cg` hold together: the parameter values of Section 5.1
(`x_0 = 1`, `T = 1`, `c_α = 10/3`, `σ = 0.7`, `c_x = 2`, `h̄ = 2`, `c_g = 0.3`), on a complete
space with a Brownian setting in dimension one. -/
theorem lq_H1_pos_cg_hypotheses :
    ∃ x0 T cα s cx h cg : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧ 0 < cg ∧
      -cx + h ^ 2 / (4 * cα) < 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : BrownianSetting P 1), P.IsComplete := by
  refine ⟨1, 1, 10 / 3, 7 / 10, 2, 2, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, exists_complete_setting⟩

/-- The hypotheses of `lq_H2` hold together, at the parameter values of Section 5.1. -/
theorem lq_H2_hypotheses :
    ∃ x0 T cα s cx h : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : BrownianSetting P 1), P.IsComplete :=
  ⟨1, 1, 10 / 3, 7 / 10, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, exists_complete_setting⟩

/-- The hypotheses of `lq_error_estimate` hold together: the parameter values of Section 5.1,
`N = 2`, `K = 3`, a Brownian setting in dimension one (the weights are arbitrary). -/
theorem lq_error_estimate_hypotheses :
    ∃ x0 T cα s cx h : ℝ, 0 < x0 ∧ 0 < T ∧ 0 < cα ∧ 0 < s ∧ 0 < cx ∧ 0 < h ∧
      ∃ N K : ℕ, 1 ≤ N ∧ 3 ≤ K ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : BrownianSetting P 1), P.IsComplete :=
  ⟨1, 1, 10 / 3, 7 / 10, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, 2, 3, by norm_num, le_rfl, exists_complete_setting⟩

/-- The hypotheses of `cs_linear_H2_not_H1` hold together: `n = 1`, `T = 1`, `γ = 0.3` and, on a
complete space with a Brownian setting in dimension one, the constant initial values
`x_0 = v_0 = e₁`. -/
theorem cs_linear_H2_not_H1_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => oneVec 1) ∧ (0 : ℝ) < 3 / 10 := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, memL2At_const' _, by norm_num⟩

/-- The hypotheses of `cs_terminal_3d` hold together: `n = 1`, `T = 1`, `γ = 0.3`, a complete
space with a Brownian setting in dimension one, `v_0 = e₁`, and for every `N ≥ 1` the trial
`y₀ = 0`, `z_i = I` (measurable). -/
theorem cs_terminal_3d_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => oneVec 1) ∧ (0 : ℝ) < 3 / 10 ∧
      ∀ N : ℕ, 1 ≤ N → ∃ c : Trial 1 1 1 N, c.Admissible := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨Ω, _, P, _, S, hc, memL2At_const' _, by norm_num, fun N _ => ?_⟩
  exact ⟨⟨fun _ => 0, fun _ _ => Mat.identity 1⟩, measurable_const, fun _ => measurable_const⟩

/-- The hypotheses of `cs_terminal` hold together: `β = 1`, `T = 1`, `γ = 0.3` (the values of the
two-dimensional experiments, with `β ∈ {1, 10}`), a complete space with a Brownian setting in
dimension one, `x_0 = v_0 = e₁`, and for every `N ≥ 1` the trial `y₀ = 0`, `z_i = 0`
(measurable). -/
theorem cs_terminal_hypotheses :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 3 / 10 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1), P.IsComplete ∧
      MemL2At P (S.filtration 0) (fun _ => oneVec 1) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ c : Trial (1 + 1) (1 + 1) 1 N, c.Admissible := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  refine ⟨zero_le_one, by norm_num, Ω, _, P, _, S, hc, memL2At_const' _, fun N _ => ?_⟩
  exact ⟨⟨fun _ => 0, fun _ _ => 0⟩, measurable_const, fun _ => measurable_const⟩

end MVFBSDE.Acceptance
