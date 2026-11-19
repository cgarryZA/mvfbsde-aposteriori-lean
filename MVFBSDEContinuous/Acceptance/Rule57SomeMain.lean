/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57SomeCells
import MVFBSDEContinuous.Acceptance.Rule57SomeSlope
import MVFBSDEContinuous.Acceptance.Rule57SomeTail
import MVFBSDEContinuous.Acceptance.Rule57Free
import MVFBSDEContinuous.Acceptance.Rule57Output

/-!
# The rate comparison (5.5) under the rule (5.7) for some output

`lq_true_error_output_57` proves `PaperSpec.lq_true_error_output_57`: the comparison (5.5) of
Section 5.1 (arXiv v3) for the linear-quadratic example, under the parameter rule (5.7), holds
almost surely for some output of the algorithm at every level, with a constant depending on the
realisation of the samples.

At every level whose sample increments are small (almost surely all large levels,
`ae_eventually_small`), two cells at `t_1` hold no point of the last forward pass
(`exists_two_cells`), their weights are free (`isOutput57_of_agree`), the difference `A_1 - B_1`
of the terms of (5.5) at `t_1` is affine in the two weights with a nonzero slope vector
(`lqTrueTerm_sub_lqRefTerm_update`, `lq_slope`, `slope_two_cells`), and far out on the line where
it vanishes both maxima of (5.5) sit at `t_1` (`termK_le_one`): the two sides are equal
(`output57_level_eq`). The finitely many other levels have finite sides (`lqTrueErr_ne_top`,
`lqRefErr_ne_top`) and are absorbed in the constant.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (S : BrownianSetting P 1) {x0 T cα s cx h cg : ℝ} {X Y : ℝ → Ω → Vec 1}
  {Z : ℝ → Ω → Mat 1 1}

/-! ### Square integrability -/

lemma memLp_Ycoord (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hh : 0 < h) (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {r : ℝ} (hr : r ∈ Icc 0 T) : MemLp (fun ω => Y r ω 0) 2 P := by
  have hY := lq_decouple x0 T cα s cx h cg hx0 hT hcα hs hcx hh Ω P S X Y Z hsol r hr
  exact (((memLp_X S hsol hr).const_mul _).add (memLp_const _)).ae_eq
    (hY.mono fun ω hω => hω.symm)

lemma gridTime_mem_grid {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) (k : Fin (N + 1)) :
    gridTime T N k ∈ Icc 0 T :=
  MVFBSDE.gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 k.2)

/-- The left term of (5.5) as a `termK`. -/
lemma lqTrueTerm_eq_termK (N K : ℕ) (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) :
    lqTrueTerm x0 T cα s cg S X Y N K 0 2 a k
      = termK P cα s x0 cg T 0 2 (fun i ω => S.gridW T N i ω 0)
        (fun k ω => X (gridTime T N k) ω 0) (fun k ω => Y (gridTime T N k) ω 0) a k := by
  simp only [lqTrueTerm, termK, meanSq, enorm_vec_sub_oneVec]; rfl

/-- The right term of (5.5) as a `termK`. -/
lemma lqRefTerm_eq_termK (N K : ℕ) (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) :
    lqRefTerm x0 T cα s cx h cg S Y N K 0 2 a k
      = termK P cα s x0 cg T 0 2 (fun i ω => S.gridW T N i ω 0)
        (lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0))
        (fun k ω => lqEta cα cx cg T (gridTime T N k)
          * lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0)
            k ω + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N k)) a k := rfl

/-! ### Finite sides -/

lemma measurable_gridW (N : ℕ) (i : Fin (N + 1)) :
    Measurable (fun ω => S.gridW T N i ω 0) := (S.motion.W 0).measurable_eval _

lemma memLp_gridW (N : ℕ) (i : Fin (N + 1)) : MemLp (fun ω => S.gridW T N i ω 0) 2 P :=
  LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2 (S.motion.W 0) _

lemma memLp_XMS (hT : 0 < T) (N : ℕ) (k : Fin (N + 1)) :
    MemLp (lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
      (fun i ω => S.gridW T N i ω 0) k) 2 P :=
  (lqEU_adapted (x0 := x0) (cα := cα) (s := s) (cx := cx) (h := h) (cg := cg) (Y := Y) S hT.le
    N k).2

lemma measurable_XMS (hT : 0 < T) (N : ℕ) (k : Fin (N + 1)) :
    Measurable (lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
      (fun i ω => S.gridW T N i ω 0) k) :=
  (lqEU_adapted (x0 := x0) (cα := cα) (s := s) (cx := cx) (h := h) (cg := cg) (Y := Y) S hT.le
    N k).1.mono (S.filtration.le _) le_rfl

lemma lqZSum_ne_top (N K : ℕ) (a b : Fin N → Fin K → ℝ) :
    lqZSum x0 T cα s cx cg S N K 0 2 a b ≠ ⊤ := by
  unfold lqZSum
  refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (meanSq_le_of_abs_le (B := |s * lqEta cα cx cg T (gridTime T N i)|
      + fieldBound b) fun ω => ?_)) ENNReal.ofReal_ne_top
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact abs_yh_le 0 2 b i _

lemma sum_termK_ne_top {N K : ℕ} {U R : Fin (N + 1) → Ω → ℝ} (hU : ∀ k, MemLp (U k) 2 P)
    (hR : ∀ k, MemLp (R k) 2 P) (a : Fin N → Fin K → ℝ) :
    (⨆ k, termK P cα s x0 cg T 0 2 (fun i ω => S.gridW T N i ω 0) U R a k) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ =>
      termK_ne_top U R hU hR (measurable_gridW S N) (memLp_gridW S N) a k)
    (iSup_le fun k => Finset.single_le_sum
      (f := fun k => termK P cα s x0 cg T 0 2 (fun i ω => S.gridW T N i ω 0) U R a k)
      (fun _ _ => bot_le) (Finset.mem_univ k))

lemma lqTrueErr_ne_top (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hh : 0 < h) (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (a b : Fin N → Fin K → ℝ) :
    lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b ≠ ⊤ := by
  rw [lqTrueErr_eq]
  simp only [lqTrueTerm_eq_termK]
  exact ENNReal.add_ne_top.2 ⟨sum_termK_ne_top S
    (fun k => memLp_X S hsol (gridTime_mem_grid hT hN k))
    (fun k => memLp_Ycoord S hx0 hT hcα hs hcx hh hsol (gridTime_mem_grid hT hN k)) a,
    lqZSum_ne_top S N K a b⟩

lemma lqRefErr_ne_top (hT : 0 < T) {N : ℕ} (K : ℕ) (a b : Fin N → Fin K → ℝ) :
    lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b ≠ ⊤ := by
  rw [lqRefErr_eq]
  simp only [lqRefTerm_eq_termK]
  exact ENNReal.add_ne_top.2 ⟨sum_termK_ne_top S (fun k => memLp_XMS S hT N k)
    (fun k => ((memLp_XMS S hT N k).const_mul _).add (memLp_const _)) a,
    lqZSum_ne_top S N K a b⟩

/-- Finite sides of (5.5) satisfy the comparison with every `C ≥ N² (lhs + rhs)`. -/
lemma lqRateBound_of_ne_top {N K : ℕ} (hN : 1 ≤ N) {a b : Fin N → Fin K → ℝ}
    (hA : lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b ≠ ⊤)
    (hB : lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b ≠ ⊤) {C : ℝ}
    (hC : (N : ℝ) ^ 2 * ((lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b).toReal
      + (lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b).toReal) ≤ C) :
    LqRateBound x0 T cα s cx h cg S X Y N K 0 2 a b C := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hle : (lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b).toReal
      + (lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b).toReal ≤ C / (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ hN0]; linarith
  have h1 := ENNReal.toReal_nonneg (a := lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b)
  have h2 := ENNReal.toReal_nonneg (a := lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b)
  constructor
  · calc lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b
        = ENNReal.ofReal (lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 a b).toReal :=
          (ENNReal.ofReal_toReal hA).symm
      _ ≤ ENNReal.ofReal (C / (N : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := le_add_self
  · calc lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b
        = ENNReal.ofReal (lqRefErr x0 T cα s cx h cg S Y N K 0 2 a b).toReal :=
          (ENNReal.ofReal_toReal hB).symm
      _ ≤ ENNReal.ofReal (C / (N : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := le_add_self

/-! ### The free cells of one level -/

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- At a level with `N ≥ 2`, `K ≥ 5` and all sample increments `σ |ΔW| < 1/4`, some output has
two cells at `t_1`, on either side of one boundary and each containing an open interval, whose
weights can be set to any values. -/
lemma exists_output_two_cells (hs : 0 < s) {l n j : ℕ} (hN : 2 ≤ rule57N j)
    (hK : 5 ≤ rule57K j) (dW : Fin (n + 1) → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ)
    (hsmall : ∀ p i q, s * |dW p i q| < 1 / 4) :
    ∃ a b : Fin (rule57N j) → Fin (rule57K j) → ℝ, ∃ k₁ k₂ : Fin (rule57K j), k₁ ≠ k₂ ∧
      (∃ β₀, cellSet (rule57K j) k₁ ⊆ Iio β₀ ∧ cellSet (rule57K j) k₂ ⊆ Ici β₀) ∧
      (∃ u v, u < v ∧ Ioo u v ⊆ cellSet (rule57K j) k₁) ∧
      (∃ u v, u < v ∧ Ioo u v ⊆ cellSet (rule57K j) k₂) ∧
      ∀ M₁ M₂ : ℝ, IsOutput57 x0 T cα s cx h cg l (n + 1) j dW
        (Function.update a ⟨1, by omega⟩
          (Function.update (Function.update (a ⟨1, by omega⟩) k₁ M₁) k₂ M₂)) b := by
  set γ := indicatorBasis 0 2 (rule57K j)
  obtain ⟨α, β, hit, h0⟩ := exists_isPicardIteration cα s x0 cx h cg T (rule57N j) (rule57K j)
    (rule57Λ l j) (n + 1) γ (fun _ _ => 1 / (rule57K j : ℝ)) dW
  set i₁ : Fin (rule57N j) := ⟨1, by omega⟩
  set i₀ : Fin (rule57N j) := ⟨0, by omega⟩
  set yprev : Fin (rule57N j) → ℝ → ℝ := fun k => weightField γ (α (Fin.last n).castSucc k)
  set pts := picardPaths cα s x0 T (rule57N j) (rule57Λ l j) yprev (dW (Fin.last n))
  have hpt : ∀ q, pts i₁.castSucc q
      = x0 - 1 / cα * yprev i₀ x0 * stepSize T (rule57N j) + s * dW (Fin.last n) i₀ q := fun q => by
    have e : i₁.castSucc = i₀.succ := Fin.ext rfl
    rw [e]
    simp only [pts, picardPaths, Fin.induction_succ]
    rfl
  set cstar := x0 - 1 / cα * yprev i₀ x0 * stepSize T (rule57N j)
  obtain ⟨k₁, k₂, hk, β₀, h₁, h₂, hI₁, hI₂, hfar⟩ := exists_two_cells hK cstar
  have hfree : ∀ q, γ k₁ (pts i₁.castSucc q) = 0 ∧ γ k₂ (pts i₁.castSucc q) = 0 := fun q => by
    have hd : |pts i₁.castSucc q - cstar| < 1 / 4 := by
      rw [hpt]
      simp only [cstar, add_sub_cancel_left, abs_mul, abs_of_pos hs]
      exact hsmall _ _ _
    obtain ⟨n₁, n₂⟩ := hfar _ hd
    simp only [γ, indicatorBasis_eq_cell]
    exact ⟨Set.indicator_of_notMem n₁ _, Set.indicator_of_notMem n₂ _⟩
  refine ⟨α (Fin.last (n + 1)), β (Fin.last (n + 1)), k₁, k₂, hk, ⟨β₀, h₁, h₂⟩, hI₁, hI₂,
    fun M₁ M₂ => ?_⟩
  refine isOutput57_of_agree hit h0 _ _ (fun i q => ?_) (fun _ _ => rfl)
  by_cases hi : i = i₁
  · subst hi
    rw [Function.update_self, weightField_update_two _ _ hk]
    have z₁ : indicatorBasis 0 2 (rule57K j) k₁ (picardPaths cα s x0 T (rule57N j) (rule57Λ l j)
        (fun k => weightField (indicatorBasis 0 2 (rule57K j)) (α (Fin.last n).castSucc k))
        (dW (Fin.last n)) i₁.castSucc q) = 0 := (hfree q).1
    have z₂ : indicatorBasis 0 2 (rule57K j) k₂ (picardPaths cα s x0 T (rule57N j) (rule57Λ l j)
        (fun k => weightField (indicatorBasis 0 2 (rule57K j)) (α (Fin.last n).castSucc k))
        (dW (Fin.last n)) i₁.castSucc q) = 0 := (hfree q).2
    rw [z₁, z₂]
    ring
  · rw [Function.update_of_ne hi]

/-- For `B ≠ 0`, `0 < p < ∞` and finite `Θ`, some `t` has `Θ ≤ (A + t B)² p`. -/
lemma exists_large (A B : ℝ) (hB : B ≠ 0) {p Θ : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (hΘ : Θ ≠ ⊤) : ∃ t : ℝ, Θ ≤ ENNReal.ofReal ((A + t * B) ^ 2) * p := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  set R := Real.sqrt (Θ.toReal / p.toReal) + 1
  refine ⟨(R - A) / B, ?_⟩
  have e : A + (R - A) / B * B = R := by field_simp; ring
  rw [e, ← ENNReal.ofReal_toReal hp', ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_toReal hΘ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hR : Real.sqrt (Θ.toReal / p.toReal) ≤ R := by simp [R]
  have h1 : Θ.toReal / p.toReal ≤ R ^ 2 := by
    have := Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hp0.le : 0 ≤ Θ.toReal / p.toReal)
    nlinarith [Real.sqrt_nonneg (Θ.toReal / p.toReal)]
  rwa [div_le_iff₀ hp0] at h1

/-! ### One level -/

lemma gridTime_one {N : ℕ} (hN : 2 ≤ N) :
    gridTime T N ((⟨1, by omega⟩ : Fin N).castSucc : ℕ) = stepSize T N := by
  simp [gridTime]

lemma gridTime_zero' (N : ℕ) : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]

omit [MeasurableSpace Ω] in
lemma hybridX_zero' {N : ℕ} (yh : Fin N → ℝ → ℝ) (w : Fin (N + 1) → Ω → ℝ) (ω : Ω) :
    hybridX cα s x0 T N yh w 0 ω = x0 := rfl

/-- `X̂_1 = x_0 - (1/c_α) ŷ_0(x_0) τ + σ W_τ` almost surely. -/
lemma hybridX_one_ae {N : ℕ} (hN : 2 ≤ N) (yh : Fin N → ℝ → ℝ) :
    ∀ᵐ ω ∂P, hybridX cα s x0 T N yh (fun i ω => S.gridW T N i ω 0)
        (⟨1, by omega⟩ : Fin N).castSucc ω
      = x0 - 1 / cα * yh ⟨0, by omega⟩ x0 * stepSize T N
        + s * (S.motion.W 0).W (stepSize T N) ω := by
  filter_upwards [(S.motion.W 0).initial_zero] with ω hω
  have e : (⟨1, by omega⟩ : Fin N).castSucc = (⟨0, by omega⟩ : Fin N).succ := Fin.ext rfl
  rw [e, hybridX_succ']
  have e0 : (⟨0, by omega⟩ : Fin N).castSucc = (0 : Fin (N + 1)) := rfl
  rw [e0, hybridX_zero']
  have h1 : S.gridW T N (⟨0, by omega⟩ : Fin N).succ ω 0 = (S.motion.W 0).W (stepSize T N) ω := by
    rw [← e, gridW_zero_apply, gridTime_one hN]
  have h0 : S.gridW T N 0 ω 0 = 0 := by rw [gridW_zero_apply, gridTime_zero', hω]
  rw [h1, h0]
  ring

/-- `X^MS_1 = x_0 + μ(0, x_0) τ + σ W_τ` almost surely. -/
lemma lqXMS_one_ae {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ ω ∂P, lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0)
        (⟨1, by omega⟩ : Fin N).castSucc ω
      = x0 + lqDrift cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) 0 x0 * stepSize T N
        + s * (S.motion.W 0).W (stepSize T N) ω := by
  filter_upwards [(S.motion.W 0).initial_zero] with ω hω
  have e : (⟨1, by omega⟩ : Fin N).castSucc = (⟨0, by omega⟩ : Fin N).succ := Fin.ext rfl
  rw [e]
  simp only [lqXMS, Fin.induction_succ, eulerStep]
  have e0 : (⟨0, by omega⟩ : Fin N).castSucc = (0 : Fin (N + 1)) := rfl
  have h1 : S.gridW T N (⟨0, by omega⟩ : Fin N).succ ω 0 = (S.motion.W 0).W (stepSize T N) ω := by
    rw [← e, gridW_zero_apply, gridTime_one hN]
  have h0 : S.gridW T N (⟨0, by omega⟩ : Fin N).castSucc ω 0 = 0 := by
    rw [e0, gridW_zero_apply, gridTime_zero', hω]
  have g0 : gridTime T N 0 = 0 := by simp [gridTime]
  rw [h1, h0, e0]
  simp only [Fin.induction_zero, g0]
  ring

/-- At one level with `N ≥ 2`, small `τ` and two cells on either side of a boundary, both
charged, some values of the two weights at `t_1` make the two sides of (5.5) equal. -/
theorem common_line (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hh : 0 < h) (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {τ₀ : ℝ} (hslope : ∀ τ, 0 < τ → τ ≤ τ₀ → lqEta cα cx cg T τ ≠ 0 ∧ ∃ d κ : ℝ, κ ≠ 0 ∧
      ∀ I : Set ℝ, MeasurableSet I →
        ∫ ω, indW S I τ ω * (X τ ω 0 - x0 - s * (S.motion.W 0).W τ ω) ∂P
          = d * ∫ ω, indW S I τ ω ∂P + κ * ∫ ω, indW S I τ ω * (S.motion.W 0).W τ ω ∂P)
    {N K : ℕ} (hN : 2 ≤ N) (hτ : stepSize T N ≤ τ₀)
    (hc : 2 * (1 + cg ^ 2) * (stepSize T N / cα) ^ 2 ≤ 1 / 8)
    (a b : Fin N → Fin K → ℝ) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) {β₀ : ℝ}
    (h₁ : cellSet K k₁ ⊆ Iio β₀) (h₂ : cellSet K k₂ ⊆ Ici β₀)
    (hI₁ : ∃ u v, u < v ∧ Ioo u v ⊆ cellSet K k₁) (hI₂ : ∃ u v, u < v ∧ Ioo u v ⊆ cellSet K k₂) :
    ∃ M₁ M₂ : ℝ,
      lqTrueErr x0 T cα s cx h cg S X Y N K 0 2 (Function.update a ⟨1, by omega⟩
          (Function.update (Function.update (a ⟨1, by omega⟩) k₁ M₁) k₂ M₂)) b
        = lqRefErr x0 T cα s cx h cg S Y N K 0 2 (Function.update a ⟨1, by omega⟩
          (Function.update (Function.update (a ⟨1, by omega⟩) k₁ M₁) k₂ M₂)) b := by
  have hN1 : 1 ≤ N := by omega
  set i₁ : Fin N := ⟨1, by omega⟩ with hi₁def
  have hi₁ : (i₁ : ℕ) = 1 := rfl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set τ := stepSize T N with hτdef
  have hτpos : 0 < τ := div_pos hT hNpos
  have hgt : gridTime T N (i₁.castSucc : ℕ) = τ := gridTime_one hN
  have hτT : τ ∈ Icc 0 T := hgt ▸ gridTime_mem_grid hT hN1 i₁.castSucc
  set W := S.motion.W 0
  set w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
  set γ := indicatorBasis 0 2 K
  set m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
  set XMS := lqXMS cα s x0 cx h cg T m N w
  set Xh := hybridX cα s x0 T N (yhOf 0 2 a) w i₁.castSucc
  set c₀ := x0 - 1 / cα * yhOf 0 2 a ⟨0, by omega⟩ x0 * τ
  have hXh : ∀ᵐ ω ∂P, Xh ω = c₀ + s * W.W τ ω := hybridX_one_ae S hN (yhOf 0 2 a)
  have hXhm : Measurable Xh := measurable_hybridX (measurable_yhOf a) (measurable_gridW S N) _
  obtain ⟨hη, d, κ, hκ, hdec⟩ := hslope τ hτpos hτ
  -- the events `{X̂_1 ∈ c_k}` as events of `W_τ`
  let I : Fin K → Set ℝ := fun k => (fun x => c₀ + s * x) ⁻¹' cellSet K k
  have hIm : ∀ k, MeasurableSet (I k) := fun k =>
    (measurableSet_cellSet K k).preimage (measurable_const.add (measurable_const.mul measurable_id))
  have hγI : ∀ k, ∀ᵐ ω ∂P, γ k (Xh ω) = indW S (I k) τ ω := fun k => by
    filter_upwards [hXh] with ω hω
    rw [hω]
    simp only [γ, indicatorBasis_eq_cell, indW, I]
    rfl
  -- the slopes
  set e : Ω → ℝ := fun ω => X (gridTime T N i₁.castSucc) ω 0 - XMS i₁.castSucc ω
  set D₀ := lqDrift cα cx h cg T m 0 x0
  have hW2 : MemLp (W.W τ) 2 P := LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2 W τ
  have hR2 : MemLp (fun ω => X τ ω 0 - x0 - s * W.W τ ω) 2 P :=
    ((memLp_X S hsol hτT).sub (memLp_const _)).sub (hW2.const_mul s)
  have he2 : MemLp e 2 P := (memLp_X S hsol (gridTime_mem_grid hT hN1 _)).sub (memLp_XMS S hT N _)
  have hindI : ∀ k, Integrable (indW S (I k) τ) P := fun k =>
    (integrable_const (1 : ℝ)).mono' (measurable_indW S (hIm k) τ).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_indW_le S _ τ ω)
  have hσ : ∀ k, ∫ ω, e ω * γ k (Xh ω) ∂P
      = (d - D₀ * τ) * ∫ ω, indW S (I k) τ ω ∂P
        + κ * ∫ ω, indW S (I k) τ ω * W.W τ ω ∂P := by
    intro k
    have hae : (fun ω => e ω * γ k (Xh ω)) =ᵐ[P] fun ω =>
        indW S (I k) τ ω * (X τ ω 0 - x0 - s * W.W τ ω) - D₀ * τ * indW S (I k) τ ω := by
      filter_upwards [hγI k, lqXMS_one_ae S (x0 := x0) (cα := cα) (s := s) (cx := cx) (h := h)
        (cg := cg) (T := T) (Y := Y) hN] with ω h1 h2
      simp only [e, XMS]
      rw [h1, h2, hgt]
      ring
    have i1 : Integrable (fun ω => indW S (I k) τ ω * (X τ ω 0 - x0 - s * W.W τ ω)) P :=
      (hR2.integrable one_le_two).bdd_mul (measurable_indW S (hIm k) τ).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_indW_le S _ τ ω)
    rw [integral_congr_ae hae, integral_sub i1 ((hindI k).const_mul _), integral_const_mul,
      hdec (I k) (hIm k)]
    ring
  have hpos : ∀ k, (∃ u v, u < v ∧ Ioo u v ⊆ cellSet K k) → P {ω | W.W τ ω ∈ I k} ≠ 0 := by
    rintro k ⟨u, v, huv, hsub⟩
    have hmap : P {ω | W.W τ ω ∈ I k} = gaussianReal 0 ⟨τ, hτpos.le⟩ (I k) := by
      rw [← map_W_eq_gaussianReal W hτpos, Measure.map_apply (W.measurable_eval τ) (hIm k)]
      rfl
    rw [hmap]
    refine ((gaussianReal_Ioo_pos (v := ⟨τ, hτpos.le⟩)
      (fun h => hτpos.ne' (congrArg NNReal.toReal h :))
      (show (u - c₀) / s < (v - c₀) / s by gcongr)).trans_le
      (measure_mono fun x hx => show x ∈ I k from hsub ⟨?_, ?_⟩)).ne'
    · have := hx.1; rw [div_lt_iff₀ hs] at this; linarith
    · have := hx.2; rw [lt_div_iff₀ hs] at this; linarith
  have hσne : (∫ ω, e ω * γ k₁ (Xh ω) ∂P) ≠ 0 ∨ (∫ ω, e ω * γ k₂ (Xh ω) ∂P) ≠ 0 := by
    rw [hσ, hσ]
    refine slope_two_cells S hκ (hIm k₁) (hIm k₂) (b := (β₀ - c₀) / s) ?_ ?_
      (hpos k₁ hI₁) (hpos k₂ hI₂)
    · intro x hx
      have := Set.mem_Iio.1 (h₁ hx)
      change x < (β₀ - c₀) / s
      rw [lt_div_iff₀ hs]; linarith
    · intro x hx
      have := Set.mem_Ici.1 (h₂ hx)
      change (β₀ - c₀) / s ≤ x
      rw [div_le_iff₀ hs]; linarith
  -- the targets of the two sides of (5.5)
  let UA : Fin (N + 1) → Ω → ℝ := fun k ω => X (gridTime T N k) ω 0
  let RA : Fin (N + 1) → Ω → ℝ := fun k ω => Y (gridTime T N k) ω 0
  let RB : Fin (N + 1) → Ω → ℝ := fun k ω => lqEta cα cx cg T (gridTime T N k) * XMS k ω
    + lqXi cα cx h cg T m (gridTime T N k)
  have hUA2 : ∀ k, MemLp (UA k) 2 P := fun k => memLp_X S hsol (gridTime_mem_grid hT hN1 k)
  have hRA2 : ∀ k, MemLp (RA k) 2 P := fun k =>
    memLp_Ycoord S hx0 hT hcα hs hcx hh hsol (gridTime_mem_grid hT hN1 k)
  have hRAm : ∀ k, Measurable (RA k) := fun k =>
    measurable_coord_of_inM2' hsol.Y_mem (gridTime_mem_grid hT hN1 k)
  have hUB2 : ∀ k, MemLp (XMS k) 2 P := fun k => memLp_XMS S hT N k
  have hRB2 : ∀ k, MemLp (RB k) 2 P := fun k => ((hUB2 k).const_mul _).add (memLp_const _)
  have hRBm : ∀ k, Measurable (RB k) := fun k =>
    ((measurable_XMS S hT N k).const_mul _).add_const _
  have hc' : (2 : ℝ≥0∞) * (1 + ENNReal.ofReal (cg ^ 2)) * ENNReal.ofReal ((stepSize T N / cα) ^ 2)
      ≤ 1 / 8 := by
    have e1 : (2 : ℝ≥0∞) * (1 + ENNReal.ofReal (cg ^ 2)) * ENNReal.ofReal ((stepSize T N / cα) ^ 2)
        = ENNReal.ofReal (2 * (1 + cg ^ 2) * (stepSize T N / cα) ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      simp
    have e2 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [e1, e2]
    exact ENNReal.ofReal_le_ofReal hc
  obtain ⟨ΘA, hΘA, hmaxA⟩ := termK_le_one (P := P) (cα := cα) (s := s) (x0 := x0) (cg := cg)
    (T := T) (xmin := 0) (xmax := 2) (w := w) UA RA hRAm hUA2 hRA2 (measurable_gridW S N)
    (memLp_gridW S N) a hi₁ hc'
  obtain ⟨ΘB, hΘB, hmaxB⟩ := termK_le_one (P := P) (cα := cα) (s := s) (x0 := x0) (cg := cg)
    (T := T) (xmin := 0) (xmax := 2) (w := w) XMS RB hRBm hUB2 hRB2 (measurable_gridW S N)
    (memLp_gridW S N) a hi₁ hc'
  -- the weights on the two cells
  let aM : ℝ → ℝ → Fin N → Fin K → ℝ := fun M₁ M₂ =>
    Function.update a i₁ (Function.update (Function.update (a i₁) k₁ M₁) k₂ M₂)
  have hagree : ∀ M₁ M₂, ∀ j, j ≠ i₁ → aM M₁ M₂ j = a j := fun _ _ _ hj =>
    Function.update_of_ne hj _ _
  have hV : ∀ M₁ M₂ ω, changeV cα s x0 T 0 2 w a (aM M₁ M₂) i₁ ω
      = (M₁ - a i₁ k₁) * γ k₁ (Xh ω) + (M₂ - a i₁ k₂) * γ k₂ (Xh ω) := by
    intro M₁ M₂ ω
    simp only [changeV, yhOf, aM, Function.update_self]
    rw [weightField_update_two _ _ hk]
    ring
  have hdisj : ∀ x, x ∈ cellSet K k₁ → x ∈ cellSet K k₂ → False := fun x hx1 hx2 => by
    have := Set.mem_Iio.1 (h₁ hx1); have := Set.mem_Ici.1 (h₂ hx2); linarith
  let E : Fin K → Set Ω := fun k => {ω | Xh ω ∈ cellSet K k}
  have hEm : ∀ k, MeasurableSet (E k) := fun k => hXhm (measurableSet_cellSet K k)
  have hEP : ∀ k, P (E k) = P {ω | W.W τ ω ∈ I k} := fun k => measure_congr
    (Filter.Eventually.set_eq (by
      filter_upwards [hXh] with ω hω
      simp only [E, I, Set.mem_setOf_eq, Set.mem_preimage, hω]))
  have hγ1 : ∀ k x, x ∈ cellSet K k → γ k x = 1 := fun k x hx => by
    simp only [γ, indicatorBasis_eq_cell, Set.indicator_of_mem hx, Pi.one_apply]
  have hγ0 : ∀ k x, x ∉ cellSet K k → γ k x = 0 := fun k x hx => by
    simp only [γ, indicatorBasis_eq_cell, Set.indicator_of_notMem hx]
  have hlow : ∀ M₁ M₂,
      ENNReal.ofReal ((M₁ - a i₁ k₁) ^ 2) * P (E k₁)
        ≤ meanSq P (changeV cα s x0 T 0 2 w a (aM M₁ M₂) i₁) ∧
      ENNReal.ofReal ((M₂ - a i₁ k₂) ^ 2) * P (E k₂)
        ≤ meanSq P (changeV cα s x0 T 0 2 w a (aM M₁ M₂) i₁) := by
    intro M₁ M₂
    constructor
    · rw [← lintegral_indicator_const (hEm k₁), meanSq]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ E k₁
      · rw [Set.indicator_of_mem hω, hV, enorm_sq_eq_ofReal', hγ1 _ _ hω,
          hγ0 _ _ (fun h2 => hdisj _ hω h2)]
        exact le_of_eq (by ring_nf)
      · rw [Set.indicator_of_notMem hω]; exact bot_le
    · rw [← lintegral_indicator_const (hEm k₂), meanSq]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ E k₂
      · rw [Set.indicator_of_mem hω, hV, enorm_sq_eq_ofReal', hγ1 _ _ hω,
          hγ0 _ _ (fun h1 => hdisj _ h1 hω)]
        exact le_of_eq (by ring_nf)
      · rw [Set.indicator_of_notMem hω]; exact bot_le
  -- the difference of the terms at `t_1`
  set η₁ := lqEta cα cx cg T (gridTime T N i₁.castSucc)
  have hη₁ : η₁ ≠ 0 := by simp only [η₁]; rw [hgt]; exact hη
  set σ₁ := ∫ ω, e ω * γ k₁ (Xh ω) ∂P
  set σ₂ := ∫ ω, e ω * γ k₂ (Xh ω) ∂P
  set Δa := (lqTrueTerm x0 T cα s cg S X Y N K 0 2 a i₁.castSucc).toReal
    - (lqRefTerm x0 T cα s cx h cg S Y N K 0 2 a i₁.castSucc).toReal
  have hγm : ∀ k, Measurable fun ω => γ k (Xh ω) := fun k =>
    (measurable_indicatorBasis_ind 0 2 K k).comp hXhm
  have hγb : ∀ k ω, ‖γ k (Xh ω)‖ ≤ 1 := fun k ω => by
    have := indicatorBasis_mem_Icc 0 2 K k (Xh ω)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  have hΔ : ∀ M₁ M₂, (lqTrueTerm x0 T cα s cg S X Y N K 0 2 (aM M₁ M₂) i₁.castSucc).toReal
      - (lqRefTerm x0 T cα s cx h cg S Y N K 0 2 (aM M₁ M₂) i₁.castSucc).toReal
      = Δa - 2 * η₁ * ((M₁ - a i₁ k₁) * σ₁ + (M₂ - a i₁ k₂) * σ₂) := by
    intro M₁ M₂
    have hb_gen : ∀ a' : Fin N → Fin K → ℝ, MemLp (fun ω => η₁ * XMS i₁.castSucc ω
        + lqXi cα cx h cg T m (gridTime T N i₁.castSucc) - yhOf 0 2 a' i₁ (Xh ω)) 2 P :=
      fun a' => (((hUB2 _).const_mul _).add (memLp_const _)).sub
        (MemLp.of_bound ((measurable_yhOf a' i₁).comp hXhm).aestronglyMeasurable (fieldBound a')
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_yh_le 0 2 a' i₁ _))
    have ha2 : MemLp (fun ω => XMS i₁.castSucc ω - Xh ω) 2 P :=
      (hUB2 _).sub (memLp_hybridX (abs_yh_le 0 2 a) (measurable_yhOf a) (measurable_gridW S N)
        (memLp_gridW S N) _)
    have key := lqTrueTerm_sub_lqRefTerm_update hx0 hT hcα hs hcx hh S hsol hN1 K 0 2 a
      (aM M₁ M₂) i₁ (hagree M₁ M₂) he2 ha2 (hb_gen a) (hb_gen (aM M₁ M₂))
    have hint : ∫ ω, e ω * (yhOf 0 2 (aM M₁ M₂) i₁ (Xh ω) - yhOf 0 2 a i₁ (Xh ω)) ∂P
        = (M₁ - a i₁ k₁) * σ₁ + (M₂ - a i₁ k₂) * σ₂ := by
      have hfun : (fun ω => e ω * (yhOf 0 2 (aM M₁ M₂) i₁ (Xh ω) - yhOf 0 2 a i₁ (Xh ω)))
          = fun ω => (M₁ - a i₁ k₁) * (e ω * γ k₁ (Xh ω))
            + (M₂ - a i₁ k₂) * (e ω * γ k₂ (Xh ω)) := by
        funext ω
        have := hV M₁ M₂ ω
        simp only [changeV] at this
        rw [this]; ring
      have hi : ∀ k, Integrable (fun ω => e ω * γ k (Xh ω)) P := fun k =>
        (he2.integrable one_le_two).mul_bdd (hγm k).aestronglyMeasurable (ae_of_all _ (hγb k))
      rw [hfun, integral_add ((hi k₁).const_mul _) ((hi k₂).const_mul _), integral_const_mul,
        integral_const_mul]
    refine key.trans ?_
    change Δa - 2 * η₁ * (∫ ω, e ω * (yhOf 0 2 (aM M₁ M₂) i₁ (Xh ω) - yhOf 0 2 a i₁ (Xh ω)) ∂P)
      = _
    rw [hint]
  -- the line on which `A_1 = B_1`, far out
  set Θ := max ΘA ΘB
  have hΘ : Θ ≠ ⊤ := (max_lt hΘA.lt_top hΘB.lt_top).ne
  set ρ := Δa / (2 * η₁)
  set Q := σ₁ ^ 2 + σ₂ ^ 2
  have hQ : 0 < Q := by
    rcases hσne with h0 | h0
    · have := pow_pos (abs_pos.2 h0) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h0) 2; rw [sq_abs] at this; positivity
  have hEne : ∀ k, (∃ u v, u < v ∧ Ioo u v ⊆ cellSet K k) → P (E k) ≠ 0 := fun k hk' => by
    rw [hEP]; exact hpos k hk'
  have hline : ∀ t : ℝ, (ρ * σ₁ / Q - t * σ₂) * σ₁ + (ρ * σ₂ / Q + t * σ₁) * σ₂ = ρ := by
    intro t
    have : (ρ * σ₁ / Q - t * σ₂) * σ₁ + (ρ * σ₂ / Q + t * σ₁) * σ₂ = ρ * Q / Q := by
      simp only [Q]; ring
    rw [this, mul_div_assoc, div_self hQ.ne', mul_one]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Θ ≤ meanSq P (changeV cα s x0 T 0 2 w a
      (aM (a i₁ k₁ + (ρ * σ₁ / Q - t * σ₂)) (a i₁ k₂ + (ρ * σ₂ / Q + t * σ₁))) i₁) := by
    by_cases h1 : σ₁ ≠ 0
    · obtain ⟨t, ht⟩ := exists_large (ρ * σ₂ / Q) σ₁ h1 (hEne k₂ hI₂) (measure_ne_top _ _) hΘ
      refine ⟨t, ht.trans ?_⟩
      have := (hlow (a i₁ k₁ + (ρ * σ₁ / Q - t * σ₂)) (a i₁ k₂ + (ρ * σ₂ / Q + t * σ₁))).2
      rwa [add_sub_cancel_left] at this
    · push Not at h1
      have h2 : σ₂ ≠ 0 := hσne.resolve_left fun h => h h1
      obtain ⟨t, ht⟩ := exists_large (ρ * σ₁ / Q) (-σ₂) (neg_ne_zero.2 h2) (hEne k₁ hI₁)
        (measure_ne_top _ _) hΘ
      refine ⟨t, ht.trans ?_⟩
      have := (hlow (a i₁ k₁ + (ρ * σ₁ / Q - t * σ₂)) (a i₁ k₂ + (ρ * σ₂ / Q + t * σ₁))).1
      rw [add_sub_cancel_left] at this
      rwa [show ρ * σ₁ / Q + t * -σ₂ = ρ * σ₁ / Q - t * σ₂ by ring]
  set M₁ := a i₁ k₁ + (ρ * σ₁ / Q - t * σ₂)
  set M₂ := a i₁ k₂ + (ρ * σ₂ / Q + t * σ₁)
  have hΔ0 : (lqTrueTerm x0 T cα s cg S X Y N K 0 2 (aM M₁ M₂) i₁.castSucc).toReal
      - (lqRefTerm x0 T cα s cx h cg S Y N K 0 2 (aM M₁ M₂) i₁.castSucc).toReal = 0 := by
    rw [hΔ]
    simp only [M₁, M₂, add_sub_cancel_left]
    rw [hline t]
    simp only [ρ]
    field_simp
    ring
  have hfinA : lqTrueTerm x0 T cα s cg S X Y N K 0 2 (aM M₁ M₂) i₁.castSucc ≠ ⊤ := by
    rw [lqTrueTerm_eq_termK]
    exact termK_ne_top UA RA hUA2 hRA2 (measurable_gridW S N) (memLp_gridW S N) _ _
  have hfinB : lqRefTerm x0 T cα s cx h cg S Y N K 0 2 (aM M₁ M₂) i₁.castSucc ≠ ⊤ := by
    rw [lqRefTerm_eq_termK]
    exact termK_ne_top XMS RB hUB2 hRB2 (measurable_gridW S N) (memLp_gridW S N) _ _
  have heq : lqTrueTerm x0 T cα s cg S X Y N K 0 2 (aM M₁ M₂) i₁.castSucc
      = lqRefTerm x0 T cα s cx h cg S Y N K 0 2 (aM M₁ M₂) i₁.castSucc :=
    (ENNReal.toReal_eq_toReal_iff' hfinA hfinB).1 (by linarith)
  refine ⟨M₁, M₂, lqTrueErr_eq_lqRefErr_of_common_max S X Y N K 0 2 (aM M₁ M₂) b i₁.castSucc
    heq (fun k => ?_) (fun k => ?_)⟩
  · rw [lqTrueTerm_eq_termK, lqTrueTerm_eq_termK]
    exact hmaxA (aM M₁ M₂) (hagree M₁ M₂) ((le_max_left _ _).trans ht) k
  · rw [lqRefTerm_eq_termK, lqRefTerm_eq_termK]
    exact hmaxB (aM M₁ M₂) (hagree M₁ M₂) ((le_max_right _ _).trans ht) k

/-- At a level with `N ≥ 2`, `K ≥ 5`, small `τ` and all sample increments `σ |ΔW| < 1/4`, some
output of the algorithm has equal sides of (5.5). -/
theorem output57_level_eq (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hh : 0 < h) (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {τ₀ : ℝ} (hslope : ∀ τ, 0 < τ → τ ≤ τ₀ → lqEta cα cx cg T τ ≠ 0 ∧ ∃ d κ : ℝ, κ ≠ 0 ∧
      ∀ I : Set ℝ, MeasurableSet I →
        ∫ ω, indW S I τ ω * (X τ ω 0 - x0 - s * (S.motion.W 0).W τ ω) ∂P
          = d * ∫ ω, indW S I τ ω ∂P + κ * ∫ ω, indW S I τ ω * (S.motion.W 0).W τ ω ∂P)
    {l n j : ℕ} (hN : 2 ≤ rule57N j) (hK : 5 ≤ rule57K j) (hτ : stepSize T (rule57N j) ≤ τ₀)
    (hc : 2 * (1 + cg ^ 2) * (stepSize T (rule57N j) / cα) ^ 2 ≤ 1 / 8)
    (dW : Fin (n + 1) → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ)
    (hsmall : ∀ p i q, s * |dW p i q| < 1 / 4) :
    ∃ a b, IsOutput57 x0 T cα s cx h cg l (n + 1) j dW a b ∧
      lqTrueErr x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b
        = lqRefErr x0 T cα s cx h cg S Y (rule57N j) (rule57K j) 0 2 a b := by
  obtain ⟨a, b, k₁, k₂, hk, ⟨β₀, h₁, h₂⟩, hI₁, hI₂, hout⟩ :=
    exists_output_two_cells (x0 := x0) (T := T) (cα := cα) (cx := cx) (h := h) (cg := cg) hs hN
      hK dW hsmall
  obtain ⟨M₁, M₂, heq⟩ := common_line S hx0 hT hcα hs hcx hh hsol hslope hN hτ hc a b hk h₁ h₂
    hI₁ hI₂
  exact ⟨_, b, hout M₁ M₂, heq⟩

end MVFBSDE.Acceptance

namespace MVFBSDE.Acceptance

open PaperSpec

/-- The rate comparison (5.5) of Section 5.1 under the parameter rule (5.7), for some output of
the algorithm at every level, almost surely with a constant depending on the realisation. -/
theorem lq_true_error_output_57 : PaperSpec.lq_true_error_output_57 := by
  intro x0 T cα s cx h cg hx0 hT hcα hs hcx hh Ω _ P _ S X Y Z hsol l _ Pc hPc
  obtain ⟨n, rfl⟩ : ∃ n, Pc = n + 1 := ⟨Pc - 1, by omega⟩
  obtain ⟨τ₀, hτ₀, hslope⟩ := lq_slope S hx0 hT hcα hs hcx hh hsol
  have hdet : ∀ᶠ j in atTop, 2 ≤ rule57N j ∧ 5 ≤ rule57K j ∧ stepSize T (rule57N j) ≤ τ₀ ∧
      2 * (1 + cg ^ 2) * (stepSize T (rule57N j) / cα) ^ 2 ≤ 1 / 8 := by
    set L := max (max 2 (T / τ₀)) (16 * (1 + cg ^ 2) * T ^ 2 / cα ^ 2 + 1)
    filter_upwards [tendsto_atTop.1 tendsto_rule57N L, tendsto_atTop.1 tendsto_rule57K 5]
      with j hNj hKj
    have hL2 : (2 : ℝ) ≤ rule57N j := (le_max_left _ _).trans ((le_max_left _ _).trans hNj)
    have hLτ : T / τ₀ ≤ rule57N j := (le_max_right _ _).trans ((le_max_left _ _).trans hNj)
    have hLc : 16 * (1 + cg ^ 2) * T ^ 2 / cα ^ 2 + 1 ≤ rule57N j := (le_max_right _ _).trans hNj
    have hNpos : (0 : ℝ) < rule57N j := by linarith
    refine ⟨by exact_mod_cast hL2, by exact_mod_cast hKj, ?_, ?_⟩
    · rw [stepSize, div_le_iff₀ hNpos]
      rw [div_le_iff₀ hτ₀] at hLτ
      linarith
    · have hN1 : (1 : ℝ) ≤ rule57N j := by linarith
      have hsq : 16 * (1 + cg ^ 2) * T ^ 2 / cα ^ 2 ≤ (rule57N j : ℝ) ^ 2 := by nlinarith
      rw [stepSize, div_div, div_pow, mul_pow]
      rw [div_le_iff₀ (by positivity)] at hsq
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg cg]
  filter_upwards [ae_eventually_small hT hs (by norm_num : (0 : ℝ) < 1 / 4) l (n + 1)]
    with dW hdW
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hdW.and hdet)
  choose a b hab using fun j => exists_isOutput57 x0 T cα s cx h cg l (n + 1) j (dW j)
  let C : ℝ := ∑ j ∈ Finset.range j₀, (rule57N j : ℝ) ^ 2
    * ((lqTrueErr x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 (a j) (b j)).toReal
      + (lqRefErr x0 T cα s cx h cg S Y (rule57N j) (rule57K j) 0 2 (a j) (b j)).toReal)
  refine ⟨C, fun j _ => ?_⟩
  by_cases hjj : j₀ ≤ j
  · obtain ⟨hsm, hN, hK, hτ, hc⟩ := hj₀ j hjj
    obtain ⟨a', b', hout, heq⟩ := output57_level_eq S hx0 hT hcα hs hcx hh hsol hslope hN hK hτ hc
      (dW j) hsm
    exact ⟨a', b', hout, lqRateBound_of_eq heq C⟩
  · refine ⟨a j, b j, hab j, lqRateBound_of_ne_top S (one_le_rule57N j)
      (lqTrueErr_ne_top S hx0 hT hcα hs hcx hh hsol (one_le_rule57N j) _ _ _)
      (lqRefErr_ne_top S hT _ _ _) ?_⟩
    exact Finset.single_le_sum (f := fun j => (rule57N j : ℝ) ^ 2
      * ((lqTrueErr x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 (a j) (b j)).toReal
        + (lqRefErr x0 T cα s cx h cg S Y (rule57N j) (rule57K j) 0 2 (a j) (b j)).toReal))
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))

end MVFBSDE.Acceptance
