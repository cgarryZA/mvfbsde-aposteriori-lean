/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57Identity
import MVFBSDEContinuous.Acceptance.Rule57Sign
import MVFBSDEContinuous.Acceptance.Section5RateRobust

/-!
# A free weight at `t_1` makes the two sides of (5.5) as far apart as wanted

At `x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`, `h̄ = 3`, `c_g = 2` (so `η ≡ 2`), on the grid
`π_3` with three indicator functions on `[0, 2]`, for the explicit solution of (5.1)
(`lqSolution_solves`), and for any weights `a` of the hybrid scheme (5.3) of Section 5.1
(arXiv v3, lines 3364–3393), changing the weight `M` of one outer cell `k ∈ {0, 2}` at `t_1`
moves the two sides of the comparison (5.5) (lines 3478–3492) apart without bound.

* `A_1 - B_1` is affine in `M` with slope `-4 𝔼[e_1; X̂_1 ∈ c_k]`, `e_1 = X_{t_1} - X^MS_1`
  (`lqTrueTerm_sub_lqRefTerm_update`), and the slope is nonzero for `k = 0` or `k = 2`
  (`lever_slope_ne_zero`): `e_1 = d - 2σ J_{t_1}` almost surely with a deterministic `d`, and
  `𝔼[J_{t_1}; W_{t_1} ≥ b] > 0 > 𝔼[J_{t_1}; W_{t_1} < b]` (`integral_indicator_lqJ_pos`).
* For `|M|` large the maximum of the right side of (5.5) is attained at `i = 1`
  (`lqRefTerm_le_one`): `B_1 ≥ (10/11) M² ℙ(X̂_1 ∈ c_k) - C` while `B_2`, `B_3` grow at most like
  `(55/72) M² ℙ(X̂_1 ∈ c_k)`, the weight entering `X̂_2`, `X̂_3` with the factor `τ = 1/3`.
* `lever_fails`: for every `C` some value of `M` has the left side of (5.5) above the right
  side plus `C/9`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### General facts -/

omit [IsProbabilityMeasure P] in
lemma meanSq_ne_top_of_memLp {f : Ω → ℝ} (hf : MemLp f 2 P) : meanSq P f ≠ ⊤ := by
  rw [meanSq_eq_ofReal_integral hf]; exact ENNReal.ofReal_ne_top

lemma measurable_bin3 : Measurable bin3 := by
  unfold bin3
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma bin3_eq_two_iff (x : ℝ) : bin3 x = 2 ↔ 2 ≤ x := by
  unfold bin3
  split_ifs with h1 h2 <;> simp <;> linarith

lemma bin3_eq_zero_iff (x : ℝ) : bin3 x = 0 ↔ x < 0 := by
  unfold bin3
  split_ifs with h1 h2 <;> simp [h1]

lemma measurable_weightField_three (a : Fin 3 → ℝ) :
    Measurable (weightField (indicatorBasis 0 2 3) a) := by
  rw [show weightField (indicatorBasis 0 2 3) a = fun x => a (bin3 x) from
    funext (weightField_three a)]
  exact (measurable_of_countable a).comp measurable_bin3

omit [MeasurableSpace Ω] in
lemma hybridX_succ' (cα s x0 T : ℝ) (N : ℕ) (yh : Fin N → ℝ → ℝ) (w : Fin (N + 1) → Ω → ℝ)
    (i : Fin N) (ω : Ω) :
    hybridX cα s x0 T N yh w i.succ ω = hybridX cα s x0 T N yh w i.castSucc ω
      - 1 / cα * yh i (hybridX cα s x0 T N yh w i.castSucc ω) * stepSize T N
      + s * (w i.succ ω - w i.castSucc ω) := by
  simp only [hybridX, Fin.induction_succ]

omit [IsProbabilityMeasure P] in
lemma measurable_hybridX {cα s x0 T : ℝ} {N : ℕ} {yh : Fin N → ℝ → ℝ}
    (hy : ∀ i, Measurable (yh i)) {w : Fin (N + 1) → Ω → ℝ} (hw : ∀ i, Measurable (w i))
    (i : Fin (N + 1)) : Measurable (hybridX cα s x0 T N yh w i) := by
  induction i using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    have e : hybridX cα s x0 T N yh w i.succ = fun ω => hybridX cα s x0 T N yh w i.castSucc ω
        - 1 / cα * yh i (hybridX cα s x0 T N yh w i.castSucc ω) * stepSize T N
        + s * (w i.succ ω - w i.castSucc ω) := funext (hybridX_succ' cα s x0 T N yh w i)
    rw [e]
    exact (ih.sub ((measurable_const.mul ((hy i).comp ih)).mul measurable_const)).add
      (measurable_const.mul ((hw _).sub (hw _)))

omit [MeasurableSpace Ω] in
lemma abs_hybridX_sub_le_gen {cα s x0 T : ℝ} {N : ℕ} {yh : Fin N → ℝ → ℝ} {F : ℝ}
    (hy : ∀ i x, |yh i x| ≤ F) (w : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) (ω : Ω) :
    |hybridX cα s x0 T N yh w i ω - x0 - s * (w i ω - w 0 ω)|
      ≤ (i : ℕ) * (|1 / cα| * F * |stepSize T N|) := by
  induction i using Fin.induction with
  | zero => simp [hybridX]
  | succ i ih =>
    rw [hybridX_succ']
    have e : hybridX cα s x0 T N yh w i.castSucc ω
        - 1 / cα * yh i (hybridX cα s x0 T N yh w i.castSucc ω) * stepSize T N
        + s * (w i.succ ω - w i.castSucc ω) - x0 - s * (w i.succ ω - w 0 ω)
        = (hybridX cα s x0 T N yh w i.castSucc ω - x0 - s * (w i.castSucc ω - w 0 ω))
          - 1 / cα * yh i (hybridX cα s x0 T N yh w i.castSucc ω) * stepSize T N := by ring
    rw [e]
    have h2 : |1 / cα * yh i (hybridX cα s x0 T N yh w i.castSucc ω) * stepSize T N|
        ≤ |1 / cα| * F * |stepSize T N| := by
      rw [abs_mul, abs_mul]
      gcongr
      exact hy _ _
    have h1 := ih
    simp only [Fin.val_succ, Fin.val_castSucc] at h1 ⊢
    push_cast
    calc _ ≤ |hybridX cα s x0 T N yh w i.castSucc ω - x0 - s * (w i.castSucc ω - w 0 ω)|
          + |1 / cα * yh i (hybridX cα s x0 T N yh w i.castSucc ω) * stepSize T N| :=
          abs_sub _ _
      _ ≤ _ := by linarith

lemma memLp_hybridX {cα s x0 T : ℝ} {N : ℕ} {yh : Fin N → ℝ → ℝ} {F : ℝ}
    (hy : ∀ i x, |yh i x| ≤ F) (hym : ∀ i, Measurable (yh i)) {w : Fin (N + 1) → Ω → ℝ}
    (hw : ∀ i, Measurable (w i)) (hw2 : ∀ i, MemLp (w i) 2 P) (i : Fin (N + 1)) :
    MemLp (hybridX cα s x0 T N yh w i) 2 P := by
  have hm : Measurable fun ω => hybridX cα s x0 T N yh w i ω - x0 - s * (w i ω - w 0 ω) :=
    ((measurable_hybridX hym hw i).sub measurable_const).sub
      (measurable_const.mul ((hw i).sub (hw 0)))
  have hb := MemLp.of_bound (p := 2) (μ := P) hm.aestronglyMeasurable _
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_hybridX_sub_le_gen hy w i ω)
  refine ((hb.add (memLp_const x0)).add (((hw2 i).sub (hw2 0)).const_mul s)).ae_eq
    (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

omit [IsProbabilityMeasure P] in
/-- `𝔼|u + v|² ≤ (1 + l) 𝔼|u|² + (1 + 1/l) R² ℙ(A)` when `v` vanishes off `A` and `|v| ≤ R`
on `A`. -/
lemma meanSq_add_le_on (u v : Ω → ℝ) (hv : AEMeasurable v P) {A : Set Ω} (hA : MeasurableSet A)
    {R : ℝ} (hvA : ∀ ω, |v ω| ≤ A.indicator (fun _ => R) ω) {l : ℝ} (hl : 0 < l) :
    meanSq P (fun ω => u ω + v ω)
      ≤ ENNReal.ofReal (1 + l) * meanSq P u + ENNReal.ofReal ((1 + 1 / l) * R ^ 2) * P A := by
  refine (meanSq_add_weighted_le P u v hv hl).trans (add_le_add le_rfl ?_)
  have hv2 : meanSq P v ≤ ENNReal.ofReal (R ^ 2) * P A := by
    rw [meanSq_eq_lintegral, ← lintegral_indicator_const hA]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have h := hvA ω
      rw [Set.indicator_of_mem hω] at h
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · have h := hvA ω
      rw [Set.indicator_of_notMem hω] at h ⊢
      have : v ω = 0 := abs_nonpos_iff.1 h
      simp [this]
  calc ENNReal.ofReal (1 + 1 / l) * meanSq P v
      ≤ ENNReal.ofReal (1 + 1 / l) * (ENNReal.ofReal (R ^ 2) * P A) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

omit [IsProbabilityMeasure P] in
/-- `(10/11) M² ℙ(A) ≤ 𝔼|g - Ŷ|² + 10 𝔼|g|²` when `Ŷ = M` on `A`. -/
lemma meanSq_sub_ge_on (g Yh : Ω → ℝ) (hg : Measurable g) {A : Set Ω} (hA : MeasurableSet A)
    {M : ℝ} (hY : ∀ ω ∈ A, Yh ω = M) :
    ENNReal.ofReal (10 / 11 * M ^ 2) * P A
      ≤ meanSq P (fun ω => g ω - Yh ω) + ENNReal.ofReal 10 * meanSq P g := by
  rw [meanSq_eq_lintegral, meanSq_eq_lintegral, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_right' _ (by fun_prop), ← lintegral_indicator_const hA]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, hY ω hω, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (11 * g ω - M)]
  · rw [Set.indicator_of_notMem hω]
    exact bot_le

/-! ### The scheme on `π_3` at the parameters of `lqSolution_solves` -/

variable (S : BrownianSetting P 1)

/-- The grid values `W_{t_i}` on `π_3` of `[0, 1]`. -/
def lvW : Fin 4 → Ω → ℝ := fun i ω => S.gridW 1 3 i ω 0

/-- The decoupling fields `ŷ_i = a_i^* γ` of three indicator functions on `[0, 2]`. -/
def lvYh (a : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ → ℝ :=
  fun i => weightField (indicatorBasis 0 2 3) (a i)

/-- The forward component `X̂` of the hybrid scheme on `π_3` at `x_0 = c_α = 1`,
`σ = 1/100`. -/
def lvX (a : Fin 3 → Fin 3 → ℝ) : Fin 4 → Ω → ℝ :=
  hybridX 1 (1 / 100) 1 1 3 (lvYh a) (lvW S)

/-- The Euler reference `X^MS` of (5.5) on `π_3` for the explicit solution. -/
def lvMS : Fin 4 → Ω → ℝ :=
  lqXMS 1 (1 / 100) 1 4 3 2 1 (fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P) 3 (lvW S)

/-- The value `ξ_{t_i}` of (5.2) for the explicit solution. -/
def lvXi (i : Fin 4) : ℝ :=
  lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P) (gridTime 1 3 i)

/-- The weights `a` with the weight of the cell `k` at `t_1` replaced by `M`. -/
def lvMod (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) : Fin 3 → Fin 3 → ℝ :=
  Function.update a 1 (Function.update (a 1) k M)

/-- The event `X̂_1 ∈ c_k`. -/
def lvA (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : Set Ω := {ω | bin3 (lvX S a 1 ω) = k}

/-- The strong error `e_1 = X_{t_1} - X^MS_1` of the Euler reference. -/
def lvE (ω : Ω) : ℝ := lqX S (1 / 100) (gridTime 1 3 (1 : Fin 4)) ω 0 - lvMS S 1 ω

/-- A bound of all the fields of the weights `a`. -/
def lvF (a : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ k, |a i k|

lemma measurable_lvW (i : Fin 4) : Measurable (lvW S i) := (S.motion.W 0).measurable_eval _

lemma memLp_lvW (i : Fin 4) : MemLp (lvW S i) 2 P := memLp_W S _

lemma measurable_lvYh (a : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : Measurable (lvYh a i) :=
  measurable_weightField_three _

lemma abs_lvYh_le (a : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (x : ℝ) : |lvYh a i x| ≤ lvF a :=
  (abs_weightField_three_le _ x).trans (Finset.single_le_sum
    (f := fun i => ∑ k, |a i k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ i))

lemma lvF_nonneg (a : Fin 3 → Fin 3 → ℝ) : 0 ≤ lvF a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma measurable_lvX (a : Fin 3 → Fin 3 → ℝ) (i : Fin 4) : Measurable (lvX S a i) :=
  measurable_hybridX (measurable_lvYh a) (measurable_lvW S) i

lemma memLp_lvX (a : Fin 3 → Fin 3 → ℝ) (i : Fin 4) : MemLp (lvX S a i) 2 P :=
  memLp_hybridX (abs_lvYh_le a) (measurable_lvYh a) (measurable_lvW S) (memLp_lvW S) i

lemma lvMS_eq (i : Fin 4) (ω : Ω) : lvMS S i ω = lqPE 3 i + ouV S 3 (1 / 100) i ω :=
  lqXMS_eq_add S (1 / 100) (by norm_num)
    (fun r hr => integral_lqY S (by norm_num) (by norm_num) hr) i ω

lemma memLp_lvMS (i : Fin 4) : MemLp (lvMS S i) 2 P := by
  have : lvMS S i = fun ω => lqPE 3 i + ouV S 3 (1 / 100) i ω := funext (lvMS_eq S i)
  rw [this]
  have h2 : MemLp (ouV S 3 (1 / 100) (i : ℕ)) 2 P := memLp_ouV S 3 (1 / 100) (i : ℕ)
  exact (memLp_const (lqPE 3 i)).add h2

lemma measurable_lvMS (i : Fin 4) : Measurable (lvMS S i) := by
  have : lvMS S i = fun ω => lqPE 3 i + ouV S 3 (1 / 100) i ω := funext (lvMS_eq S i)
  rw [this]
  have h2 : Measurable (ouV S 3 (1 / 100) (i : ℕ)) := measurable_ouV S 3 (1 / 100) (i : ℕ)
  exact h2.const_add _

lemma measurableSet_lvA (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : MeasurableSet (lvA S a k) :=
  (measurable_bin3.comp (measurable_lvX S a 1)) (measurableSet_singleton k)

lemma lvMod_ne (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) {j : Fin 3} (hj : j ≠ 1) :
    lvMod a k M j = a j := Function.update_of_ne hj _ _

lemma lvMod_self (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : lvMod a k (a 1 k) = a := by
  simp [lvMod]

lemma lvYh_mod_one (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M x : ℝ) :
    lvYh (lvMod a k M) 1 x = if bin3 x = k then M else lvYh a 1 x := by
  simp only [lvYh, weightField_three, lvMod, Function.update_self]
  split_ifs with h
  · rw [h, Function.update_self]
  · rw [Function.update_of_ne h]

lemma lvX_mod_one (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) :
    lvX S (lvMod a k M) 1 = lvX S a 1 := by
  funext ω
  change 1 - 1 / 1 * lvYh (lvMod a k M) 0 1 * stepSize 1 3 + 1 / 100 * (lvW S 1 ω - lvW S 0 ω)
    = 1 - 1 / 1 * lvYh a 0 1 * stepSize 1 3 + 1 / 100 * (lvW S 1 ω - lvW S 0 ω)
  simp only [lvYh, lvMod_ne a k M (show (0 : Fin 3) ≠ 1 by decide)]

lemma stepSize_one_three : stepSize 1 3 = 1 / 3 := by norm_num [stepSize]

/-- The `i`-th term of the right side of (5.5) on `π_3`, with `η ≡ 2`. -/
lemma lqRefTerm_lv (a : Fin 3 → Fin 3 → ℝ) (i : Fin 4) :
    lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 a i
      = meanSq P (fun ω => lvMS S i ω - lvX S a i ω)
        + meanSq P (fun ω => 2 * lvMS S i ω + lvXi S i
          - hybridY 1 (1 / 100) 1 2 1 3 (lvYh a) (lvW S) i ω) := by
  unfold lqRefTerm
  simp only [lqEta_two]
  rfl

lemma lqRefTerm_mod_zero (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) :
    lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 0
      = lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 a 0 := by
  have h0 : lvYh (lvMod a k M) 0 = lvYh a 0 := by
    simp only [lvYh, lvMod_ne a k M (show (0 : Fin 3) ≠ 1 by decide)]
  rw [lqRefTerm_lv, lqRefTerm_lv]
  change meanSq P (fun ω => lvMS S 0 ω - 1) + meanSq P (fun ω => 2 * lvMS S 0 ω + lvXi S 0
      - lvYh (lvMod a k M) 0 1) = meanSq P (fun ω => lvMS S 0 ω - 1)
      + meanSq P (fun ω => 2 * lvMS S 0 ω + lvXi S 0 - lvYh a 0 1)
  rw [h0]

/-- The weight `M` enters `X̂_2` through `τ (M - a_{1k})` on `{X̂_1 ∈ c_k}`. -/
lemma lvX_mod_two (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) (ω : Ω) :
    lvX S a 2 ω - lvX S (lvMod a k M) 2 ω
      = (lvA S a k).indicator (fun _ => (M - a 1 k) / 3) ω := by
  have h1 := congrFun (lvX_mod_one S a k M) ω
  change lvX S a 1 ω - 1 / 1 * lvYh a 1 (lvX S a 1 ω) * stepSize 1 3
      + 1 / 100 * (lvW S 2 ω - lvW S 1 ω) - (lvX S (lvMod a k M) 1 ω
      - 1 / 1 * lvYh (lvMod a k M) 1 (lvX S (lvMod a k M) 1 ω) * stepSize 1 3
      + 1 / 100 * (lvW S 2 ω - lvW S 1 ω)) = _
  rw [h1, lvYh_mod_one, stepSize_one_three]
  by_cases hω : ω ∈ lvA S a k
  · have hb : bin3 (lvX S a 1 ω) = k := hω
    rw [if_pos hb, Set.indicator_of_mem hω]
    simp only [lvYh, weightField_three, hb]
    ring
  · have hb : bin3 (lvX S a 1 ω) ≠ k := hω
    rw [if_neg hb, Set.indicator_of_notMem hω]
    ring

lemma abs_lvX_mod_two (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) (ω : Ω) :
    |lvX S a 2 ω - lvX S (lvMod a k M) 2 ω|
      ≤ (lvA S a k).indicator (fun _ => |M - a 1 k| / 3) ω := by
  rw [lvX_mod_two]
  by_cases hω : ω ∈ lvA S a k
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, abs_div]; norm_num
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, abs_zero]

lemma abs_lvX_mod_three (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) (ω : Ω) :
    |lvX S a 3 ω - lvX S (lvMod a k M) 3 ω|
      ≤ (lvA S a k).indicator (fun _ => (|M - a 1 k| + 2 * lvF a) / 3) ω := by
  have h2 : lvYh (lvMod a k M) 2 = lvYh a 2 := by
    simp only [lvYh, lvMod_ne a k M (show (2 : Fin 3) ≠ 1 by decide)]
  change |lvX S a 2 ω - 1 / 1 * lvYh a 2 (lvX S a 2 ω) * stepSize 1 3
      + 1 / 100 * (lvW S 3 ω - lvW S 2 ω) - (lvX S (lvMod a k M) 2 ω
      - 1 / 1 * lvYh (lvMod a k M) 2 (lvX S (lvMod a k M) 2 ω) * stepSize 1 3
      + 1 / 100 * (lvW S 3 ω - lvW S 2 ω))| ≤ _
  rw [h2, stepSize_one_three]
  have e2 := lvX_mod_two S a k M ω
  by_cases hω : ω ∈ lvA S a k
  · rw [Set.indicator_of_mem hω] at e2 ⊢
    have hb1 := abs_lvYh_le a 2 (lvX S a 2 ω)
    have hb2 := abs_lvYh_le a 2 (lvX S (lvMod a k M) 2 ω)
    have e : lvX S a 2 ω - 1 / 1 * lvYh a 2 (lvX S a 2 ω) * (1 / 3)
        + 1 / 100 * (lvW S 3 ω - lvW S 2 ω) - (lvX S (lvMod a k M) 2 ω
        - 1 / 1 * lvYh a 2 (lvX S (lvMod a k M) 2 ω) * (1 / 3)
        + 1 / 100 * (lvW S 3 ω - lvW S 2 ω))
        = (M - a 1 k) / 3 - (lvYh a 2 (lvX S a 2 ω) - lvYh a 2 (lvX S (lvMod a k M) 2 ω)) / 3 := by
      rw [← e2]; ring
    rw [e]
    rw [abs_le] at hb1 hb2
    rw [abs_le]
    constructor <;>
    · cases abs_cases (M - a 1 k) <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  · rw [Set.indicator_of_notMem hω] at e2 ⊢
    have : lvX S (lvMod a k M) 2 ω = lvX S a 2 ω := by linarith
    rw [this]
    simp

/-- The term `B_1` of the right side of (5.5) grows like `M² ℙ(X̂_1 ∈ c_k)`. -/
lemma lqRefTerm_mod_one_ge (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) :
    ENNReal.ofReal (10 / 11 * M ^ 2) * P (lvA S a k)
      ≤ lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1
        + ENNReal.ofReal 10 * meanSq P (fun ω => 2 * lvMS S 1 ω + lvXi S 1) := by
  rw [lqRefTerm_lv]
  have hY : ∀ ω ∈ lvA S a k, hybridY 1 (1 / 100) 1 2 1 3 (lvYh (lvMod a k M)) (lvW S) 1 ω = M :=
    fun ω hω => by
      change lvYh (lvMod a k M) 1 (lvX S (lvMod a k M) 1 ω) = M
      rw [lvX_mod_one, lvYh_mod_one, if_pos (show bin3 (lvX S a 1 ω) = k from hω)]
  have h := meanSq_sub_ge_on (P := P) (fun ω => 2 * lvMS S 1 ω + lvXi S 1)
    (fun ω => hybridY 1 (1 / 100) 1 2 1 3 (lvYh (lvMod a k M)) (lvW S) 1 ω)
    ((measurable_const.mul (measurable_lvMS S 1)).add measurable_const)
    (measurableSet_lvA S a k) hY
  refine h.trans (add_le_add ?_ le_rfl)
  exact le_add_self

/-- The term `B_2` grows at most like `(11/90) (M - a_{1k})² ℙ(X̂_1 ∈ c_k)`. -/
lemma lqRefTerm_mod_two_le (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) :
    lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 2
      ≤ ENNReal.ofReal (1 + 10) * meanSq P (fun ω => lvMS S 2 ω - lvX S a 2 ω)
          + ENNReal.ofReal ((1 + 1 / 10) * (|M - a 1 k| / 3) ^ 2) * P (lvA S a k)
        + (ENNReal.ofReal (1 + 1) * meanSq P (fun ω => 2 * lvMS S 2 ω + lvXi S 2)
          + ENNReal.ofReal ((1 + 1 / 1) * lvF a ^ 2)) := by
  rw [lqRefTerm_lv]
  refine add_le_add ?_ ?_
  · have e : (fun ω => lvMS S 2 ω - lvX S (lvMod a k M) 2 ω) = fun ω =>
        (lvMS S 2 ω - lvX S a 2 ω) + (lvX S a 2 ω - lvX S (lvMod a k M) 2 ω) := by
      funext ω; ring
    rw [e]
    exact meanSq_add_le_on _ _ ((measurable_lvX S a 2).sub (measurable_lvX S _ 2)).aemeasurable
      (measurableSet_lvA S a k) (abs_lvX_mod_two S a k M) (by norm_num)
  · have h2 : lvYh (lvMod a k M) 2 = lvYh a 2 := by
      simp only [lvYh, lvMod_ne a k M (show (2 : Fin 3) ≠ 1 by decide)]
    change meanSq P (fun ω => 2 * lvMS S 2 ω + lvXi S 2
      - lvYh (lvMod a k M) 2 (lvX S (lvMod a k M) 2 ω)) ≤ _
    rw [h2]
    exact meanSq_sub_le _ _ one_pos fun ω => abs_lvYh_le a 2 _

/-- The term `B_3` grows at most like `(11/18) (|M - a_{1k}| + 2F)² ℙ(X̂_1 ∈ c_k)`. -/
lemma lqRefTerm_mod_three_le (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) :
    lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 3
      ≤ ENNReal.ofReal (1 + 10) * meanSq P (fun ω => lvMS S 3 ω - lvX S a 3 ω)
          + ENNReal.ofReal ((1 + 1 / 10) * ((|M - a 1 k| + 2 * lvF a) / 3) ^ 2) * P (lvA S a k)
        + (ENNReal.ofReal (1 + 10)
            * meanSq P (fun ω => 2 * lvMS S 3 ω + lvXi S 3 - 2 * lvX S a 3 ω)
          + ENNReal.ofReal ((1 + 1 / 10) * (2 * ((|M - a 1 k| + 2 * lvF a) / 3)) ^ 2)
            * P (lvA S a k)) := by
  rw [lqRefTerm_lv]
  have hm : Measurable fun ω => lvX S a 3 ω - lvX S (lvMod a k M) 3 ω :=
    (measurable_lvX S a 3).sub (measurable_lvX S _ 3)
  refine add_le_add ?_ ?_
  · have e : (fun ω => lvMS S 3 ω - lvX S (lvMod a k M) 3 ω) = fun ω =>
        (lvMS S 3 ω - lvX S a 3 ω) + (lvX S a 3 ω - lvX S (lvMod a k M) 3 ω) := by
      funext ω; ring
    rw [e]
    exact meanSq_add_le_on _ _ hm.aemeasurable (measurableSet_lvA S a k)
      (abs_lvX_mod_three S a k M) (by norm_num)
  · have e : (fun ω => 2 * lvMS S 3 ω + lvXi S 3
        - hybridY 1 (1 / 100) 1 2 1 3 (lvYh (lvMod a k M)) (lvW S) 3 ω) = fun ω =>
        (2 * lvMS S 3 ω + lvXi S 3 - 2 * lvX S a 3 ω)
          + 2 * (lvX S a 3 ω - lvX S (lvMod a k M) 3 ω) := by
      funext ω
      change 2 * lvMS S 3 ω + lvXi S 3 - 2 * lvX S (lvMod a k M) 3 ω = _
      ring
    rw [e]
    refine meanSq_add_le_on _ _ (hm.const_mul 2).aemeasurable (measurableSet_lvA S a k)
      (fun ω => ?_) (by norm_num)
    have h := abs_lvX_mod_three S a k M ω
    rw [abs_mul, abs_two]
    by_cases hω : ω ∈ lvA S a k
    · rw [Set.indicator_of_mem hω] at h ⊢; linarith
    · rw [Set.indicator_of_notMem hω] at h ⊢; linarith

lemma memLp_lvG (i : Fin 4) : MemLp (fun ω => 2 * lvMS S i ω + lvXi S i) 2 P :=
  ((memLp_lvMS S i).const_mul 2).add (memLp_const _)

omit [IsProbabilityMeasure P] in
lemma meanSq_toReal_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    meanSq P f = ENNReal.ofReal (meanSq P f).toReal :=
  (ENNReal.ofReal_toReal (meanSq_ne_top_of_memLp hf)).symm

lemma lqRefTerm_ne_top (a : Fin 3 → Fin 3 → ℝ) (i : Fin 4) :
    lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 a i ≠ ⊤ := by
  rw [lqRefTerm_lv]
  refine ENNReal.add_ne_top.2 ⟨meanSq_ne_top_of_memLp ((memLp_lvMS S i).sub (memLp_lvX S a i)),
    meanSq_ne_top_of_memLp ?_⟩
  have hY : MemLp (hybridY 1 (1 / 100) 1 2 1 3 (lvYh a) (lvW S) i) 2 P := by
    cases i using Fin.lastCases with
    | last => exact (memLp_lvX S a (Fin.last 3)).const_mul 2
    | cast j =>
      have e : hybridY 1 (1 / 100) 1 2 1 3 (lvYh a) (lvW S) j.castSucc
          = fun ω => lvYh a j (lvX S a j.castSucc ω) := by
        funext ω; simp [hybridY, lvX]
      rw [e]
      exact MemLp.of_bound ((measurable_lvYh a j).comp (measurable_lvX S a _)).aestronglyMeasurable
        (lvF a) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_lvYh_le a j _)
  exact (memLp_lvG S i).sub hY

lemma ofReal_comb_three {a b c x y z d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal y
        + (ENNReal.ofReal c * ENNReal.ofReal z + ENNReal.ofReal d)
      = ENNReal.ofReal (a * x + b * y + (c * z + d)) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hd,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma ofReal_comb_four {a b c d x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal y
        + (ENNReal.ofReal c * ENNReal.ofReal z + ENNReal.ofReal d * ENNReal.ofReal w)
      = ENNReal.ofReal (a * x + b * y + (c * z + d * w)) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- For `|M|` large, the maximum of the right side of (5.5) is attained at `i = 1`, when
`ℙ(X̂_1 ∈ c_k) > 0`. -/
theorem lqRefTerm_le_one (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (hA : P (lvA S a k) ≠ 0) :
    ∃ R₀ : ℝ, ∀ M : ℝ, R₀ ≤ |M| → ∀ i : Fin 4,
      lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) i
        ≤ lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1 := by
  set p := (P (lvA S a k)).toReal with hpdef
  have hp0 : 0 < p := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hpe : P (lvA S a k) = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have m1 := memLp_lvG S 1
  have m2 := memLp_lvG S 2
  have mu2 : MemLp (fun ω => lvMS S 2 ω - lvX S a 2 ω) 2 P :=
    (memLp_lvMS S 2).sub (memLp_lvX S a 2)
  have mu3 : MemLp (fun ω => lvMS S 3 ω - lvX S a 3 ω) 2 P :=
    (memLp_lvMS S 3).sub (memLp_lvX S a 3)
  have mu3' : MemLp (fun ω => 2 * lvMS S 3 ω + lvXi S 3 - 2 * lvX S a 3 ω) 2 P :=
    (memLp_lvG S 3).sub ((memLp_lvX S a 3).const_mul 2)
  set G1 := (meanSq P (fun ω => 2 * lvMS S 1 ω + lvXi S 1)).toReal with hG1d
  set G2 := (meanSq P (fun ω => 2 * lvMS S 2 ω + lvXi S 2)).toReal with hG2d
  set U2 := (meanSq P (fun ω => lvMS S 2 ω - lvX S a 2 ω)).toReal with hU2d
  set U3 := (meanSq P (fun ω => lvMS S 3 ω - lvX S a 3 ω)).toReal with hU3d
  set U3' := (meanSq P (fun ω => 2 * lvMS S 3 ω + lvXi S 3 - 2 * lvX S a 3 ω)).toReal
    with hU3'd
  set b0 := (lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 a 0).toReal with hb0d
  have hG1 : 0 ≤ G1 := ENNReal.toReal_nonneg
  have hG2 : 0 ≤ G2 := ENNReal.toReal_nonneg
  have hU2 : 0 ≤ U2 := ENNReal.toReal_nonneg
  have hU3 : 0 ≤ U3 := ENNReal.toReal_nonneg
  have hU3' : 0 ≤ U3' := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b0 := ENNReal.toReal_nonneg
  set F := lvF a with hFd
  have hF : 0 ≤ F := lvF_nonneg a
  set c := |a 1 k| + 2 * F with hc
  have hc0 : 0 ≤ c := by positivity
  set Kc := 10 * G1 + 11 * U2 + 2 * G2 + 2 * F ^ 2 + 11 * U3 + 11 * U3' + 5 * c ^ 2 * p + b0
    with hKc
  have hK0 : 0 ≤ Kc := by positivity
  clear_value Kc c
  refine ⟨7 * Kc / p + 1, fun M hM i => ?_⟩
  have hKp : 0 ≤ 7 * Kc / p := by positivity
  have hM1 : 1 ≤ |M| := by linarith
  have hMsq : 7 * Kc / p ≤ M ^ 2 := by
    have : |M| ≤ M ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hKM : Kc ≤ M ^ 2 * p / 7 := by
    rw [div_le_iff₀ hp0] at hMsq
    linarith
  have hdel : |M - a 1 k| + 2 * F ≤ |M| + c := by
    have := abs_sub M (a 1 k)
    rw [hc]; linarith
  have hsq : (|M - a 1 k| + 2 * F) ^ 2 ≤ 5 / 4 * M ^ 2 + 5 * c ^ 2 := by
    have h0 : 0 ≤ |M - a 1 k| + 2 * F := by positivity
    have h1 : (|M - a 1 k| + 2 * F) ^ 2 ≤ (|M| + c) ^ 2 := pow_le_pow_left₀ h0 hdel 2
    have h2 : (|M| + c) ^ 2 ≤ 5 / 4 * M ^ 2 + 5 * c ^ 2 := by
      nlinarith [sq_nonneg (|M| / 2 - 2 * c), sq_abs M]
    linarith
  have hsq2 : |M - a 1 k| ^ 2 ≤ 5 / 4 * M ^ 2 + 5 * c ^ 2 := by
    have : |M - a 1 k| ^ 2 ≤ (|M - a 1 k| + 2 * F) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    linarith
  -- the lower bound of `B_1`
  set L := 10 / 11 * M ^ 2 * p - 10 * G1 with hL
  have hLB : ENNReal.ofReal L
      ≤ lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1 := by
    have h := lqRefTerm_mod_one_ge S a k M
    rw [hpe, meanSq_toReal_eq m1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)] at h
    have hL0 : 0 ≤ L := by rw [hL]; nlinarith
    have e : 10 / 11 * M ^ 2 * p = L + 10 * G1 := by rw [hL]; ring
    rw [e, ENNReal.ofReal_add hL0 (by positivity)] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h
  have hB0 : lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 0
      ≤ ENNReal.ofReal L := by
    rw [lqRefTerm_mod_zero, ← ENNReal.ofReal_toReal (lqRefTerm_ne_top S a 0)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hb0d, hL]
    linarith [mul_nonneg (sq_nonneg M) hp0.le, mul_nonneg (sq_nonneg c) hp0.le, sq_nonneg F]
  have hB2 : lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 2
      ≤ ENNReal.ofReal L := by
    refine (lqRefTerm_mod_two_le S a k M).trans ?_
    rw [hpe, meanSq_toReal_eq mu2, meanSq_toReal_eq m2, ← hU2d, ← hG2d, ← hFd,
      ofReal_comb_three (by norm_num) (by positivity) (by norm_num) hU2 hp0.le hG2
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_right hsq2 hp0.le
    have e : (1 + 1 / 10) * (|M - a 1 k| / 3) ^ 2 * p = 11 / 90 * (|M - a 1 k| ^ 2 * p) := by
      ring
    rw [e, hL]
    linarith [mul_nonneg (sq_nonneg M) hp0.le, mul_nonneg (sq_nonneg c) hp0.le, sq_nonneg F]
  have hB3 : lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 3
      ≤ ENNReal.ofReal L := by
    refine (lqRefTerm_mod_three_le S a k M).trans ?_
    rw [hpe, meanSq_toReal_eq mu3, meanSq_toReal_eq mu3', ← hU3d, ← hU3'd, ← hFd,
      ofReal_comb_four (by norm_num) (by positivity) (by norm_num) (by positivity) hU3 hp0.le
        hU3' hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_right hsq hp0.le
    have e1 : (1 + 1 / 10) * ((|M - a 1 k| + 2 * F) / 3) ^ 2 * p
        = 11 / 90 * ((|M - a 1 k| + 2 * F) ^ 2 * p) := by ring
    have e2 : (1 + 1 / 10) * (2 * ((|M - a 1 k| + 2 * F) / 3)) ^ 2 * p
        = 44 / 90 * ((|M - a 1 k| + 2 * F) ^ 2 * p) := by ring
    rw [e1, e2, hL]
    linarith [mul_nonneg (sq_nonneg M) hp0.le, mul_nonneg (sq_nonneg c) hp0.le, sq_nonneg F]
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    clear_value p G1 G2 U2 U3 U3' b0 F L
    revert i; decide
  rcases key with rfl | rfl | rfl | rfl
  exacts [hB0.trans hLB, le_rfl, hB2.trans hLB, hB3.trans hLB]

/-! ### The slope of `A_1 - B_1` in the weight `M` -/

lemma gridTime_one_three_one : gridTime 1 3 ((1 : Fin 4) : ℕ) = 1 / 3 := by
  norm_num [gridTime, stepSize]

/-- `e_1 = d - 2σ J_{t_1}` almost surely, with `d = p_{t_1} - P_1` deterministic. -/
lemma lvE_ae : lvE S =ᵐ[P] fun ω =>
    (lqP (1 / 3) - lqPE 3 1) - 2 * (1 / 100) * lqJ S (1 / 3) ω := by
  filter_upwards [contW_ae_eq S (1 / 3), (S.motion.W 0).initial_zero] with ω h1 h0
  have hg0 : gridTime 1 3 ((0 : Fin 4) : ℕ) = 0 := by simp [gridTime]
  have hou : ouV S 3 (1 / 100) ((1 : Fin 4) : ℕ) ω = (1 - 2 * stepSize 1 3) * 0
      + 1 / 100 * ((S.motion.W 0).W (gridTime 1 3 ((1 : Fin 4) : ℕ)) ω
        - (S.motion.W 0).W (gridTime 1 3 0) ω) := rfl
  unfold lvE
  rw [lvMS_eq, hou, gridTime_one_three_one, show gridTime 1 3 0 = 0 by simp [gridTime], h0]
  simp only [lqX, oneVec_apply, lqU]
  rw [h1]
  have : lqPE 3 ((1 : Fin 4) : ℕ) = lqPE 3 1 := rfl
  rw [this]
  ring

/-- `X̂_1 = κ + σ W_{t_1}` almost surely. -/
lemma lvX_one_ae (a : Fin 3 → Fin 3 → ℝ) : ∀ᵐ ω ∂P,
    lvX S a 1 ω = (1 - lvYh a 0 1 * (1 / 3)) + 1 / 100 * (S.motion.W 0).W (1 / 3) ω := by
  filter_upwards [(S.motion.W 0).initial_zero] with ω h0
  change 1 - 1 / 1 * lvYh a 0 1 * stepSize 1 3 + 1 / 100 * (lvW S 1 ω - lvW S 0 ω) = _
  simp only [lvW, gridW_zero_apply, gridTime_one_three_one, stepSize_one_three]
  rw [show gridTime 1 3 ((0 : Fin 4) : ℕ) = 0 by simp [gridTime], h0]
  ring

lemma integral_lqJ_eq_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, lqJ S t ω ∂P = 0 := by
  simp only [lqJ]
  rw [integral_const_mul, integral_lqI S ht, mul_zero]

lemma integrable_lqJ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Integrable (lqJ S t) P :=
  (integrable_lqI S ht).const_mul _

/-- The coefficient `𝔼[e_1; X̂_1 ∈ c_k]` of the weight of the cell `k` at `t_1`. -/
def lvSlope (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : ℝ := ∫ ω in lvA S a k, lvE S ω ∂P

lemma lvSlope_eq (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    lvSlope S a k = (lqP (1 / 3) - lqPE 3 1) * (P (lvA S a k)).toReal
      - 2 * (1 / 100) * ∫ ω in lvA S a k, lqJ S (1 / 3) ω ∂P := by
  unfold lvSlope
  rw [setIntegral_congr_ae (measurableSet_lvA S a k) ((lvE_ae S).mono fun ω h _ => h),
    integral_sub (integrable_const _)
    ((integrable_lqJ S ⟨by norm_num, by norm_num⟩).const_mul _).restrict,
    setIntegral_const, integral_const_mul]
  simp [Measure.real, mul_comm]

/-- The slope of `A_1 - B_1` in the weight of the cell `0` or of the cell `2` at `t_1` is not
zero. -/
theorem lvSlope_ne_zero (a : Fin 3 → Fin 3 → ℝ) : lvSlope S a 0 ≠ 0 ∨ lvSlope S a 2 ≠ 0 := by
  have hX := lvX_one_ae S a
  have ht : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hBm : ∀ b : ℝ, MeasurableSet {ω | b ≤ (S.motion.W 0).W (1 / 3) ω} := fun b =>
    measurableSet_le measurable_const ((S.motion.W 0).measurable_eval _)
  have hA2 : lvA S a 2 =ᵐ[P]
      {ω | 100 * (2 - (1 - lvYh a 0 1 * (1 / 3))) ≤ (S.motion.W 0).W (1 / 3) ω} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hX] with ω hω
    change bin3 (lvX S a 1 ω) = 2 ↔
      100 * (2 - (1 - lvYh a 0 1 * (1 / 3))) ≤ (S.motion.W 0).W (1 / 3) ω
    rw [bin3_eq_two_iff, hω]
    constructor <;> intro h <;> linarith
  have hI2 : 0 < ∫ ω in lvA S a 2, lqJ S (1 / 3) ω ∂P := by
    rw [setIntegral_congr_set hA2, ← integral_indicator (hBm _)]
    exact integral_indicator_lqJ_pos S (by norm_num) (by norm_num) _
  have hI0 : ∫ ω in lvA S a 0, lqJ S (1 / 3) ω ∂P < 0 := by
    set b := -100 * (1 - lvYh a 0 1 * (1 / 3)) with hb
    have hpos := integral_indicator_lqJ_pos S (P := P) (t := 1 / 3) (by norm_num) (by norm_num) b
    have e : ∀ᵐ ω ∂P, (lvA S a 0).indicator (lqJ S (1 / 3)) ω
        = lqJ S (1 / 3) ω - {ω | b ≤ (S.motion.W 0).W (1 / 3) ω}.indicator (lqJ S (1 / 3)) ω := by
      filter_upwards [hX] with ω hω
      by_cases h : b ≤ (S.motion.W 0).W (1 / 3) ω
      · have h' : ω ∉ lvA S a 0 := by
          change ¬ bin3 (lvX S a 1 ω) = 0
          rw [bin3_eq_zero_iff, hω, not_lt]; rw [hb] at h; linarith
        rw [Set.indicator_of_notMem h', Set.indicator_of_mem (show ω ∈ {ω | b ≤ _} from h),
          sub_self]
      · have h' : ω ∈ lvA S a 0 := by
          change bin3 (lvX S a 1 ω) = 0
          rw [bin3_eq_zero_iff, hω]; rw [hb] at h; linarith
        rw [Set.indicator_of_mem h', Set.indicator_of_notMem (show ω ∉ {ω | b ≤ _} from h),
          sub_zero]
    rw [← integral_indicator (measurableSet_lvA S a 0), integral_congr_ae e,
      integral_sub (integrable_lqJ S ht) ((integrable_lqJ S ht).indicator (hBm b)),
      integral_lqJ_eq_zero S ht]
    linarith
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h0, h2⟩ := hcon
  rw [lvSlope_eq] at h0 h2
  have hp0 : 0 ≤ (P (lvA S a 0)).toReal := ENNReal.toReal_nonneg
  have hp2 : 0 ≤ (P (lvA S a 2)).toReal := ENNReal.toReal_nonneg
  rcases le_or_gt 0 (lqP (1 / 3) - lqPE 3 1) with hd | hd
  · nlinarith [mul_nonneg hd hp0]
  · nlinarith [mul_nonneg (le_of_lt (neg_pos.2 hd)) hp2]

lemma memLp_lvE : MemLp (lvE S) 2 P := by
  have ht : gridTime 1 3 ((1 : Fin 4) : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [gridTime_one_three_one]; exact ⟨by norm_num, by norm_num⟩
  have h1 : MemLp (fun ω => lqX S (1 / 100) (gridTime 1 3 ((1 : Fin 4) : ℕ)) ω 0) 2 P := by
    simp only [lqX, oneVec_apply]
    have h2 := memLp_lqU S (s := 1 / 100) (by norm_num) (by norm_num) ht
    exact (memLp_const (lqP (gridTime 1 3 ((1 : Fin 4) : ℕ)))).add h2
  exact h1.sub (memLp_lvMS S 1)

lemma memLp_lvG_sub (a : Fin 3 → Fin 3 → ℝ) (η ξ : ℝ) :
    MemLp (fun ω => η * lvMS S 1 ω + ξ - lvYh a 1 (lvX S a 1 ω)) 2 P := by
  have h1 : MemLp (fun ω => η * lvMS S 1 ω) 2 P := (memLp_lvMS S 1).const_mul η
  have h2 : MemLp (fun ω => η * lvMS S 1 ω + ξ) 2 P := h1.add (memLp_const ξ)
  have h3 : MemLp (fun ω => lvYh a 1 (lvX S a 1 ω)) 2 P :=
    MemLp.of_bound ((measurable_lvYh a 1).comp (measurable_lvX S a 1)).aestronglyMeasurable
      (lvF a) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_lvYh_le a 1 _)
  exact h2.sub h3

/-- `A_1 - B_1` is affine in the weight `M` of the cell `k` at `t_1`, with slope
`-4 𝔼[e_1; X̂_1 ∈ c_k]`. -/
theorem lvD_eq (a : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (M : ℝ) :
    (lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
        (lvMod a k M) 1).toReal
      - (lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1).toReal
      = (lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2 a 1).toReal
        - (lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 a 1).toReal
        - 4 * (M - a 1 k) * lvSlope S a k := by
  have hsol := lqSolution_solves S (s := 1 / 100) (by norm_num) (by norm_num)
  have h := lqTrueTerm_sub_lqRefTerm_update (P := P) one_pos one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) S hsol (N := 3) (by norm_num) 3 0 2 a (lvMod a k M) 1
    (fun j hj => lvMod_ne a k M hj) (memLp_lvE S)
    ((memLp_lvMS S 1).sub (memLp_lvX S a 1)) (memLp_lvG_sub S a _ _) ?_
  swap
  · have := memLp_lvG_sub S (lvMod a k M) (lqEta 1 4 2 1 (gridTime 1 3 ((1 : Fin 4) : ℕ)))
      (lqXi 1 4 3 2 1 (fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P) (gridTime 1 3 ((1 : Fin 4) : ℕ)))
    rw [lvX_mod_one] at this
    exact this
  have e1 : ∫ ω, lvE S ω * (lvYh (lvMod a k M) 1 (lvX S a 1 ω) - lvYh a 1 (lvX S a 1 ω)) ∂P
      = (M - a 1 k) * lvSlope S a k := by
    unfold lvSlope
    rw [← integral_const_mul, ← integral_indicator (measurableSet_lvA S a k)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [lvYh_mod_one]
    by_cases hω : ω ∈ lvA S a k
    · have hb : bin3 (lvX S a 1 ω) = k := hω
      rw [if_pos hb, Set.indicator_of_mem hω]
      simp only [lvYh, weightField_three, hb]
      ring
    · have hb : bin3 (lvX S a 1 ω) ≠ k := hω
      rw [if_neg hb, Set.indicator_of_notMem hω]
      ring
  simp only [lqEta_two] at h
  rw [show (Fin.castSucc (1 : Fin 3)) = (1 : Fin 4) from rfl] at h
  have e2 : (∫ ω, (lqX S (1 / 100) (gridTime 1 3 ((1 : Fin 4) : ℕ)) ω 0
        - lqXMS 1 (1 / 100) 1 4 3 2 1 (fun r => ∫ ω, lqY S (1 / 100) r ω 0 ∂P) 3
          (fun i ω => S.gridW 1 3 i ω 0) 1 ω)
        * (weightField (indicatorBasis 0 2 3) (lvMod a k M 1)
            (hybridX 1 (1 / 100) 1 1 3 (fun i => weightField (indicatorBasis 0 2 3) (a i))
              (fun i ω => S.gridW 1 3 i ω 0) 1 ω)
          - weightField (indicatorBasis 0 2 3) (a 1)
            (hybridX 1 (1 / 100) 1 1 3 (fun i => weightField (indicatorBasis 0 2 3) (a i))
              (fun i ω => S.gridW 1 3 i ω 0) 1 ω)) ∂P)
      = (M - a 1 k) * lvSlope S a k := e1
  rw [e2] at h
  rw [h]
  ring

lemma lqZSum_lv_ne_top (a b : Fin 3 → Fin 3 → ℝ) :
    lqZSum 1 1 1 (1 / 100) 4 2 S 3 3 0 2 a b ≠ ⊤ := by
  unfold lqZSum
  refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
  refine meanSq_ne_top_of_bound (P := P) _ (K := |1 / 100 * lqEta 1 4 2 1 (gridTime 1 3 i)|
    + ∑ k, |b i k|) fun ω => ?_
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact abs_weightField_three_le _ _

/-- For every `C` and all weights `a`, `b` on `π_3`, some value of the weight of the cell `0`
or of the cell `2` at `t_1` puts the left side of (5.5) above the right side plus `C/3²`. -/
theorem lever_fails (a b : Fin 3 → Fin 3 → ℝ) (C : ℝ) :
    ∃ k : Fin 3, k ≠ 1 ∧ ∃ M : ℝ,
      ¬ lqTrueErr 1 1 1 (1 / 100) 4 3 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
          (lvMod a k M) b
        ≤ lqRefErr 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) b
          + ENNReal.ofReal (C / ((3 : ℕ) : ℝ) ^ 2) := by
  have main : ∀ k : Fin 3, k ≠ 1 → lvSlope S a k ≠ 0 → ∃ M : ℝ,
      ¬ lqTrueErr 1 1 1 (1 / 100) 4 3 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
          (lvMod a k M) b
        ≤ lqRefErr 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) b
          + ENNReal.ofReal (C / ((3 : ℕ) : ℝ) ^ 2) := by
    intro k _ hE
    have hA : P (lvA S a k) ≠ 0 := by
      intro h0
      apply hE
      unfold lvSlope
      rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
    obtain ⟨R₀, hR₀⟩ := lqRefTerm_le_one S a k hA
    set E := lvSlope S a k
    have hE0 : 0 < |E| := abs_pos.2 hE
    set D0 := (lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
        a 1).toReal - (lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 a 1).toReal
    set cC := max (C / ((3 : ℕ) : ℝ) ^ 2) 0 with hcC
    set x := max (R₀ + |a 1 k|) ((cC - D0) / (4 * |E|) + 1)
    set σ : ℝ := if 0 < E then 1 else -1
    have hσ : σ * E = |E| := by
      simp only [σ]
      split_ifs with h
      · rw [abs_of_pos h]; ring
      · rw [abs_of_nonpos (not_lt.1 h)]; ring
    have hσ1 : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
    refine ⟨a 1 k - σ * x, fun hle => ?_⟩
    set M := a 1 k - σ * x
    have hx1 : R₀ + |a 1 k| ≤ x := le_max_left _ _
    have hx2 : (cC - D0) / (4 * |E|) + 1 ≤ x := le_max_right _ _
    have hM : R₀ ≤ |M| := by
      have : |σ * x| ≤ |M| + |a 1 k| := by
        have h := abs_sub (a 1 k) M
        have e : a 1 k - M = σ * x := by simp only [M]; ring
        rw [e] at h; linarith
      rw [abs_mul, hσ1, one_mul] at this
      linarith [le_abs_self x]
    have hD := lvD_eq S a k M
    have hDM : cC < (lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
        (lvMod a k M) 1).toReal
        - (lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1).toReal := by
      rw [hD]
      have e : -(4 * (M - a 1 k) * E) = 4 * x * |E| := by
        simp only [M]; rw [← hσ]; ring
      have h4 : cC - D0 < 4 * x * |E| := by
        have h5 : (cC - D0) / (4 * |E|) < x := by linarith
        rw [div_lt_iff₀ (by positivity)] at h5
        linarith
      linarith
    -- the two sides through their terms
    rw [lqTrueErr_eq, lqRefErr_eq] at hle
    set Z := lqZSum 1 1 1 (1 / 100) 4 2 S 3 3 0 2 (lvMod a k M) b
    have hZ : Z ≠ ⊤ := lqZSum_lv_ne_top S _ _
    have h1 : lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
        (lvMod a k M) 1 + Z
        ≤ lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1
          + ENNReal.ofReal (C / ((3 : ℕ) : ℝ) ^ 2) + Z := by
      calc _ ≤ (⨆ i, lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) 3 3 0 2
            (lvMod a k M) i) + Z :=
            add_le_add (le_iSup (fun i => lqTrueTerm 1 1 1 (1 / 100) 2 S (lqX S (1 / 100))
              (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) i) 1) le_rfl
        _ ≤ (⨆ i, lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) i)
            + Z + ENNReal.ofReal (C / ((3 : ℕ) : ℝ) ^ 2) := hle
        _ ≤ lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1 + Z
            + ENNReal.ofReal (C / ((3 : ℕ) : ℝ) ^ 2) :=
            add_le_add (add_le_add (iSup_le (hR₀ M hM)) le_rfl) le_rfl
        _ = _ := by ring
    have h2 := (ENNReal.add_le_add_iff_right hZ).1 h1
    have hB : lqRefTerm 1 1 1 (1 / 100) 4 3 2 S (lqY S (1 / 100)) 3 3 0 2 (lvMod a k M) 1
        + ENNReal.ofReal (C / ((3 : ℕ) : ℝ) ^ 2) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨lqRefTerm_ne_top S _ 1, ENNReal.ofReal_ne_top⟩
    have h3 := ENNReal.toReal_mono hB h2
    rw [ENNReal.toReal_add (lqRefTerm_ne_top S _ 1) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ← hcC] at h3
    linarith
  rcases lvSlope_ne_zero S a with h | h
  · exact ⟨0, by decide, main 0 (by decide) h⟩
  · exact ⟨2, by decide, main 2 (by decide) h⟩

end MVFBSDE.Acceptance
