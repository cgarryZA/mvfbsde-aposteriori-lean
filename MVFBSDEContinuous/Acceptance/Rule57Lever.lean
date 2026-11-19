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

end MVFBSDE.Acceptance
