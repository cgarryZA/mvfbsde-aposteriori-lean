/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.Section5Rule57
import MVFBSDEContinuous.Acceptance.Section5Poles
import MVFBSDEContinuous.Acceptance.Section5Relative

/-!
# The two sides of (5.5) through their terms

The two sides of the comparison (5.5) of Section 5.1 (arXiv v3, lines 3478–3492) are a maximum
over the grid times plus a sum over the control; the sums are the same on both sides, so the
comparison is between the two maxima.

* `lqTrueTerm`, `lqRefTerm`: the `i`-th terms of the maxima on the left and on the right.
* `lqTrueErr_eq`, `lqRefErr_eq`: each side is the maximum of its terms plus the common sum
  `lqZSum`.
* `lqTrueTerm_zero`: at `i = 0` the two terms coincide for every numerical solution, since
  `X̂_0 = X^MS_0 = x_0 = X_0` and `Y_0 = η_0 x_0 + ξ_0`.
* `lqTrueErr_eq_lqRefErr_of_common_max`: if both maxima are attained at one index at which the
  two terms coincide, the two sides of (5.5) are equal.
* `lqTrueErr_eq_lqRefErr_of_zero_max`: in particular when both maxima are attained at `i = 0`.
* `output_57_of_common_max`: the conclusion of `PaperSpec.lq_true_error_output_57`, with
  `C = 0`, for samples at whose every level some output has this property.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The `i`-th term `𝔼|X_{t_i} - X̂_i|² + 𝔼|Y_{t_i} - Ŷ_i|²` of the maximum on the left side of
(5.5), for the hybrid scheme with `K` indicator functions on `[x_min, x_max]` and weights `a`,
`b`. -/
def lqTrueTerm (x0 T cα s cg : ℝ) (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (N K : ℕ)
    (xmin xmax : ℝ) (a : Fin N → Fin K → ℝ) (i : Fin (N + 1)) : ℝ≥0∞ :=
  let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
  let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
  meanSq P (fun ω => X (gridTime T N i) ω - oneVec (hybridX cα s x0 T N yh w i ω))
    + meanSq P (fun ω => Y (gridTime T N i) ω - oneVec (hybridY cα s x0 cg T N yh w i ω))

/-- The `i`-th term `𝔼|X^MS_i - X̂_i|² + 𝔼|η_{t_i} X^MS_i + ξ_{t_i} - Ŷ_i|²` of the maximum on
the right side of (5.5). -/
def lqRefTerm (x0 T cα s cx h cg : ℝ) (S : BrownianSetting P 1) (Y : ℝ → Ω → Vec 1) (N K : ℕ)
    (xmin xmax : ℝ) (a : Fin N → Fin K → ℝ) (i : Fin (N + 1)) : ℝ≥0∞ :=
  let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
  let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
  let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
  let XMS := lqXMS cα s x0 cx h cg T m N w
  meanSq P (fun ω => XMS i ω - hybridX cα s x0 T N yh w i ω)
    + meanSq P (fun ω => lqEta cα cx cg T (gridTime T N i) * XMS i ω
      + lqXi cα cx h cg T m (gridTime T N i) - hybridY cα s x0 cg T N yh w i ω)

/-- The control sum `∑_{i<N} 𝔼|σ η_{t_i} - Ẑ_i|² τ_N`, common to both sides of (5.5). -/
def lqZSum (x0 T cα s cx cg : ℝ) (S : BrownianSetting P 1) (N K : ℕ) (xmin xmax : ℝ)
    (a b : Fin N → Fin K → ℝ) : ℝ≥0∞ :=
  let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
  let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
  let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (b i)
  ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i)
      - hybridZ cα s x0 T N yh zh w i ω) * ENNReal.ofReal (stepSize T N)

/-- The left side of (5.5) is the maximum of its terms plus the control sum. -/
lemma lqTrueErr_eq (x0 T cα s cx h cg : ℝ) (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1)
    (N K : ℕ) (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) :
    lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
      = (⨆ i, lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i)
        + lqZSum x0 T cα s cx cg S N K xmin xmax a b := by
  change errGridAt P T N X Y _ _ _ _ = _
  unfold errGridAt lqZSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [meanSq]
  congr 1
  funext ω
  rw [show ∀ u v : ℝ, oneMat u - oneMat v = oneMat (u - v) from fun u v => by
    simp [oneMat, sub_smul], enorm_oneMat]

/-- The right side of (5.5) is the maximum of its terms plus the control sum. -/
lemma lqRefErr_eq (x0 T cα s cx h cg : ℝ) (S : BrownianSetting P 1) (Y : ℝ → Ω → Vec 1)
    (N K : ℕ) (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) :
    lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b
      = (⨆ i, lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i)
        + lqZSum x0 T cα s cx cg S N K xmin xmax a b := rfl

/-- At `i = 0` the terms of the two sides of (5.5) coincide, for every solution of (5.1) and
every numerical solution of the class (5.3). -/
theorem lqTrueTerm_zero {x0 T cα s cx h cg : ℝ} (hx0 : 0 < x0) (hT : 0 < T) (hcα : 0 < cα)
    (hs : 0 < s) (hcx : 0 < cx) (hh : 0 < h) (S : BrownianSetting P 1)
    {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    (N K : ℕ) (xmin xmax : ℝ) (a : Fin N → Fin K → ℝ) :
    lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a 0
      = lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a 0 := by
  have ht0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
  have hX0 := lq_X_zero hsol hT.le
  have hY0 := lq_decouple x0 T cα s cx h cg hx0 hT hcα hs hcx hh Ω P S X Y Z hsol 0
    ⟨le_rfl, hT.le⟩
  unfold lqTrueTerm lqRefTerm
  simp only [ht0]
  congr 1
  · simp only [meanSq]
    rw [show (fun ω => ‖lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
        (fun i ω => S.gridW T N i ω 0) 0 ω - hybridX cα s x0 T N
          (fun i => weightField (indicatorBasis xmin xmax K) (a i))
          (fun i ω => S.gridW T N i ω 0) 0 ω‖ₑ ^ 2) = fun _ => 0 by
      funext ω; simp [lqXMS, hybridX]]
    refine lintegral_congr_ae ?_
    filter_upwards [hX0] with ω hω
    rw [enorm_vec_sub_oneVec, hω]
    simp [hybridX]
  · simp only [meanSq]
    refine lintegral_congr_ae ?_
    filter_upwards [hX0, hY0] with ω hω hY
    rw [enorm_vec_sub_oneVec, hY, hω]
    simp [lqXMS]

/-- If both maxima of (5.5) are attained at one index `i` at which the two terms coincide, the
two sides of (5.5) are equal. -/
theorem lqTrueErr_eq_lqRefErr_of_common_max {x0 T cα s cx h cg : ℝ} (S : BrownianSetting P 1)
    (X Y : ℝ → Ω → Vec 1) (N K : ℕ) (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ) (i : Fin (N + 1))
    (heq : lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i
      = lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i)
    (hA : ∀ k, lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a k
      ≤ lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i)
    (hB : ∀ k, lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a k
      ≤ lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i) :
    lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
      = lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b := by
  rw [lqTrueErr_eq, lqRefErr_eq,
    le_antisymm (iSup_le hA) (le_iSup (lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a) i),
    le_antisymm (iSup_le hB) (le_iSup (lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a) i), heq]

/-- Equal sides satisfy the comparison (5.5) with every constant `C`. -/
lemma lqRateBound_of_eq {x0 T cα s cx h cg : ℝ} {S : BrownianSetting P 1}
    {X Y : ℝ → Ω → Vec 1} {N K : ℕ} {xmin xmax : ℝ} {a b : Fin N → Fin K → ℝ}
    (heq : lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
      = lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b) (C : ℝ) :
    LqRateBound x0 T cα s cx h cg S X Y N K xmin xmax a b C :=
  ⟨heq ▸ le_self_add, heq ▸ le_self_add⟩

/-- If both maxima of (5.5) are attained at `i = 0`, the two sides of (5.5) are equal. -/
theorem lqTrueErr_eq_lqRefErr_of_zero_max {x0 T cα s cx h cg : ℝ} (hx0 : 0 < x0) (hT : 0 < T)
    (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx) (hh : 0 < h) (S : BrownianSetting P 1)
    {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    (N K : ℕ) (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ)
    (hA : ∀ k, lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a k
      ≤ lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a 0)
    (hB : ∀ k, lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a k
      ≤ lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a 0) :
    lqTrueErr x0 T cα s cx h cg S X Y N K xmin xmax a b
      = lqRefErr x0 T cα s cx h cg S Y N K xmin xmax a b :=
  lqTrueErr_eq_lqRefErr_of_common_max S X Y N K xmin xmax a b 0
    (lqTrueTerm_zero hx0 hT hcα hs hcx hh S hsol N K xmin xmax a) hA hB

/-- Both maxima of (5.5) are attained at one index at which the two terms coincide. -/
def CommonMax (x0 T cα s cx h cg : ℝ) (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1)
    (N K : ℕ) (xmin xmax : ℝ) (a : Fin N → Fin K → ℝ) : Prop :=
  ∃ i : Fin (N + 1), lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i
      = lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i ∧
    (∀ k, lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a k
      ≤ lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i) ∧
    ∀ k, lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a k
      ≤ lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i

/-- The conclusion of `PaperSpec.lq_true_error_output_57`, with `C = 0`, for one set of model
parameters, one solution of (5.1), `l` and `P`: it holds when almost every realisation of the
samples has, at every level `j ≥ 2`, an output of the algorithm whose two maxima in (5.5) are
attained at one index at which the two terms coincide. -/
theorem output_57_of_common_max {x0 T cα s cx h cg : ℝ} (S : BrownianSetting P 1)
    (X Y : ℝ → Ω → Vec 1) (l Pc : ℕ)
    (H : ∀ᵐ dW ∂(samples57 T l Pc), ∀ j : ℕ, 2 ≤ j → ∃ a b,
      IsOutput57 x0 T cα s cx h cg l Pc j (dW j) a b ∧
        CommonMax x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a) :
    ∀ᵐ dW ∂(samples57 T l Pc), ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j →
      ∃ a b, IsOutput57 x0 T cα s cx h cg l Pc j (dW j) a b ∧
        LqRateBound x0 T cα s cx h cg S X Y (rule57N j) (rule57K j) 0 2 a b C := by
  filter_upwards [H] with dW hdW
  refine ⟨0, fun j hj => ?_⟩
  obtain ⟨a, b, hout, i, heq, hA, hB⟩ := hdW j hj
  exact ⟨a, b, hout, lqRateBound_of_eq
    (lqTrueErr_eq_lqRefErr_of_common_max S X Y _ _ 0 2 a b i heq hA hB) 0⟩

end MVFBSDE.Acceptance
