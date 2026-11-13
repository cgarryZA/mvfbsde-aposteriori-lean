/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5RateBounded
import MVFBSDEContinuous.Examples5.LQRelative

/-!
# The corrected rate of (5.5) from a strong error bound

The corrected clause `PaperSpec.lq_true_error_relative` of (5.5) (arXiv v3, lines 3478–3492)
follows from a bound on the distance of the exact pair `(X_{t_i}, Y_{t_i})` from the reference
pair `(X^MS_i, η_{t_i} X^MS_i + ξ_{t_i})` at the grid times: if
`𝔼|X_{t_i} - X^MS_i|² + 𝔼|Y_{t_i} - η_{t_i} X^MS_i - ξ_{t_i}|² ≤ (K/N)²` for every `N ≥ 1` and
`i ≤ N`, with `K` depending on the solution only, then the two sides of (5.5) differ by at most
`2(K/N)(rhs)^{1/2} + 8(K/N)²`, for every numerical solution. The control sums of the two sides
are equal.

* `LqStrongBound`: the strong bound on the grid.
* `lq_true_error_relative_of_strongBound`: the corrected clause for one solution.
* `lq_true_error_relative_of_forall_strongBound`: `PaperSpec.lq_true_error_relative` from the
  strong bound for every solution of (5.1) with `c_g ≥ 0`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The strong bound of the Euler reference `X^MS` of (5.5) for the processes `X, Y`: for some
`K > 0` and all `N ≥ 1`, `i ≤ N`,
`𝔼|X_{t_i} - X^MS_i|² + 𝔼|Y_{t_i} - η_{t_i} X^MS_i - ξ_{t_i}|² ≤ (K/N)²`, where `ξ` is built from
`m(r) = 𝔼[Y_r]`. -/
def LqStrongBound (S : BrownianSetting P 1) (x0 T cα s cx h cg : ℝ) (X Y : ℝ → Ω → Vec 1) :
    Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ i : Fin (N + 1),
    meanSq P (fun ω => X (gridTime T N i) ω 0
        - lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N
          (fun i ω => S.gridW T N i ω 0) i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω 0
        - (lqEta cα cx cg T (gridTime T N i) * lqXMS cα s x0 cx h cg T
            (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0) i ω
          + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N i)))
      ≤ ENNReal.ofReal ((K / N) ^ 2)

omit [IsProbabilityMeasure P] in
lemma measurable_lqXMS (cα s x0 cx h cg T : ℝ) (m : ℝ → ℝ) (N : ℕ) {w : Fin (N + 1) → Ω → ℝ}
    (hw : ∀ i, Measurable (w i)) (i : Fin (N + 1)) :
    Measurable (lqXMS cα s x0 cx h cg T m N w i) := by
  induction i using Fin.induction with
  | zero => exact measurable_const
  | succ i ih =>
    have hs : lqXMS cα s x0 cx h cg T m N w i.succ = fun ω =>
        eulerStep (lqDrift cα cx h cg T m) (fun _ _ => s) (gridTime T N i)
          (lqXMS cα s x0 cx h cg T m N w i.castSucc ω) (stepSize T N)
          (w i.succ ω - w i.castSucc ω) := by
      funext ω; simp only [lqXMS, Fin.induction_succ]
    rw [hs]
    have h1 := hw i.succ
    have h2 := hw i.castSucc
    unfold eulerStep lqDrift
    fun_prop

omit [IsProbabilityMeasure P] in
lemma meanSq_neg' (f : Ω → ℝ) : meanSq P (fun ω => -f ω) = meanSq P f := by
  simp [meanSq]

omit [MeasurableSpace Ω] in
lemma enorm_vec_sub_oneVec (v : Vec 1) (x : ℝ) : ‖v - oneVec x‖ₑ = ‖v 0 - x‖ₑ := by
  conv_lhs => rw [eq_oneVec v]
  rw [← oneVec_sub, enorm_oneVec]

/-- The corrected rate of (5.5) for one solution with the strong bound: there is `C` such that
for every family of numerical solutions and every `N ≥ 1`, the two sides of (5.5) differ by at
most `C (N^{-1} rhs^{1/2} + N^{-2})`. -/
theorem lq_true_error_relative_of_strongBound {x0 T cα s cx h cg : ℝ} (hT : 0 < T)
    (S : BrownianSetting P 1) {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    (hK : LqStrongBound S x0 T cα s cx h cg X Y) :
    ∃ C : ℝ, ∀ (K : ℕ → ℕ), (∀ N, 3 ≤ K N) → ∀ (xmin xmax : ℝ)
      (a b : ∀ N : ℕ, Fin N → Fin (K N) → ℝ), ∀ N : ℕ, 1 ≤ N →
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (a N i)
      let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (b N i)
      let Xh := hybridX cα s x0 T N yh w
      let Yh := hybridY cα s x0 cg T N yh w
      let Zh := hybridZ cα s x0 T N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
      let XMS := lqXMS cα s x0 cx h cg T m N w
      let lhs := errGridAt P T N X Y
        (fun i _ => oneMat (s * lqEta cα cx cg T (gridTime T N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta cα cx cg T (gridTime T N i) * XMS i ω
            + lqXi cα cx h cg T m (gridTime T N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
          * ENNReal.ofReal (stepSize T N)
      let rem := ENNReal.ofReal C * (rhs ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ))
        + ENNReal.ofReal (1 / (N : ℝ) ^ 2))
      lhs ≤ rhs + rem ∧ rhs ≤ lhs + rem := by
  obtain ⟨κ, hκ, hbound⟩ := hK
  refine ⟨2 * κ + 8 * κ ^ 2, fun K _ xmin xmax a b N hN => ?_⟩
  intro w yh zh Xh Yh Zh m XMS lhs rhs rem
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set ε : ℝ := κ / N with hεdef
  have hε : 0 < ε := div_pos hκ hN0
  -- measurability of the reference differences
  have hw : ∀ i, Measurable (w i) := fun i => (S.motion.W 0).measurable_eval _
  have hXMS : ∀ i, Measurable (XMS i) := measurable_lqXMS cα s x0 cx h cg T m N hw
  have hti : ∀ i : Fin (N + 1), gridTime T N i ∈ Set.Icc 0 T := fun i =>
    MVFBSDE.gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 i.2)
  have hX0 : ∀ i : Fin (N + 1), Measurable fun ω => X (gridTime T N i) ω 0 := fun i =>
    by
    have hm := ((hsol.X_mem.adapted _ (hti i)).mono (S.filtration.le _)).measurable
    exact ((WithLp.measurable_ofLp 2 _).comp hm).eval
  have hY0 : ∀ i : Fin (N + 1), Measurable fun ω => Y (gridTime T N i) ω 0 := fun i =>
    by
    have hm := ((hsol.Y_mem.adapted _ (hti i)).mono (S.filtration.le _)).measurable
    exact ((WithLp.measurable_ofLp 2 _).comp hm).eval
  -- the three families
  set η : Fin (N + 1) → ℝ := fun i => lqEta cα cx cg T (gridTime T N i) with hη
  set ξ : Fin (N + 1) → ℝ := fun i => lqXi cα cx h cg T m (gridTime T N i) with hξ
  set A : Fin (N + 1) → ℝ≥0∞ := fun i =>
    meanSq P (fun ω => X (gridTime T N i) ω - oneVec (Xh i ω))
      + meanSq P (fun ω => Y (gridTime T N i) ω - oneVec (Yh i ω)) with hA
  set B : Fin (N + 1) → ℝ≥0∞ := fun i => meanSq P (fun ω => XMS i ω - Xh i ω)
      + meanSq P (fun ω => η i * XMS i ω + ξ i - Yh i ω) with hB
  set E : Fin (N + 1) → ℝ≥0∞ := fun i =>
    meanSq P (fun ω => X (gridTime T N i) ω 0 - XMS i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i)) with hE
  set Sz : ℝ≥0∞ := ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
      * ENNReal.ofReal (stepSize T N) with hSz
  have hE_le : ∀ i, E i ≤ ENNReal.ofReal (ε ^ 2) := fun i => hbound N hN i
  have hA_eq : ∀ i, A i = meanSq P (fun ω => (XMS i ω - Xh i ω)
        + (X (gridTime T N i) ω 0 - XMS i ω))
      + meanSq P (fun ω => (η i * XMS i ω + ξ i - Yh i ω)
        + (Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i))) := fun i => by
    simp only [hA, meanSq, enorm_vec_sub_oneVec]
    congr 1 <;> congr 1 <;> funext ω <;> congr 2 <;> ring
  have hB_eq : ∀ i, B i = meanSq P (fun ω => (X (gridTime T N i) ω 0 - Xh i ω)
        + -(X (gridTime T N i) ω 0 - XMS i ω))
      + meanSq P (fun ω => (Y (gridTime T N i) ω 0 - Yh i ω)
        + -(Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i))) := fun i => by
    simp only [hB]
    congr 1 <;> congr 1 <;> funext ω <;> ring
  have hA_real : ∀ i, A i = meanSq P (fun ω => X (gridTime T N i) ω 0 - Xh i ω)
      + meanSq P (fun ω => Y (gridTime T N i) ω 0 - Yh i ω) := fun i => by
    simp only [hA, meanSq, enorm_vec_sub_oneVec]
  have hab : ∀ i, ∀ l : ℝ, 0 < l →
      A i ≤ ENNReal.ofReal (1 + l) * B i + ENNReal.ofReal (1 + 1 / l) * E i := fun i l hl => by
    rw [hA_eq i]
    exact meanSq_add_two_weighted_le P _ _ _ _ ((hX0 i).sub (hXMS i)).aemeasurable
      ((hY0 i).sub (((hXMS i).const_mul _).add_const _)).aemeasurable hl
  have hba : ∀ i, ∀ l : ℝ, 0 < l →
      B i ≤ ENNReal.ofReal (1 + l) * A i + ENNReal.ofReal (1 + 1 / l) * E i := fun i l hl => by
    rw [hB_eq i, hA_real i]
    have h := meanSq_add_two_weighted_le P (fun ω => X (gridTime T N i) ω 0 - Xh i ω)
      (fun ω => -(X (gridTime T N i) ω 0 - XMS i ω))
      (fun ω => Y (gridTime T N i) ω 0 - Yh i ω)
      (fun ω => -(Y (gridTime T N i) ω 0 - (η i * XMS i ω + ξ i)))
      ((hX0 i).sub (hXMS i)).neg.aemeasurable
      ((hY0 i).sub (((hXMS i).const_mul _).add_const _)).neg.aemeasurable hl
    rwa [meanSq_neg', meanSq_neg'] at h
  obtain ⟨h1, h2⟩ := iSup_add_le_of_weighted (S := Sz) hε hE_le hab hba
  -- the two sides
  have hZ : ∑ i : Fin N, meanSq P (fun ω => oneMat (s * lqEta cα cx cg T (gridTime T N i))
      - oneMat (Zh i ω)) * ENNReal.ofReal (stepSize T N) = Sz := by
    rw [hSz]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [meanSq]
    congr 1
    funext ω
    rw [show oneMat (s * lqEta cα cx cg T (gridTime T N i)) - oneMat (Zh i ω)
      = oneMat (s * lqEta cα cx cg T (gridTime T N i) - Zh i ω) by simp [oneMat, sub_smul],
      enorm_oneMat]
  have hlhs : lhs = (⨆ i, A i) + Sz := by
    change errGridAt P T N X Y _ _ _ _ = _
    unfold errGridAt
    rw [hZ]
  have hrhs : rhs = (⨆ i, B i) + Sz := rfl
  have hr : ENNReal.ofReal (2 * ε) * ((⨆ i, B i) + Sz) ^ (1 / 2 : ℝ)
      + ENNReal.ofReal (8 * ε ^ 2) ≤ rem := by
    rw [← hrhs]
    have e1 : ENNReal.ofReal (2 * ε) = ENNReal.ofReal (2 * κ) * ENNReal.ofReal (1 / (N : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), hεdef]; congr 1; ring
    have e2 : ENNReal.ofReal (8 * ε ^ 2)
        = ENNReal.ofReal (8 * κ ^ 2) * ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), hεdef]; congr 1; ring
    have c1 : ENNReal.ofReal (2 * κ) ≤ ENNReal.ofReal (2 * κ + 8 * κ ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    have c2 : ENNReal.ofReal (8 * κ ^ 2) ≤ ENNReal.ofReal (2 * κ + 8 * κ ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    calc ENNReal.ofReal (2 * ε) * rhs ^ (1 / 2 : ℝ) + ENNReal.ofReal (8 * ε ^ 2)
        = ENNReal.ofReal (2 * κ) * (rhs ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ)))
          + ENNReal.ofReal (8 * κ ^ 2) * ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
          rw [e1, e2]; ring
      _ ≤ ENNReal.ofReal (2 * κ + 8 * κ ^ 2) * (rhs ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ)))
          + ENNReal.ofReal (2 * κ + 8 * κ ^ 2) * ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
          gcongr
      _ = rem := by rw [← mul_add]
  rw [hlhs, hrhs]
  exact ⟨h1.trans (add_le_add le_rfl hr), h2.trans (add_le_add le_rfl hr)⟩

/-- The corrected rate of (5.5), `PaperSpec.lq_true_error_relative`, holds as soon as every
solution of (5.1) with `c_g ≥ 0` satisfies the strong bound `LqStrongBound` of its Euler
reference on the grid. -/
theorem lq_true_error_relative_of_forall_strongBound
    (H : ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
        SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
        LqStrongBound S x0 T cα s cx h cg X Y) :
    PaperSpec.lq_true_error_relative := by
  intro x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω _ P _ S X Y Z hsol
  exact lq_true_error_relative_of_strongBound hT S hsol
    (H x0 T cα s cx h cg hx0 hT hcα hs hcx hh hcg Ω P S X Y Z hsol)

end MVFBSDE.Acceptance
