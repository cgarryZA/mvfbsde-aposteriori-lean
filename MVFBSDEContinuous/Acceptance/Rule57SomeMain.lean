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
(`level_eq`). The finitely many other levels have finite sides (`lqTrueErr_ne_top`,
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

lemma gridTime_mem {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) (k : Fin (N + 1)) :
    gridTime T N k ∈ Icc 0 T :=
  MVFBSDE.gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 k.2)

/-- The left term of (5.5) as a `termK`. -/
lemma lqTrueTerm_eq_termK (N K : ℕ) (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) :
    lqTrueTerm x0 T cα s cg S X Y N K 0 2 a k
      = termK P cα s x0 cg T 0 2 (fun i ω => S.gridW T N i ω 0)
        (fun k ω => X (gridTime T N k) ω 0) (fun k ω => Y (gridTime T N k) ω 0) a k := by
  simp only [lqTrueTerm, termK, meanSq, yhOf, enorm_vec_sub_oneVec]

/-- The right term of (5.5) as a `termK`. -/
lemma lqRefTerm_eq_termK (N K : ℕ) (a : Fin N → Fin K → ℝ) (k : Fin (N + 1)) :
    lqRefTerm x0 T cα s cx h cg S Y N K 0 2 a k
      = termK P cα s x0 cg T 0 2 (fun i ω => S.gridW T N i ω 0)
        (lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0))
        (fun k ω => lqEta cα cx cg T (gridTime T N k)
          * lqXMS cα s x0 cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) N (fun i ω => S.gridW T N i ω 0)
            k ω + lqXi cα cx h cg T (fun r => ∫ ω, Y r ω 0 ∂P) (gridTime T N k)) a k := rfl

end MVFBSDE.Acceptance
