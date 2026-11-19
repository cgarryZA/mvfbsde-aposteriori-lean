/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57Common

/-!
# The difference of the terms of (5.5)

For the `i`-th terms `A_i` (left) and `B_i` (right) of the maxima of (5.5) of Section 5.1
(arXiv v3, lines 3478–3492), write `e_i = X_{t_i} - X^MS_i` (the strong error of the Euler
reference), `a_i = X^MS_i - X̂_i` and `b_i = η_{t_i} X^MS_i + ξ_{t_i} - Ŷ_i`. From
`Y_{t_i} = η_{t_i} X_{t_i} + ξ_{t_i}`,

`A_i - B_i = 𝔼[2 e_i a_i + (1 + η_{t_i}²) e_i² + 2 η_{t_i} e_i b_i]`,

which is affine in the numerical solution through the cross terms `𝔼[e_i a_i]`, `𝔼[e_i b_i]`.

* `toReal_meanSq_add_sub`: the algebraic identity behind it, for square-integrable functions.
* `lqTrueTerm_sub_lqRefTerm`: the identity for the terms of (5.5).
* `lqTrueTerm_sub_lqRefTerm_update`: changing the time-`t_i` field `ŷ_i` (and nothing before)
  changes `A_i - B_i` by `-2 η_{t_i} 𝔼[e_i (ŷ'_i(X̂_i) - ŷ_i(X̂_i))]`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma toReal_meanSq_real {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (meanSq P f).toReal = ∫ ω, f ω ^ 2 ∂P := by
  rw [meanSq_eq_ofReal_integral hf, ENNReal.toReal_ofReal (integral_nonneg fun _ => by
    positivity)]
  simp [Real.norm_eq_abs, sq_abs]

omit [IsProbabilityMeasure P] in
/-- For square-integrable `e, a, b` and real `η`:
`𝔼|e + a|² + 𝔼|η e + b|² - 𝔼|a|² - 𝔼|b|² = 𝔼[2 e a + (1 + η²) e² + 2 η e b]`. -/
lemma toReal_meanSq_add_sub {e a b : Ω → ℝ} (he : MemLp e 2 P) (ha : MemLp a 2 P)
    (hb : MemLp b 2 P) (η : ℝ) :
    (meanSq P (fun ω => e ω + a ω)).toReal + (meanSq P (fun ω => η * e ω + b ω)).toReal
        - (meanSq P a).toReal - (meanSq P b).toReal
      = ∫ ω, 2 * e ω * a ω + (1 + η ^ 2) * e ω ^ 2 + 2 * η * e ω * b ω ∂P := by
  have hea : MemLp (fun ω => e ω + a ω) 2 P := he.add ha
  have heb : MemLp (fun ω => η * e ω + b ω) 2 P := (he.const_mul η).add hb
  rw [toReal_meanSq_real hea, toReal_meanSq_real heb, toReal_meanSq_real ha,
    toReal_meanSq_real hb]
  have iea : Integrable (fun ω => e ω * a ω) P := he.integrable_mul ha
  have ieb : Integrable (fun ω => e ω * b ω) P := he.integrable_mul hb
  have iee : Integrable (fun ω => e ω ^ 2) P := he.integrable_sq
  have iaa : Integrable (fun ω => a ω ^ 2) P := ha.integrable_sq
  have ibb : Integrable (fun ω => b ω ^ 2) P := hb.integrable_sq
  have h1 : ∫ ω, (e ω + a ω) ^ 2 ∂P
      = ∫ ω, (2 * (e ω * a ω) + e ω ^ 2) + a ω ^ 2 ∂P := by
    congr 1 with ω; ring
  have h2 : ∫ ω, (η * e ω + b ω) ^ 2 ∂P
      = ∫ ω, (2 * η * (e ω * b ω) + η ^ 2 * e ω ^ 2) + b ω ^ 2 ∂P := by
    congr 1 with ω; ring
  have h3 : ∫ ω, 2 * e ω * a ω + (1 + η ^ 2) * e ω ^ 2 + 2 * η * e ω * b ω ∂P
      = ∫ ω, (2 * (e ω * a ω) + e ω ^ 2) + (2 * η * (e ω * b ω) + η ^ 2 * e ω ^ 2) ∂P := by
    congr 1 with ω; ring
  have i1 : Integrable (fun ω => 2 * (e ω * a ω) + e ω ^ 2) P := (iea.const_mul 2).add iee
  have i2 : Integrable (fun ω => 2 * η * (e ω * b ω) + η ^ 2 * e ω ^ 2) P :=
    (ieb.const_mul (2 * η)).add (iee.const_mul (η ^ 2))
  rw [h1, h2, h3, integral_add i1 iaa, integral_add i2 ibb, integral_add i1 i2,
    integral_add (iea.const_mul 2) iee, integral_add (ieb.const_mul (2 * η)) (iee.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- The difference of the `i`-th terms of the two sides of (5.5): with `e_i = X_{t_i} - X^MS_i`,
`a_i = X^MS_i - X̂_i`, `b_i = η_{t_i} X^MS_i + ξ_{t_i} - Ŷ_i`, all square integrable,
`A_i - B_i = 𝔼[2 e_i a_i + (1 + η_{t_i}²) e_i² + 2 η_{t_i} e_i b_i]`. -/
theorem lqTrueTerm_sub_lqRefTerm {x0 T cα s cx h cg : ℝ} (hx0 : 0 < x0) (hT : 0 < T)
    (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx) (hh : 0 < h) (S : BrownianSetting P 1)
    {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (xmin xmax : ℝ) (a : Fin N → Fin K → ℝ) (i : Fin (N + 1)) :
    let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
    let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
    let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
    let XMS := lqXMS cα s x0 cx h cg T m N w
    let η := lqEta cα cx cg T (gridTime T N i)
    let ξ := lqXi cα cx h cg T m (gridTime T N i)
    let e : Ω → ℝ := fun ω => X (gridTime T N i) ω 0 - XMS i ω
    let ea : Ω → ℝ := fun ω => XMS i ω - hybridX cα s x0 T N yh w i ω
    let eb : Ω → ℝ := fun ω => η * XMS i ω + ξ - hybridY cα s x0 cg T N yh w i ω
    MemLp e 2 P → MemLp ea 2 P → MemLp eb 2 P →
    (lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i).toReal
        - (lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i).toReal
      = ∫ ω, 2 * e ω * ea ω + (1 + η ^ 2) * e ω ^ 2 + 2 * η * e ω * eb ω ∂P := by
  intro w yh m XMS η ξ e ea eb he ha hb
  have hti : gridTime T N i ∈ Set.Icc 0 T :=
    MVFBSDE.gridTime_mem_Icc hT.le hN (Nat.lt_succ_iff.1 i.2)
  have hY := lq_decouple x0 T cα s cx h cg hx0 hT hcα hs hcx hh Ω P S X Y Z hsol _ hti
  have hA : lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i
      = meanSq P (fun ω => e ω + ea ω) + meanSq P (fun ω => η * e ω + eb ω) := by
    simp only [lqTrueTerm, meanSq]
    congr 1
    · refine lintegral_congr fun ω => ?_
      rw [enorm_vec_sub_oneVec]
      congr 2
      simp only [e, ea]
      ring
    · refine lintegral_congr_ae ?_
      filter_upwards [hY] with ω hω
      rw [enorm_vec_sub_oneVec, hω]
      have : lqEta cα cx cg T (gridTime T N i) * X (gridTime T N i) ω 0
          + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) (gridTime T N i)
          - hybridY cα s x0 cg T N yh w i ω = η * e ω + eb ω := by
        simp only [e, eb, η, ξ, m]; ring
      rw [this]
  have hB : lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i
      = meanSq P ea + meanSq P eb := rfl
  have hfin : ∀ {f : Ω → ℝ}, MemLp f 2 P → meanSq P f ≠ ∞ := fun hf => by
    rw [meanSq_eq_ofReal_integral hf]; exact ENNReal.ofReal_ne_top
  have hea : MemLp (fun ω => e ω + ea ω) 2 P := he.add ha
  have heb : MemLp (fun ω => η * e ω + eb ω) 2 P := (he.const_mul η).add hb
  rw [hA, hB, ENNReal.toReal_add (hfin hea) (hfin heb),
    ENNReal.toReal_add (hfin ha) (hfin hb), ← toReal_meanSq_add_sub he ha hb η]
  ring

end MVFBSDE.Acceptance

namespace MVFBSDE.Acceptance

open PaperSpec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
/-- The forward component `X̂_m` of the hybrid scheme depends only on the fields `ŷ_j`,
`j < m`. -/
lemma hybridX_congr {cα s x0 T : ℝ} {N : ℕ} {yh yh' : Fin N → ℝ → ℝ}
    (w : Fin (N + 1) → Ω → ℝ) (m : Fin (N + 1))
    (hy : ∀ j : Fin N, (j : ℕ) < m → yh' j = yh j) :
    hybridX cα s x0 T N yh' w m = hybridX cα s x0 T N yh w m := by
  induction m using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hj : yh' j = yh j := hy j (by simp)
    have ih' := ih fun k hk => hy k (by simp at hk ⊢; omega)
    simp only [hybridX, Fin.induction_succ] at ih' ⊢
    rw [ih', hj]

/-- Changing the weights of the hybrid scheme at the time index `i` only (from `a` to `a'`)
changes the difference `A_i - B_i` of the `i`-th terms of (5.5) by
`-2 η_{t_i} 𝔼[e_i (ŷ'_i(X̂_i) - ŷ_i(X̂_i))]`, `e_i = X_{t_i} - X^MS_i`. -/
theorem lqTrueTerm_sub_lqRefTerm_update {x0 T cα s cx h cg : ℝ} (hx0 : 0 < x0) (hT : 0 < T)
    (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx) (hh : 0 < h) (S : BrownianSetting P 1)
    {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (xmin xmax : ℝ) (a a' : Fin N → Fin K → ℝ) (i : Fin N)
    (hagree : ∀ j, j ≠ i → a' j = a j) :
    let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
    let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
    let yh' : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a' i)
    let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
    let XMS := lqXMS cα s x0 cx h cg T m N w
    let η := lqEta cα cx cg T (gridTime T N i.castSucc)
    let ξ := lqXi cα cx h cg T m (gridTime T N i.castSucc)
    let Xh := hybridX cα s x0 T N yh w i.castSucc
    let e : Ω → ℝ := fun ω => X (gridTime T N i.castSucc) ω 0 - XMS i.castSucc ω
    MemLp e 2 P → MemLp (fun ω => XMS i.castSucc ω - Xh ω) 2 P →
    MemLp (fun ω => η * XMS i.castSucc ω + ξ - yh i (Xh ω)) 2 P →
    MemLp (fun ω => η * XMS i.castSucc ω + ξ - yh' i (Xh ω)) 2 P →
    (lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a' i.castSucc).toReal
        - (lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a' i.castSucc).toReal
      = (lqTrueTerm x0 T cα s cg S X Y N K xmin xmax a i.castSucc).toReal
        - (lqRefTerm x0 T cα s cx h cg S Y N K xmin xmax a i.castSucc).toReal
        - 2 * η * ∫ ω, e ω * (yh' i (Xh ω) - yh i (Xh ω)) ∂P := by
  intro w yh yh' m XMS η ξ Xh e he ha hb hb'
  have hX : hybridX cα s x0 T N yh' w i.castSucc = Xh :=
    hybridX_congr w _ fun j hj => by
      have : j ≠ i := fun h => by subst h; simp at hj
      simp only [yh, yh', hagree j this]
  have hYa : ∀ ω, hybridY cα s x0 cg T N yh w i.castSucc ω = yh i (Xh ω) := fun ω => by
    simp [hybridY, Xh]
  have hYa' : ∀ ω, hybridY cα s x0 cg T N yh' w i.castSucc ω = yh' i (Xh ω) := fun ω => by
    simp only [hybridY, Fin.lastCases_castSucc, ← hX]
  have ha' : MemLp (fun ω => XMS i.castSucc ω - hybridX cα s x0 T N yh' w i.castSucc ω) 2 P := by
    simp only [hX]; exact ha
  have hb1 : MemLp (fun ω => η * XMS i.castSucc ω + ξ
      - hybridY cα s x0 cg T N yh w i.castSucc ω) 2 P := by
    simp only [hYa]; exact hb
  have hb2 : MemLp (fun ω => η * XMS i.castSucc ω + ξ
      - hybridY cα s x0 cg T N yh' w i.castSucc ω) 2 P := by
    simp only [hYa']; exact hb'
  have h1 := lqTrueTerm_sub_lqRefTerm hx0 hT hcα hs hcx hh S hsol hN K xmin xmax a' i.castSucc
    he ha' hb2
  have h2 := lqTrueTerm_sub_lqRefTerm hx0 hT hcα hs hcx hh S hsol hN K xmin xmax a i.castSucc
    he ha hb1
  have i1 : Integrable (fun ω => 2 * e ω * (XMS i.castSucc ω - Xh ω)
      + (1 + η ^ 2) * e ω ^ 2 + 2 * η * e ω * (η * XMS i.castSucc ω + ξ - yh i (Xh ω))) P := by
    have u1 := (he.integrable_mul ha).const_mul 2
    have u2 := he.integrable_sq.const_mul (1 + η ^ 2)
    have u3 := (he.integrable_mul hb).const_mul (2 * η)
    refine ((u1.add u2).add u3).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  have i2 : Integrable (fun ω => e ω * (yh' i (Xh ω) - yh i (Xh ω))) P := by
    refine (he.integrable_mul (hb.sub hb')).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]; ring
  have key : ∫ ω, 2 * e ω * (XMS i.castSucc ω - hybridX cα s x0 T N yh' w i.castSucc ω)
        + (1 + η ^ 2) * e ω ^ 2 + 2 * η * e ω * (η * XMS i.castSucc ω + ξ
          - hybridY cα s x0 cg T N yh' w i.castSucc ω) ∂P
      = ∫ ω, 2 * e ω * (XMS i.castSucc ω - Xh ω) + (1 + η ^ 2) * e ω ^ 2
          + 2 * η * e ω * (η * XMS i.castSucc ω + ξ - hybridY cα s x0 cg T N yh w i.castSucc ω) ∂P
        - 2 * η * ∫ ω, e ω * (yh' i (Xh ω) - yh i (Xh ω)) ∂P := by
    simp only [hYa]
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul (2 * η))]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hYa', congrFun hX ω]
    ring
  rw [h1, h2]
  exact key

end MVFBSDE.Acceptance
