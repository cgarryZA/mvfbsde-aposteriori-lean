/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Rule57Lever
import MVFBSDEContinuous.Acceptance.Rule57Free
import MVFBSDEContinuous.Acceptance.Rule57Output
import MVFBSDEContinuous.Acceptance.RefutationSettings
import MVFBSDEContinuous.PaperSpec.Rule57Every

/-!
# The rate of (5.5) fails for some output at the first level of the rule (5.7)

A refutation of `PaperSpec.lq_true_error_every_output_57`, the comparison (5.5) of Section 5.1
(arXiv v3, lines 3478–3492) asked for every output of the hybrid algorithm under the parameter
rule (5.7) (lines 3540–3547). At the level `j = 2` the rule gives `N = 3` time steps and `K = 3`
indicator functions on `[0, 2]`. With one Picard iteration from the initial guess `1/3`, the
points of the forward pass at `t_1` are `8/9 + σ ΔW^λ_0`; when every sample increment lies in
`(-1, 1)` (an event of positive probability) they all lie in the middle cell, so the weights of
the two outer cells at `t_1` are left free by the least-squares losses
(`isPicardIteration_of_agree`) and any value of them gives an output. By `lever_fails` one of
these values puts the left side of (5.5) above the right side plus `C/9`, whatever `C`.

* `rule57N_two`, `rule57K_two`: `N_2 = 3`, `K_2 = 3`.
* `exists_output_fails`: on `π_3` with three cells, for samples in `(-1, 1)` and every `C`, some
  output of one Picard iteration violates the bound `C/9`.
* `lq_true_error_every_output_57_false`: the refutation, at `x_0 = T = c_α = 1`, `σ = 1/100`,
  `c_x = 4`, `h̄ = 3`, `c_g = 2`, `l = 3`, `P = 1`, for the solution `lqSolution_solves`.
* `lq_true_error_every_output_57_false_setting`: the counterexample lies in the paper's class.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace MVFBSDE.Acceptance

open PaperSpec

lemma rule57N_two : rule57N 2 = 3 := by
  have h1 : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have : nkN 2 = 3 := by
    unfold nkN
    rw [round_eq, Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  unfold rule57N
  rw [this]
  rfl

lemma rule57K_two : rule57K 2 = 3 := by
  have h1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc : ⌈√2 ^ (2 - 1)⌉ = 2 := by
    rw [Int.ceil_eq_iff]
    norm_num
    linarith
  have : nkK 2 = 3 := by
    unfold nkK
    rw [hc]
    rfl
  unfold rule57K
  rw [this]
  rfl

lemma indicatorBasis_three_eq_zero {k : Fin 3} {x : ℝ} (h : bin3 x ≠ k) :
    indicatorBasis 0 2 3 k x = 0 := by
  have hk := weightField_three (Pi.single k 1) x
  simp only [weightField, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hk
  rw [hk, if_neg h]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- On `π_3` with three indicator functions on `[0, 2]`, one Picard iteration from the initial
guess `1/3`, sample increments in `(-1, 1)` and every `C`, some output of the algorithm has the
left side of (5.5) above the right side plus `C/9`. -/
theorem exists_output_fails {N K Λ : ℕ} (hN : N = 3) (hK : K = 3)
    (v : Fin 1 → Fin N → Fin Λ → ℝ) (hv : ∀ p i l, |v p i l| < 1) (C : ℝ) :
    ∃ a b : Fin N → Fin K → ℝ, (∃ α β : Fin (1 + 1) → Fin N → Fin K → ℝ,
      IsPicardIteration 1 (1 / 100) 1 4 3 2 1 N K Λ 1 (indicatorBasis 0 2 K) α β v ∧
      α 0 = (fun _ _ => 1 / (K : ℝ)) ∧ α (Fin.last 1) = a ∧ β (Fin.last 1) = b) ∧
      ¬ LqRateBound 1 1 1 (1 / 100) 4 3 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) N K 0 2 a b C := by
  subst hN hK
  obtain ⟨α, β, hit, h0⟩ := exists_isPicardIteration 1 (1 / 100) 1 4 3 2 1 3 3 Λ 1
    (indicatorBasis 0 2 3) (fun _ _ => 1 / ((3 : ℕ) : ℝ)) v
  obtain ⟨k, hk, M, hM⟩ := lever_fails S (α (Fin.last 1)) (β (Fin.last 1)) C
  -- the points of the forward pass at `t_1` lie in the middle cell
  have hpts : ∀ q : Fin Λ, bin3 (picardPaths 1 (1 / 100) 1 1 3 Λ
      (fun j => weightField (indicatorBasis 0 2 3) (α (Fin.last 0).castSucc j)) (v (Fin.last 0))
      (1 : Fin 3).castSucc q) = 1 := by
    intro q
    have hα0 : α (Fin.last 0).castSucc = fun _ _ => 1 / ((3 : ℕ) : ℝ) := h0
    have e : picardPaths 1 (1 / 100) 1 1 3 Λ
        (fun j => weightField (indicatorBasis 0 2 3) (α (Fin.last 0).castSucc j))
        (v (Fin.last 0)) (1 : Fin 3).castSucc q
        = 1 - 1 / 1 * weightField (indicatorBasis 0 2 3) (α (Fin.last 0).castSucc 0) 1
          * stepSize 1 3 + 1 / 100 * v (Fin.last 0) 0 q := rfl
    rw [e, hα0, weightField_three, stepSize_one_three]
    have hq := abs_lt.1 (hv (Fin.last 0) 0 q)
    have hq' := abs_lt.1 (hv 0 0 q)
    unfold bin3
    rw [if_neg (by push_cast; linarith [hq'.1, hq'.2]),
      if_pos (by push_cast; linarith [hq'.1, hq'.2])]
  have hout := isPicardIteration_of_agree (n := 0) hit (lvMod (α (Fin.last 1)) k M)
    (β (Fin.last 1)) (fun i q => ?_) (fun _ _ => rfl)
  · refine ⟨_, _, ⟨_, _, hout.1, hout.2.trans h0, Function.update_self .., Function.update_self ..⟩,
      fun hb => hM hb.1⟩
  · by_cases hi : i = 1
    · subst hi
      simp only [lvMod, Function.update_self]
      exact weightField_update_of_eq_zero _ _ _ _ _
        (indicatorBasis_three_eq_zero (by rw [hpts q]; exact Ne.symm hk))
    · rw [lvMod_ne _ k M hi]

/-- The comparison (5.5) of Section 5.1 (lines 3478–3492) for every output of the hybrid
algorithm under the rule (5.7) (`PaperSpec.lq_true_error_every_output_57`) is false: at
`x_0 = T = c_α = 1`, `σ = 1/100`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, `l = 3` and one Picard
iteration, on the event of positive probability that the sample increments of the level `j = 2`
lie in `(-1, 1)`, every constant `C` is violated at `j = 2` by some output. -/
theorem lq_true_error_every_output_57_false : ¬ PaperSpec.lq_true_error_every_output_57 := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hae := h 1 1 1 (1 / 100) 4 3 2 one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) Ω P S (lqX S (1 / 100)) (lqY S (1 / 100)) (lqZ (1 / 100))
    (lqSolution_solves S (by norm_num) (by norm_num)) 3 (by simp) 1 le_rfl
  set B : Set (Fin 1 → Fin (rule57N 2) → Fin (rule57Λ 3 2) → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Ioo (-1) 1 with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hbad : (fun dW : ∀ j : ℕ, Fin 1 → Fin (rule57N j) → Fin (rule57Λ 3 j) → ℝ => dW 2) ⁻¹' B
      ⊆ {dW | ¬ ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j → ∀ a b,
        IsOutput57 1 1 1 (1 / 100) 4 3 2 3 1 j (dW j) a b →
        LqRateBound 1 1 1 (1 / 100) 4 3 2 S (lqX S (1 / 100)) (lqY S (1 / 100)) (rule57N j)
          (rule57K j) 0 2 a b C} := by
    intro dW hdW ⟨C, hC⟩
    have hv : ∀ p i l, |dW 2 p i l| < 1 := fun p i l => by
      have := Set.mem_univ_pi.1 (Set.mem_univ_pi.1 (Set.mem_univ_pi.1 hdW p) i) l
      exact abs_lt.2 this
    obtain ⟨a, b, hout, hfail⟩ := exists_output_fails S rule57N_two rule57K_two (dW 2) hv C
    exact hfail (hC 2 le_rfl a b hout)
  have hnull := measure_mono_null hbad (ae_iff.1 hae)
  haveI : ∀ j : ℕ, IsProbabilityMeasure (sampleLaw 1 (rule57N j) (rule57Λ 3 j) 1) := fun j => by
    unfold sampleLaw; infer_instance
  have hmp : MeasurePreserving
      (fun dW : ∀ j : ℕ, Fin 1 → Fin (rule57N j) → Fin (rule57Λ 3 j) → ℝ => dW 2)
      (samples57 1 3 1) (sampleLaw 1 (rule57N 2) (rule57Λ 3 2) 1) :=
    measurePreserving_eval_infinitePi (fun j => sampleLaw 1 (rule57N j) (rule57Λ 3 j) 1) 2
  rw [hmp.measure_preimage hBm.nullMeasurableSet] at hnull
  have hv : Real.toNNReal (stepSize 1 (rule57N 2)) ≠ 0 := by
    rw [rule57N_two, stepSize_one_three]; norm_num
  revert hnull
  rw [hB, PaperSpec.sampleLaw, Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
  rw [Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  exact (gaussianReal_Ioo_pos hv (by norm_num)).ne'

/-- The counterexample of `lq_true_error_every_output_57_false` lies in the paper's class: the
space is complete, every `𝔽_t` contains the null sets, `𝔽` is right-continuous and is the
completed Brownian filtration, and the generator of (5.1) at `c_α = 1`, `σ = 1/100`, `c_x = 4`,
`h̄ = 3`, `c_g = 2` has coefficients measurable jointly in `(ω, t, θ, μ)` and adapted. -/
theorem lq_true_error_every_output_57_false_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          (lqGenerator Ω 1 (1 / 100) 4 3 2).g p.1 p.2.1 p.2.2)) ∧
      (lqGenerator Ω 1 (1 / 100) 4 3 2).IsAdapted S.filtration 1 :=
  lq_true_error_output_ae_false_setting

end MVFBSDE.Acceptance
