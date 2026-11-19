/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section5Rule57

/-!
# Almost surely, all the sample increments of the late levels of (5.7) are small

Under the joint law `samples57` of the sample increments of all refinement levels of the rule
(5.7) (Section 5.1 of arXiv v3), for every `ε > 0`, almost surely `σ |ΔW^{p,λ}_i| < ε` for every
Picard step `p`, time step `i` and sample `λ` of all large levels `j`.

* `gaussianReal_abs_ge_le`: the Gaussian tail bound `ℙ(|G| ≥ δ) ≤ 2 e^{-δ²/(2v)}`.
* `rule57N_ge`, `rule57N_le`, `rule57Λ_le`, `rule57K_ge`: the sizes of the rule (5.7) against
  `y_j = √2^{j-1}`.
* `ae_eventually_small`: the first Borel–Cantelli lemma; the sum over `j` of
  `P N_j Λ_j · 2 e^{-δ² N_j/(2T)}` is finite.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Nat

namespace MVFBSDE.Acceptance

open PaperSpec

/-- `ℙ(|G| ≥ δ) ≤ 2 e^{-δ²/(2v)}` for a centred Gaussian `G` of variance `v > 0`. -/
lemma gaussianReal_abs_ge_le {v : NNReal} (hv : 0 < (v : ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal 0 v).real {x | δ ≤ |x|} ≤ 2 * Real.exp (-δ ^ 2 / (2 * v)) := by
  set μ := gaussianReal 0 v
  have hmgf : ∀ t, mgf id μ t = Real.exp (v * t ^ 2 / 2) := fun t => by
    rw [mgf_gaussianReal (μ := 0) (v := v) (by simp [μ]) t]; ring_nf
  have hup := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) δ (t := δ / v) (by positivity)
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (δ / v))
  have hlo := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (-δ) (t := -(δ / v))
    (by have : 0 ≤ δ / v := by positivity
        linarith)
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-(δ / v)))
  rw [hmgf, ← Real.exp_add] at hup hlo
  have e1 : -(δ / v) * δ + v * (δ / v) ^ 2 / 2 = -δ ^ 2 / (2 * v) := by field_simp; ring
  have e2 : -(-(δ / v)) * -δ + v * (-(δ / v)) ^ 2 / 2 = -δ ^ 2 / (2 * v) := by
    field_simp; ring
  rw [e1] at hup
  rw [e2] at hlo
  have hsub : {x : ℝ | δ ≤ |x|} ⊆ {x | δ ≤ id x} ∪ {x | id x ≤ -δ} := fun x hx => by
    simp only [Set.mem_union, Set.mem_setOf_eq, id]
    rcases le_abs'.1 (show δ ≤ |x| from hx) with h | h <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  calc μ.real {x | δ ≤ |x|} ≤ μ.real ({x | δ ≤ id x} ∪ {x | id x ≤ -δ}) :=
        measureReal_mono hsub
    _ ≤ μ.real {x | δ ≤ id x} + μ.real {x | id x ≤ -δ} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-! ### The sizes of the rule (5.7) -/

lemma one_le_sqrt2_pow (n : ℕ) : (1 : ℝ) ≤ √2 ^ n :=
  one_le_pow₀ (by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))

lemma rule57N_cast (j : ℕ) : (rule57N j : ℝ) = (nkN j : ℝ) := by
  have h1 : (1 : ℤ) ≤ nkN j := by
    unfold nkN
    rw [round_eq]
    exact Int.le_floor.2 (by push_cast; linarith [one_le_sqrt2_pow (j - 1)])
  have : ((rule57N j : ℕ) : ℤ) = nkN j := Int.toNat_of_nonneg (by omega)
  exact_mod_cast this

lemma rule57N_ge (j : ℕ) : √2 ^ (j - 1) ≤ (rule57N j : ℝ) := by
  rw [rule57N_cast, nkN, round_eq]
  have := Int.sub_one_lt_floor (2 * √2 ^ (j - 1) + 1 / 2)
  linarith [one_le_sqrt2_pow (j - 1)]

lemma rule57N_le (j : ℕ) : (rule57N j : ℝ) ≤ 2 * √2 ^ (j - 1) + 1 / 2 := by
  rw [rule57N_cast, nkN, round_eq]
  exact Int.floor_le _

lemma rule57Λ_le (l j : ℕ) : (rule57Λ l j : ℝ) ≤ 2 * (√2 ^ (j - 1)) ^ l + 1 / 2 := by
  have h0 : (0 : ℤ) ≤ nkΛ l j := by
    unfold nkΛ; rw [round_eq]
    exact Int.floor_nonneg.2 (by positivity)
  have : ((rule57Λ l j : ℕ) : ℤ) = nkΛ l j := Int.toNat_of_nonneg h0
  have hc : (rule57Λ l j : ℝ) = (nkΛ l j : ℝ) := by exact_mod_cast this
  rw [hc, nkΛ, round_eq, ← pow_mul, mul_comm (j - 1) l]
  exact Int.floor_le _

lemma rule57K_ge (j : ℕ) : √2 ^ (j - 1) ≤ (rule57K j : ℝ) := by
  have h0 : (0 : ℤ) ≤ nkK j := le_trans (by norm_num) (le_max_right _ _)
  have : ((rule57K j : ℕ) : ℤ) = nkK j := Int.toNat_of_nonneg h0
  have hc : (rule57K j : ℝ) = (nkK j : ℝ) := by exact_mod_cast this
  rw [hc, nkK]
  push_cast
  exact (Int.le_ceil _).trans (le_max_left _ _)

lemma tendsto_rule57N : Tendsto (fun j => (rule57N j : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono rule57N_ge ?_
  have h : Tendsto (fun n : ℕ => √2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact h.comp (tendsto_sub_atTop_nat 1)

lemma tendsto_rule57K : Tendsto (fun j => (rule57K j : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono rule57K_ge ?_
  have h : Tendsto (fun n : ℕ => √2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact h.comp (tendsto_sub_atTop_nat 1)

/-! ### Borel–Cantelli -/

/-- `y^{l+1} e^{-c y} ≤ (l+2)!/c^{l+2} · 1/y` for `y ≥ 1`, `c > 0`. -/
lemma pow_mul_exp_neg_le {c y : ℝ} (hc : 0 < c) (hy : 1 ≤ y) (l : ℕ) :
    y ^ (l + 1) * Real.exp (-(c * y)) ≤ ((l + 2)! / c ^ (l + 2)) * (1 / y) := by
  have hy0 : 0 < y := by linarith
  have h := Real.pow_div_factorial_le_exp (x := c * y) (by positivity) (l + 2)
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (c * y) := Real.exp_pos _
  rw [div_le_iff₀ (by positivity)] at h
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  calc y ^ (l + 1) = ((l + 2)! / c ^ (l + 2)) * (1 / y) * ((c * y) ^ (l + 2) / (l + 2)!) := by
        field_simp; ring
    _ ≤ ((l + 2)! / c ^ (l + 2)) * (1 / y) * Real.exp (c * y) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; exact h

lemma summable_tail (l Pc : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => (Pc : ℝ) * (2 * √2 ^ (j - 1) + 1 / 2)
      * (2 * (√2 ^ (j - 1)) ^ l + 1 / 2) * (2 * Real.exp (-(c * √2 ^ (j - 1)))) := by
  have hs2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set A := ((l + 2)! / c ^ (l + 2) : ℝ)
  have hA : 0 ≤ A := by positivity
  have hgeo : Summable fun j : ℕ => 18 * Pc * A * √2 * (1 / √2) ^ j :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 hs2)).mul_left _
  refine hgeo.of_nonneg_of_le (fun j => by positivity) fun j => ?_
  set y := √2 ^ (j - 1)
  have hy : 1 ≤ y := one_le_sqrt2_pow _
  have hy0 : 0 < y := by linarith
  have h1 : 2 * y + 1 / 2 ≤ 3 * y := by linarith
  have h2 : 2 * y ^ l + 1 / 2 ≤ 3 * y ^ l := by linarith [one_le_pow₀ (n := l) hy]
  have h3 := pow_mul_exp_neg_le hc hy l
  have h4 : 1 / y ≤ √2 * (1 / √2) ^ j := by
    rcases j with _ | j
    · simp [y] <;> linarith
    · simp only [y, Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
      rw [mul_comm ((√2 ^ j)⁻¹), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc (Pc : ℝ) * (2 * y + 1 / 2) * (2 * y ^ l + 1 / 2) * (2 * Real.exp (-(c * y)))
      ≤ Pc * (3 * y) * (3 * y ^ l) * (2 * Real.exp (-(c * y))) := by gcongr
    _ = 18 * Pc * (y ^ (l + 1) * Real.exp (-(c * y))) := by ring
    _ ≤ 18 * Pc * (A * (1 / y)) := by gcongr
    _ ≤ 18 * Pc * (A * (√2 * (1 / √2) ^ j)) := by gcongr
    _ = _ := by ring

/-- Almost surely in the samples of all levels of the rule (5.7), at all large levels, every
sample increment satisfies `σ |ΔW| < ε`. -/
theorem ae_eventually_small {T s ε : ℝ} (hT : 0 < T) (hs : 0 < s) (hε : 0 < ε) (l Pc : ℕ) :
    ∀ᵐ dW ∂(samples57 T l Pc), ∀ᶠ j in atTop, ∀ p i q, s * |dW j p i q| < ε := by
  set δ := ε / s
  have hδ : 0 < δ := div_pos hε hs
  haveI : ∀ j, IsProbabilityMeasure (sampleLaw T (rule57N j) (rule57Λ l j) Pc) := fun j => by
    unfold sampleLaw; infer_instance
  let A : ∀ j : ℕ, Set (Fin Pc → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ) :=
    fun j => {x | ∃ p i q, δ ≤ |x p i q|}
  let B : ℕ → Set (∀ j : ℕ, Fin Pc → Fin (rule57N j) → Fin (rule57Λ l j) → ℝ) :=
    fun j => (fun dW => dW j) ⁻¹' A j
  have hAm : ∀ j, MeasurableSet (A j) := fun j => by
    have : A j = ⋃ p, ⋃ i, ⋃ q, {x | δ ≤ |x p i q|} := by ext x; simp [A]
    rw [this]
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun i => MeasurableSet.iUnion
      fun q => measurableSet_le measurable_const ?_
    fun_prop
  -- the Gaussian bound at one level
  have hlev : ∀ j, samples57 T l Pc (B j)
      ≤ ENNReal.ofReal (Pc * rule57N j * rule57Λ l j
        * (2 * Real.exp (-δ ^ 2 / (2 * (T / rule57N j))))) := by
    intro j
    set N := rule57N j
    set Λ := rule57Λ l j
    have hN : (0 : ℝ) < N := by have := one_le_rule57N j; positivity
    have hτ : (0 : ℝ) < ((Real.toNNReal (stepSize T N) : NNReal) : ℝ) := by
      rw [Real.coe_toNNReal (stepSize T N) (div_pos hT hN).le]; exact div_pos hT hN
    have hpre : samples57 T l Pc (B j) = sampleLaw T N Λ Pc (A j) :=
      (measurePreserving_eval_infinitePi _ j).measure_preimage (hAm j).nullMeasurableSet
    rw [hpre]
    have hone : ∀ p i q, sampleLaw T N Λ Pc {x | δ ≤ |x p i q|}
        = gaussianReal 0 (Real.toNNReal (stepSize T N)) {x | δ ≤ |x|} := by
      intro p i q
      have hmp := (measurePreserving_eval (fun _ : Fin Λ =>
          gaussianReal 0 (Real.toNNReal (stepSize T N))) q).comp
        ((measurePreserving_eval (fun _ : Fin N => Measure.pi fun _ : Fin Λ =>
          gaussianReal 0 (Real.toNNReal (stepSize T N))) i).comp
        (measurePreserving_eval (fun _ : Fin Pc => Measure.pi fun _ : Fin N =>
          Measure.pi fun _ : Fin Λ => gaussianReal 0 (Real.toNNReal (stepSize T N))) p))
      exact hmp.measure_preimage (measurableSet_le measurable_const measurable_id.abs
        ).nullMeasurableSet
    have hg : gaussianReal 0 (Real.toNNReal (stepSize T N)) {x | δ ≤ |x|}
        ≤ ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * (T / N)))) := by
      have h := gaussianReal_abs_ge_le hτ hδ.le
      rw [Real.coe_toNNReal (stepSize T N) (div_pos hT hN).le] at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 (Real.toNNReal (stepSize T N)))
        {x | δ ≤ |x|})]
      exact ENNReal.ofReal_le_ofReal h
    have hcover : A j = ⋃ p, ⋃ i, ⋃ q, {x | δ ≤ |x p i q|} := by ext x; simp [A]
    rw [hcover]
    calc sampleLaw T N Λ Pc (⋃ p, ⋃ i, ⋃ q, {x | δ ≤ |x p i q|})
        ≤ ∑ p, ∑ i, ∑ q, sampleLaw T N Λ Pc {x | δ ≤ |x p i q|} :=
          (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
            (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
              measure_iUnion_fintype_le _ _))
      _ ≤ ∑ _p : Fin Pc, ∑ _i : Fin N, ∑ _q : Fin Λ,
            ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * (T / N)))) := by
          gcongr with p _ i _ q _
          rw [hone]; exact hg
      _ = ENNReal.ofReal (Pc * N * Λ * (2 * Real.exp (-δ ^ 2 / (2 * (T / N))))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          simp [mul_assoc]
  -- summability
  set c := δ ^ 2 / (2 * T)
  have hc : 0 < c := by positivity
  have hb : ∀ j, Pc * (rule57N j : ℝ) * rule57Λ l j
      * (2 * Real.exp (-δ ^ 2 / (2 * (T / rule57N j))))
      ≤ (Pc : ℝ) * (2 * √2 ^ (j - 1) + 1 / 2)
        * (2 * (√2 ^ (j - 1)) ^ l + 1 / 2) * (2 * Real.exp (-(c * √2 ^ (j - 1)))) := by
    intro j
    have hN : (0 : ℝ) < rule57N j := by have := one_le_rule57N j; positivity
    have he : -δ ^ 2 / (2 * (T / rule57N j)) ≤ -(c * √2 ^ (j - 1)) := by
      have : -δ ^ 2 / (2 * (T / rule57N j)) = -(c * rule57N j) := by
        simp only [c]; field_simp
      rw [this, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (rule57N_ge j) hc.le
    gcongr
    · exact rule57N_le j
    · exact rule57Λ_le l j
  have hsum : ∑' j, samples57 T l Pc (B j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hlev j).trans
      (ENNReal.ofReal_le_ofReal (hb j)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_tail l Pc hc)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with dW hdW
  filter_upwards [hdW] with j hj
  intro p i q
  by_contra hcon
  push Not at hcon
  exact hj ⟨p, i, q, by rw [div_le_iff₀ hs]; linarith⟩

end MVFBSDE.Acceptance
