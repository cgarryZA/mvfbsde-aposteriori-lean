/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Coupling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Algebra.Order.Chebyshev

/-!
# Conditional expectations on the grid

Lemmas on conditional expectations used by the estimates of Sections 2 and 3: the one-step
orthogonal decomposition `𝔼|A + H w|² = 𝔼|A|² + c 𝔼|H|²` for `A`, `H` measurable for a
σ-algebra `m` and a vector `w` with `𝔼[w | m] = 0` and `𝔼[w w^* | m] = c I`, its consequence
`𝔼|∑_j H_j ΔW_j|² = τ_N ∑_j 𝔼|H_j|²` for the driving martingale, and the monotonicity of the
second moments of a grid martingale. All second moments are in `[0, ∞]` and need no
integrability of `A` or `H`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The map `v ↦ v v^*` is continuous. -/
lemma continuous_outer_self (d : ℕ) : Continuous fun v : Vec d => Mat.outer v v := by
  unfold Mat.outer Mat.ofMatrix
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun q => ?_
  simp only [Matrix.vecMulVec_apply]
  fun_prop

/-- The Frobenius norm of an outer product: `|u w^*| ≤ |u| |w|`. -/
lemma norm_outer_le {k l : ℕ} (u : Vec k) (v : Vec l) : ‖Mat.outer u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Mat.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul_sum]
  simp [mul_pow]

/-- The Frobenius norm bounds the operator norm: `|z w| ≤ |z| |w|`. -/
lemma norm_mulVec_le {k l : ℕ} (z : Mat k l) (w : Vec l) : ‖Mat.mulVec z w‖ ≤ ‖z‖ * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Mat.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Mat.mulVec_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The map `(z, w) ↦ z w` is continuous. -/
lemma continuous_mulVec {k l : ℕ} : Continuous fun p : Mat k l × Vec l => Mat.mulVec p.1 p.2 :=
  Mat.mulVecL.continuous₂

section Components

variable {m : MeasurableSpace Ω} {d : ℕ}

/-- The pull-out property in integrated form: `∫ f g = ∫ f 𝔼[g | m]` for a bounded
`m`-measurable `f` and an integrable `g`. -/
lemma integral_mul_eq_integral_mul_condExp (hm : m ≤ m0) [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) {r : ℝ} (hfr : ∀ ω, ‖f ω‖ ≤ r) (hg : Integrable g P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * P[g | m] ω ∂P := by
  have hfg : Integrable (f * g) P :=
    hg.bdd_mul (hf.mono hm).aestronglyMeasurable (ae_of_all _ hfr)
  change ∫ ω, (f * g) ω ∂P = _
  rw [← integral_condExp hm (f := f * g)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfg hg)

/-- A coordinate of a vector with conditional mean zero has conditional mean zero. -/
lemma condExp_apply_eq_zero {w : Ω → Vec d} (hw : Integrable w P) (hmean : P[w | m] =ᵐ[P] 0)
    (a : Fin d) : P[fun ω => w ω a | m] =ᵐ[P] 0 := by
  have h := (EuclideanSpace.proj a : Vec d →L[ℝ] ℝ).comp_condExp_comm (m := m) hw
  filter_upwards [h, hmean] with ω h1 h2
  simp only [Function.comp_def] at h1
  change P[fun x => (EuclideanSpace.proj a : Vec d →L[ℝ] ℝ) (w x) | m] ω = 0
  rw [← h1, h2]
  simp

/-- The entries of a conditional covariance `𝔼[w w^* | m] = c I`: `𝔼[w_a w_b | m] = c δ_{ab}`. -/
lemma condExp_mul_apply_eq {w : Ω → Vec d} (hw : MemLp w 2 P) {c : ℝ}
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d)
    (a b : Fin d) :
    P[fun ω => w ω a * w ω b | m] =ᵐ[P] fun _ => if a = b then c else 0 := by
  have hout : Integrable (fun ω => Mat.outer (w ω) (w ω)) P := by
    refine Integrable.mono' hw.norm.integrable_sq
      ((continuous_outer_self d).comp_aestronglyMeasurable hw.1) (ae_of_all _ fun ω => ?_)
    simpa [sq] using norm_outer_le (w ω) (w ω)
  have h := (EuclideanSpace.proj (a, b) : Mat d d →L[ℝ] ℝ).comp_condExp_comm (m := m) hout
  filter_upwards [h, hcov] with ω h1 h2
  simp only [Function.comp_def] at h1
  have : (fun ω => (EuclideanSpace.proj (a, b) : Mat d d →L[ℝ] ℝ) (Mat.outer (w ω) (w ω))) =
      fun ω => w ω a * w ω b := rfl
  rw [this] at h1
  rw [← h1, h2]
  by_cases hab : a = b <;> simp [Mat.identity, hab]

/-- A bounded `m`-measurable real function times a coordinate of `w` with `𝔼[w | m] = 0` has
integral zero. -/
lemma integral_mul_apply_eq_zero (hm : m ≤ m0) [IsFiniteMeasure P] {w : Ω → Vec d}
    (hw : Integrable w P) (hmean : P[w | m] =ᵐ[P] 0) {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    {r : ℝ} (hfr : ∀ ω, ‖f ω‖ ≤ r) (a : Fin d) : ∫ ω, f ω * w ω a ∂P = 0 := by
  have hwa : Integrable (fun ω => w ω a) P :=
    (EuclideanSpace.proj a : Vec d →L[ℝ] ℝ).integrable_comp hw
  rw [integral_mul_eq_integral_mul_condExp hm hf hfr hwa]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [condExp_apply_eq_zero hw hmean a] with ω hω
  simp [hω]

/-- A bounded `m`-measurable real function times `w_a w_b`, where `𝔼[w w^* | m] = c I`, has
integral `c δ_{ab} ∫ f`. -/
lemma integral_mul_apply_mul_apply (hm : m ≤ m0) [IsFiniteMeasure P] {w : Ω → Vec d}
    (hw : MemLp w 2 P) {c : ℝ}
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) {r : ℝ} (hfr : ∀ ω, ‖f ω‖ ≤ r) (a b : Fin d) :
    ∫ ω, f ω * (w ω a * w ω b) ∂P = if a = b then c * ∫ ω, f ω ∂P else 0 := by
  have hwa : MemLp (fun ω => w ω a) 2 P :=
    (EuclideanSpace.proj a : Vec d →L[ℝ] ℝ).comp_memLp' hw
  have hwb : MemLp (fun ω => w ω b) 2 P :=
    (EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).comp_memLp' hw
  have hab : Integrable (fun ω => w ω a * w ω b) P := hwa.integrable_mul hwb
  rw [integral_mul_eq_integral_mul_condExp hm hf hfr hab]
  rw [integral_congr_ae ((condExp_mul_apply_eq hw hcov a b).mono fun ω hω => by
    rw [hω])]
  by_cases h : a = b
  · simp only [h, if_true]; rw [← integral_const_mul]; congr 1 with ω; ring
  · simp [h]

/-- The pointwise expansion of `|A + H w|²` in coordinates. -/
lemma norm_add_mulVec_sq_eq {k : ℕ} (A : Vec k) (H : Mat k d) (w : Vec d) :
    ‖A + Mat.mulVec H w‖ ^ 2 = ∑ a, (A a ^ 2 + 2 * ∑ b, (A a * H (a, b)) * w b
      + ∑ b, ∑ c, (H (a, b) * H (a, c)) * (w b * w c)) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [PiLp.add_apply, Mat.mulVec_apply, Real.norm_eq_abs, sq_abs]
  rw [add_sq, sq (∑ b, _), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- The one-step orthogonal decomposition for bounded factors: for bounded `m`-measurable `A`, `H`
and `w` with `𝔼[w | m] = 0` and `𝔼[w w^* | m] = c I`,
`∫ |A + H w|² = ∫ |A|² + c ∫ |H|²`. -/
lemma integral_norm_add_mulVec_sq_of_bdd (hm : m ≤ m0) [IsFiniteMeasure P] {k : ℕ}
    {A : Ω → Vec k} {H : Ω → Mat k d} {w : Ω → Vec d} (hA : StronglyMeasurable[m] A)
    (hH : StronglyMeasurable[m] H) {r : ℝ} (hAr : ∀ ω, ‖A ω‖ ≤ r) (hHr : ∀ ω, ‖H ω‖ ≤ r)
    (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ}
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    ∫ ω, ‖A ω + Mat.mulVec (H ω) (w ω)‖ ^ 2 ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + c * ∫ ω, ‖H ω‖ ^ 2 ∂P := by
  have hwi : Integrable w P := hw.integrable one_le_two
  have hwb : ∀ b, Integrable (fun ω => w ω b) P := fun b =>
    (EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).integrable_comp hwi
  have hwbc : ∀ b c, Integrable (fun ω => w ω b * w ω c) P := fun b c =>
    ((EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).comp_memLp' hw).integrable_mul
      ((EuclideanSpace.proj c : Vec d →L[ℝ] ℝ).comp_memLp' hw)
  have hα : ∀ a, StronglyMeasurable[m] (fun ω => A ω a) := fun a =>
    (EuclideanSpace.proj a : Vec k →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hA
  have hαr : ∀ a ω, ‖A ω a‖ ≤ r := fun a ω => (PiLp.norm_apply_le _ a).trans (hAr ω)
  have hh : ∀ a b, StronglyMeasurable[m] (fun ω => H ω (a, b)) := fun a b =>
    (EuclideanSpace.proj (a, b) : Mat k d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hH
  have hhr : ∀ a b ω, ‖H ω (a, b)‖ ≤ r := fun a b ω =>
    (PiLp.norm_apply_le _ (a, b)).trans (hHr ω)
  have hint : ∀ {f : Ω → ℝ}, StronglyMeasurable[m] f → ∀ {s : ℝ}, (∀ ω, ‖f ω‖ ≤ s) →
      ∀ {g : Ω → ℝ}, Integrable g P → Integrable (fun ω => f ω * g ω) P :=
    fun hf _ hfs _ hg => hg.bdd_mul (hf.mono hm).aestronglyMeasurable (ae_of_all _ hfs)
  have hbdd : ∀ {f : Ω → ℝ}, StronglyMeasurable[m] f → ∀ {s : ℝ}, (∀ ω, ‖f ω‖ ≤ s) →
      Integrable f P :=
    fun hf s hfs => Integrable.of_bound (hf.mono hm).aestronglyMeasurable s (ae_of_all _ hfs)
  have hprod : ∀ a b c, StronglyMeasurable[m] (fun ω => H ω (a, b) * H ω (a, c)) :=
    fun a b c => (hh a b).mul (hh a c)
  have hprodr : ∀ a b c ω, ‖H ω (a, b) * H ω (a, c)‖ ≤ r * r := fun a b c ω => by
    rw [norm_mul]
    exact mul_le_mul (hhr a b ω) (hhr a c ω) (norm_nonneg _) ((norm_nonneg _).trans (hhr a b ω))
  have hαh : ∀ a b, StronglyMeasurable[m] (fun ω => A ω a * H ω (a, b)) :=
    fun a b => (hα a).mul (hh a b)
  have hαhr : ∀ a b ω, ‖A ω a * H ω (a, b)‖ ≤ r * r := fun a b ω => by
    rw [norm_mul]
    exact mul_le_mul (hαr a ω) (hhr a b ω) (norm_nonneg _) ((norm_nonneg _).trans (hαr a ω))
  have hα2 : ∀ a, Integrable (fun ω => A ω a ^ 2) P := fun a => by
    simpa [sq] using hint (hα a) (hαr a) (hbdd (hα a) (hαr a))
  have hh2 : ∀ a b, Integrable (fun ω => H ω (a, b) ^ 2) P := fun a b => by
    simpa [sq] using hint (hh a b) (hhr a b) (hbdd (hh a b) (hhr a b))
  -- each coordinate
  have hcoord : ∀ a, ∫ ω, (A ω a ^ 2 + 2 * ∑ b, (A ω a * H ω (a, b)) * w ω b
      + ∑ b, ∑ c', (H ω (a, b) * H ω (a, c')) * (w ω b * w ω c')) ∂P
      = ∫ ω, A ω a ^ 2 ∂P + c * ∑ b, ∫ ω, H ω (a, b) ^ 2 ∂P := by
    intro a
    have h1 : Integrable (fun ω => 2 * ∑ b, (A ω a * H ω (a, b)) * w ω b) P :=
      (integrable_finsetSum _ fun b _ => hint (hαh a b) (hαhr a b) (hwb b)).const_mul 2
    have h2 : Integrable (fun ω => ∑ b, ∑ c', (H ω (a, b) * H ω (a, c')) * (w ω b * w ω c'))
        P := integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c' _ =>
          hint (hprod a b c') (hprodr a b c') (hwbc b c')
    have h12 : Integrable (fun ω => A ω a ^ 2 + 2 * ∑ b, (A ω a * H ω (a, b)) * w ω b) P :=
      (hα2 a).add h1
    rw [integral_add h12 h2, integral_add (hα2 a) h1, integral_const_mul,
      integral_finsetSum _ fun b _ => hint (hαh a b) (hαhr a b) (hwb b),
      integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c' _ =>
          hint (hprod a b c') (hprodr a b c') (hwbc b c')]
    simp only [integral_mul_apply_eq_zero hm hwi hmean (hαh a _) (hαhr a _), Finset.sum_const_zero,
      mul_zero, add_zero]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c' _ => hint (hprod a b c') (hprodr a b c') (hwbc b c')]
    simp only [integral_mul_apply_mul_apply hm hw hcov (hprod a b _) (hprodr a b _)]
    rw [Finset.sum_ite_eq]
    simp [sq]
  calc ∫ ω, ‖A ω + Mat.mulVec (H ω) (w ω)‖ ^ 2 ∂P
      = ∫ ω, ∑ a, (A ω a ^ 2 + 2 * ∑ b, (A ω a * H ω (a, b)) * w ω b
          + ∑ b, ∑ c', (H ω (a, b) * H ω (a, c')) * (w ω b * w ω c')) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => norm_add_mulVec_sq_eq _ _ _)
    _ = ∑ a, (∫ ω, A ω a ^ 2 ∂P + c * ∑ b, ∫ ω, H ω (a, b) ^ 2 ∂P) := by
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun a _ => hcoord a
        · intro a _
          refine ((hα2 a).add ?_).add ?_
          · exact (integrable_finsetSum _ fun b _ => hint (hαh a b) (hαhr a b) (hwb b)).const_mul 2
          · exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c' _ =>
              hint (hprod a b c') (hprodr a b c') (hwbc b c')
    _ = ∫ ω, ‖A ω‖ ^ 2 ∂P + c * ∫ ω, ‖H ω‖ ^ 2 ∂P := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · rw [← integral_finsetSum _ fun a _ => hα2 a]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp [EuclideanSpace.norm_sq_eq]
        · congr 1
          simp_rw [← integral_finsetSum _ fun b _ => hh2 _ b]
          rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hh2 a b]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp [Mat.norm_sq_eq]

end Components

section OneStep

variable {m : MeasurableSpace Ω} {k d : ℕ}

/-- **The one-step orthogonal decomposition.** For `m`-measurable `A ∈ ℝ^k`, `H ∈ ℝ^{k×d}` and a
square-integrable `w ∈ ℝ^d` with `𝔼[w | m] = 0` and `𝔼[w w^* | m] = c I`,
`𝔼|A + H w|² = 𝔼|A|² + c 𝔼|H|²` in `[0, ∞]`. -/
lemma lintegral_norm_add_mulVec_sq (hm : m ≤ m0) [IsFiniteMeasure P]
    {A : Ω → Vec k} {H : Ω → Mat k d} {w : Ω → Vec d} (hA : StronglyMeasurable[m] A)
    (hH : StronglyMeasurable[m] H) (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ}
    (hc : 0 ≤ c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    ∫⁻ ω, ‖A ω + Mat.mulVec (H ω) (w ω)‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P + ENNReal.ofReal c * ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂P := by
  set S : ℕ → Set Ω := fun r => {ω | ‖A ω‖ ≤ r ∧ ‖H ω‖ ≤ r} with hS
  have hSm : ∀ r : ℕ, MeasurableSet[m] (S r) := fun r =>
    (measurableSet_le hA.norm.measurable measurable_const).inter
      (measurableSet_le hH.norm.measurable measurable_const)
  have hmono : Monotone S := fun r s hrs ω hω =>
    ⟨hω.1.trans (by exact_mod_cast hrs), hω.2.trans (by exact_mod_cast hrs)⟩
  have hunion : ⋃ r, S r = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ?_
    obtain ⟨r, hr⟩ := exists_nat_ge (max ‖A ω‖ ‖H ω‖)
    exact ⟨r, (le_max_left _ _).trans hr, (le_max_right _ _).trans hr⟩
  have hsup : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω, f ω ∂P = ⨆ r, ∫⁻ ω in S r, f ω ∂P := fun f => by
    rw [← setLIntegral_iUnion_of_directed f hmono.directed_le, hunion, Measure.restrict_univ]
  -- the identity on each `S r`
  have hr : ∀ r : ℕ, ∫⁻ ω in S r, ‖A ω + Mat.mulVec (H ω) (w ω)‖ₑ ^ 2 ∂P
      = ∫⁻ ω in S r, ‖A ω‖ₑ ^ 2 ∂P + ENNReal.ofReal c * ∫⁻ ω in S r, ‖H ω‖ₑ ^ 2 ∂P := by
    intro r
    set A' := (S r).indicator A
    set H' := (S r).indicator H
    have hA' : StronglyMeasurable[m] A' := hA.indicator (hSm r)
    have hH' : StronglyMeasurable[m] H' := hH.indicator (hSm r)
    have hA'r : ∀ ω, ‖A' ω‖ ≤ r := fun ω => by
      by_cases hω : ω ∈ S r
      · simpa [A', hω] using hω.1
      · simp [A', hω]
    have hH'r : ∀ ω, ‖H' ω‖ ≤ r := fun ω => by
      by_cases hω : ω ∈ S r
      · simpa [H', hω] using hω.2
      · simp [H', hω]
    have hind : ∀ {E : Type} [NormedAddCommGroup E] (U U' : Ω → E),
        (∀ ω, ω ∈ S r → U' ω = U ω) → (∀ ω, ω ∉ S r → U' ω = 0) →
        ∫⁻ ω in S r, ‖U ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖U' ω‖ₑ ^ 2 ∂P := by
      intro E _ U U' h1 h2
      rw [← lintegral_indicator (hm _ (hSm r))]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ S r
      · simp [hω, h1 ω hω]
      · simp [hω, h2 ω hω]
    have hmemA : MemLp A' 2 P :=
      MemLp.of_bound (hA'.mono hm).aestronglyMeasurable _ (ae_of_all _ hA'r)
    have hmemH : MemLp H' 2 P :=
      MemLp.of_bound (hH'.mono hm).aestronglyMeasurable _ (ae_of_all _ hH'r)
    have hmemHw : MemLp (fun ω => Mat.mulVec (H' ω) (w ω)) 2 P := by
      refine (hw.const_smul (r : ℝ)).of_le
        (continuous_mulVec.comp_aestronglyMeasurable
          ((hH'.mono hm).aestronglyMeasurable.prodMk hw.1)) (ae_of_all _ fun ω => ?_)
      refine (norm_mulVec_le _ _).trans ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_right (hH'r ω) (norm_nonneg _)
    rw [hind _ (fun ω => A' ω + Mat.mulVec (H' ω) (w ω)) (fun ω hω => by simp [A', H', hω])
        (fun ω hω => by simp [A', H', hω]),
      hind A A' (fun ω hω => by simp [A', hω]) (fun ω hω => by simp [A', hω]),
      hind H H' (fun ω hω => by simp [H', hω]) (fun ω hω => by simp [H', hω])]
    have e1 := meanSq_eq_ofReal_integral (P := P) (hmemA.add hmemHw)
    have e2 := meanSq_eq_ofReal_integral (P := P) hmemA
    have e3 := meanSq_eq_ofReal_integral (P := P) hmemH
    simp only [meanSq, Pi.add_apply] at e1 e2 e3
    rw [e1, e2, e3, integral_norm_add_mulVec_sq_of_bdd hm hA' hH' hA'r hH'r hw hmean hcov,
      ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
        (mul_nonneg hc (integral_nonneg fun _ => by positivity)), ENNReal.ofReal_mul hc]
  have hmon : ∀ {E : Type} [NormedAddCommGroup E] (U : Ω → E),
      Monotone fun r => ∫⁻ ω in S r, ‖U ω‖ₑ ^ 2 ∂P :=
    fun U r s hrs => lintegral_mono_set (hmono hrs)
  rw [hsup, hsup (fun ω => ‖A ω‖ₑ ^ 2), hsup (fun ω => ‖H ω‖ₑ ^ 2), ENNReal.mul_iSup,
    ENNReal.iSup_add_iSup_of_monotone (hmon A) fun r s hrs => mul_le_mul_right (hmon H hrs) _]
  exact iSup_congr hr

end OneStep

section MeanSq

variable {E : Type*} [NormedAddCommGroup E]

/-- Second moments of almost surely equal random variables agree. -/
lemma meanSq_congr_ae {U V : Ω → E} (h : U =ᵐ[P] V) : meanSq P U = meanSq P V :=
  lintegral_congr_ae (h.mono fun ω hω => by simp [hω])

lemma enorm_sq_eq_ofReal (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma enorm_add_sq_le (u v : E) : ‖u + v‖ₑ ^ 2 ≤ 2 * ‖u‖ₑ ^ 2 + 2 * ‖v‖ₑ ^ 2 := by
  have h : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_add_le u v, norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]
  simp only [enorm_sq_eq_ofReal]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `𝔼|U + V|² ≤ 2 𝔼|U|² + 2 𝔼|V|²`. -/
lemma meanSq_add_le {U V : Ω → E} (hU : AEStronglyMeasurable U P) :
    meanSq P (fun ω => U ω + V ω) ≤ 2 * meanSq P U + 2 * meanSq P V := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_left' ((hU.enorm.pow_const 2).const_mul 2)]
  exact lintegral_mono fun ω => enorm_add_sq_le _ _

/-- `𝔼|U - V|² ≤ 2 𝔼|U|² + 2 𝔼|V|²`. -/
lemma meanSq_sub_le {U V : Ω → E} (hU : AEStronglyMeasurable U P) :
    meanSq P (fun ω => U ω - V ω) ≤ 2 * meanSq P U + 2 * meanSq P V := by
  have h := meanSq_add_le (P := P) (V := fun ω => -V ω) hU
  simp only [← sub_eq_add_neg] at h
  refine h.trans_eq ?_
  simp [meanSq]

/-- `𝔼|c U|² = c² 𝔼|U|²`. -/
lemma meanSq_smul [NormedSpace ℝ E] (c : ℝ) (U : Ω → E) :
    meanSq P (fun ω => c • U ω) = ENNReal.ofReal (c ^ 2) * meanSq P U := by
  unfold meanSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [enorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    sq_abs]

/-- The Cauchy–Schwarz bound for a finite sum: `𝔼|∑_{j ∈ s} V_j|² ≤ #s ∑_{j ∈ s} 𝔼|V_j|²`. -/
lemma meanSq_sum_le {ι : Type*} (s : Finset ι) {V : ι → Ω → E}
    (hV : ∀ j ∈ s, AEStronglyMeasurable (V j) P) :
    meanSq P (fun ω => ∑ j ∈ s, V j ω) ≤ s.card * ∑ j ∈ s, meanSq P (V j) := by
  unfold meanSq
  rw [← lintegral_finsetSum' _ fun j hj => (hV j hj).enorm.pow_const 2,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω => ?_
  have hreal : ‖∑ j ∈ s, V j ω‖ ^ 2 ≤ s.card * ∑ j ∈ s, ‖V j ω‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => ‖V j ω‖))
  simp only [enorm_sq_eq_ofReal]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]

/-- The second moment is the square of the `L²` seminorm. -/
lemma meanSq_eq_eLpNorm_sq (U : Ω → E) : meanSq P U = eLpNorm U 2 P ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, rpow_half_sq]
  unfold meanSq
  congr 1 with ω
  exact (ENNReal.rpow_natCast _ 2).symm

end MeanSq

section Grid

variable {𝓕 : Filtration ℝ m0} {T : ℝ} {N d : ℕ}

lemma stepSize_nonneg (hT : 0 ≤ T) (N : ℕ) : 0 ≤ stepSize T N :=
  div_nonneg hT (Nat.cast_nonneg _)

lemma gridTime_mono (hT : 0 ≤ T) (N : ℕ) : Monotone (gridTime T N) := fun _ _ h =>
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (stepSize_nonneg hT N)

/-- The grid σ-algebras increase. -/
lemma filtration_gridTime_mono (hT : 0 ≤ T) {j k : ℕ} (h : j ≤ k) :
    𝓕 (gridTime T N j) ≤ 𝓕 (gridTime T N k) :=
  𝓕.mono (gridTime_mono hT N h)

/-- The grid times of `π_N` lie in `[0, T]`. -/
lemma gridTime_mem_Icc (hT : 0 ≤ T) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    gridTime T N k ∈ Set.Icc 0 T := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (stepSize_nonneg hT N), ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold gridTime stepSize
  rw [mul_div_assoc', div_le_iff₀ hN', mul_comm T]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT

/-- The increments of a driving martingale have conditional mean zero. -/
lemma IsDrivingMartingale.condExp_increment [IsFiniteMeasure P] {W : Fin (N + 1) → Ω → Vec d}
    (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N) :
    P[increment W i | 𝓕 (gridTime T N i)] =ᵐ[P] 0 := by
  have h0 := hW.martingale.condExp_succ i
  have h1 : P[W i.castSucc | 𝓕 (gridTime T N i)] = W i.castSucc :=
    condExp_of_stronglyMeasurable (𝓕.le _) (hW.martingale.adapted i.castSucc)
      (hW.martingale.integrable _)
  have hsub := condExp_sub (m := 𝓕 (gridTime T N i)) (hW.martingale.integrable i.succ)
    (hW.martingale.integrable i.castSucc)
  have he : increment W i = W i.succ - W i.castSucc := rfl
  rw [he]
  filter_upwards [hsub, h0] with ω h2 h3
  rw [h2, Pi.sub_apply, h1, h3, Pi.zero_apply, sub_self]

/-- The increments of a driving martingale are square integrable. -/
lemma IsDrivingMartingale.memLp_increment {W : Fin (N + 1) → Ω → Vec d}
    (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N) : MemLp (increment W i) 2 P :=
  (hW.adaptedL2 i.succ).2.sub (hW.adaptedL2 i.castSucc).2

/-- The increment `ΔW_i` is measurable for `𝓕_{t_{i+1}}`. -/
lemma IsDrivingMartingale.stronglyMeasurable_increment (hT : 0 ≤ T)
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N) :
    StronglyMeasurable[𝓕 (gridTime T N (i + 1))] (increment W i) :=
  (hW.adaptedL2 i.succ).1.sub
    ((hW.adaptedL2 i.castSucc).1.mono (filtration_gridTime_mono hT (Nat.le_succ i)))

/-- **The discrete Itô isometry.** For `H_j ∈ ℝ^{k×d}` measurable for `𝓕_{t_j}`,
`𝔼|∑_{j ≤ i} H_j ΔW_j|² = τ_N ∑_{j ≤ i} 𝔼|H_j|²` in `[0, ∞]`. -/
theorem lintegral_norm_sum_mulVec_increment_sq [IsFiniteMeasure P] (hT : 0 ≤ T) {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W)
    {H : Fin N → Ω → Mat k d} (hH : ∀ j : Fin N, StronglyMeasurable[𝓕 (gridTime T N j)] (H j))
    (i : Fin N) :
    ∫⁻ ω, ‖∑ j ∈ Finset.Iic i, Mat.mulVec (H j ω) (increment W j ω)‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (stepSize T N) * ∑ j ∈ Finset.Iic i, ∫⁻ ω, ‖H j ω‖ₑ ^ 2 ∂P := by
  set s : ℕ → Finset (Fin N) := fun k => Finset.univ.filter fun j => (j : ℕ) < k
  have key : ∀ k, StronglyMeasurable[𝓕 (gridTime T N k)]
        (fun ω => ∑ j ∈ s k, Mat.mulVec (H j ω) (increment W j ω)) ∧
      ∫⁻ ω, ‖∑ j ∈ s k, Mat.mulVec (H j ω) (increment W j ω)‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (stepSize T N) * ∑ j ∈ s k, ∫⁻ ω, ‖H j ω‖ₑ ^ 2 ∂P := by
    intro k
    induction k with
    | zero =>
      have : s 0 = ∅ := by ext j; simp [s]
      simp only [this, Finset.sum_empty]
      exact ⟨stronglyMeasurable_const, by simp⟩
    | succ k ih =>
      by_cases hk : k < N
      · set j₀ : Fin N := ⟨k, hk⟩
        have hs : s (k + 1) = insert j₀ (s k) := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
            · exact Or.inr h
            · exact Or.inl (Fin.ext h)
          · rintro (h | h)
            · rw [h]; exact Nat.lt_succ_self k
            · exact Nat.lt_succ_of_lt h
        have hnot : j₀ ∉ s k := by simp [s, j₀]
        simp only [hs, Finset.sum_insert hnot]
        have hHj : StronglyMeasurable[𝓕 (gridTime T N k)] (H j₀) := hH j₀
        have hprod : StronglyMeasurable[𝓕 (gridTime T N (k + 1))]
            (fun ω => Mat.mulVec (H j₀ ω) (increment W j₀ ω)) :=
          continuous_mulVec.comp_stronglyMeasurable
            ((hHj.mono (filtration_gridTime_mono hT (Nat.le_succ k))).prodMk
              (hW.stronglyMeasurable_increment hT j₀))
        refine ⟨hprod.add (ih.1.mono (filtration_gridTime_mono hT (Nat.le_succ k))), ?_⟩
        have h1 := lintegral_norm_add_mulVec_sq (P := P) (𝓕.le _) ih.1 hHj
          (hW.memLp_increment j₀) (hW.condExp_increment j₀) (stepSize_nonneg hT N)
          (hW.condCov j₀)
        simp only [add_comm (Mat.mulVec _ _)]
        rw [h1, ih.2, mul_add, add_comm]
      · have hs : s (k + 1) = s k := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; have := j.2; omega
          · intro h; omega
        rw [hs]
        exact ⟨ih.1.mono (filtration_gridTime_mono hT (Nat.le_succ k)), ih.2⟩
  have hI : Finset.Iic i = s (i + 1) := by
    ext j
    simp only [Finset.mem_Iic, s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.le_iff_val_le_val]
    omega
  rw [hI]
  exact (key _).2

/-- The difference of two grid martingales is a grid martingale. -/
lemma IsGridMartingale.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V : Fin (N + 1) → Ω → E} (hU : IsGridMartingale P 𝓕 T N U)
    (hV : IsGridMartingale P 𝓕 T N V) :
    IsGridMartingale P 𝓕 T N fun i ω => U i ω - V i ω := by
  refine ⟨fun i => (hU.adapted i).sub (hV.adapted i), fun i => (hU.integrable i).sub
    (hV.integrable i), fun i => ?_⟩
  filter_upwards [condExp_sub (m := 𝓕 (gridTime T N i)) (hU.integrable i.succ)
    (hV.integrable i.succ), hU.condExp_succ i, hV.condExp_succ i] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h1
  change P[U i.succ - V i.succ | _] ω = _
  rw [h1, h2, h3]

/-- A grid martingale is the conditional expectation of its terminal value:
`𝔼[U_N | 𝓕_{t_i}] = U_i`. -/
lemma IsGridMartingale.condExp_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure P] (hT : 0 ≤ T) {U : Fin (N + 1) → Ω → E}
    (hU : IsGridMartingale P 𝓕 T N U) (i : Fin (N + 1)) :
    P[U (Fin.last N) | 𝓕 (gridTime T N i)] =ᵐ[P] U i := by
  suffices h : ∀ k (i : ℕ) (hi : i + k = N),
      P[U (Fin.last N) | 𝓕 (gridTime T N i)] =ᵐ[P] U ⟨i, by omega⟩ by
    exact h (N - i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    have : (⟨i, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp; omega)
    rw [this]
    rw [condExp_of_stronglyMeasurable (𝓕.le _) ?_ (hU.integrable _)]
    have h := hU.adapted (Fin.last N)
    have hi' : ((Fin.last N : Fin (N + 1)) : ℕ) = i := by simp; omega
    rwa [hi'] at h
  | succ k ih =>
    intro i hi
    have hi1 : i < N := by omega
    have h1 := ih (i + 1) (by omega)
    have h2 := hU.condExp_succ ⟨i, hi1⟩
    have htower := condExp_condExp_of_le (μ := P) (f := U (Fin.last N))
      (filtration_gridTime_mono (𝓕 := 𝓕) hT (Nat.le_succ i)) (𝓕.le (gridTime T N (i + 1)))
    refine htower.symm.trans ((condExp_congr_ae h1).trans ?_)
    exact h2

/-- The second moments of a square-integrable grid martingale increase up to the terminal
time: `𝔼|U_i|² ≤ 𝔼|U_N|²`. -/
lemma IsGridMartingale.meanSq_le_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure P] (hT : 0 ≤ T) {U : Fin (N + 1) → Ω → E}
    (hU : IsGridMartingale P 𝓕 T N U) (i : Fin (N + 1)) :
    meanSq P (U i) ≤ meanSq P (U (Fin.last N)) := by
  rw [← meanSq_congr_ae (hU.condExp_last hT i), meanSq_eq_eLpNorm_sq, meanSq_eq_eLpNorm_sq]
  gcongr
  exact eLpNorm_condExp_le_eLpNorm _ one_le_two

end Grid

end MVFBSDE
