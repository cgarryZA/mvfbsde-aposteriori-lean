/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.AprioriBound

/-!
# The one-step orthogonal decomposition of a square-integrable random vector

For a σ-algebra `m`, a square-integrable `w ∈ ℝ^d` with `𝔼[w | m] = 0` and
`𝔼[w w^* | m] = c I` (`c > 0`), every square-integrable `Y ∈ ℝ^k` decomposes as
`Y = 𝔼[Y | m] + H w + R` with `H = c⁻¹ 𝔼[Y w^* | m] ∈ L²(m; ℝ^{k×d})` and a square-integrable
remainder `R` with `𝔼[R | m] = 0` and `𝔼[R w^* | m] = 0`. On the grid (`m = 𝓕_{t_i}`,
`w = ΔW_i`, `c = τ_N`) this is the decomposition of a random variable into its conditional
expectation, a `Z`-part against `ΔW_i` and the increment of a martingale strongly orthogonal to
`W`.

* `MVFBSDE.zPart`, `MVFBSDE.orthPart`: `H` and `R`.
* `MVFBSDE.meanSq_zPart_le`: `c 𝔼|H|² ≤ 𝔼|Y|²`.
* `MVFBSDE.condExp_orthPart`, `MVFBSDE.condExp_outer_orthPart`: the two orthogonality relations.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

namespace Mat

variable {k l p : ℕ}

/-- The matrix product `(H, S) ↦ H S` of `ℝ^{k×l} × ℝ^{l×p}` as a continuous bilinear map. -/
def matMulL : Mat k l →L[ℝ] Mat l p →L[ℝ] Mat k p :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun H S => ofMatrix (toMatrix H * toMatrix S))
        (fun H₁ H₂ S => by
          ext ⟨i, j⟩; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib])
        (fun c H S => by ext ⟨i, j⟩; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc])
        (fun H S₁ S₂ => by
          ext ⟨i, j⟩; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib])
        (fun c H S => by ext ⟨i, j⟩; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]))

@[simp] lemma matMulL_apply (H : Mat k l) (S : Mat l p) :
    matMulL H S = ofMatrix (toMatrix H * toMatrix S) := rfl

/-- `(H w) v^* = H (w v^*)`. -/
lemma outer_mulVec (H : Mat k l) (w : Vec l) (v : Vec p) :
    outer (mulVec H w) v = matMulL H (outer w v) := by
  ext ⟨i, j⟩
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

/-- `H (c I) = c H`. -/
lemma matMulL_smul_identity (H : Mat k l) (c : ℝ) : matMulL H (c • identity l) = c • H := by
  ext ⟨i, j⟩
  simp [identity]

end Mat

section Decomposition

variable {m : MeasurableSpace Ω} {k d : ℕ}

/-- The `Z`-part `c⁻¹ 𝔼[Y w^* | m]` of `Y` against `w`. -/
def zPart (P : Measure Ω) (m : MeasurableSpace Ω) (c : ℝ) (Y : Ω → Vec k) (w : Ω → Vec d) :
    Ω → Mat k d :=
  c⁻¹ • P[fun ω => Mat.outer (Y ω) (w ω) | m]

/-- The orthogonal remainder `Y - 𝔼[Y | m] - H w` of `Y`, with `H` its `Z`-part. -/
def orthPart (P : Measure Ω) (m : MeasurableSpace Ω) (c : ℝ) (Y : Ω → Vec k) (w : Ω → Vec d) :
    Ω → Vec k :=
  fun ω => Y ω - P[Y | m] ω - Mat.mulVec (zPart P m c Y w ω) (w ω)

/-- The decomposition `Y = 𝔼[Y | m] + H w + R`, pointwise. -/
lemma eq_condExp_add_zPart_add_orthPart (c : ℝ) (Y : Ω → Vec k) (w : Ω → Vec d) (ω : Ω) :
    Y ω = P[Y | m] ω + Mat.mulVec (zPart P m c Y w ω) (w ω) + orthPart P m c Y w ω := by
  simp only [orthPart]; abel

lemma stronglyMeasurable_zPart (c : ℝ) (Y : Ω → Vec k) (w : Ω → Vec d) :
    StronglyMeasurable[m] (zPart P m c Y w) :=
  stronglyMeasurable_condExp.const_smul _

variable [IsFiniteMeasure P]

/-- **Bessel's inequality for the `Z`-part**: `c 𝔼|H|² ≤ 𝔼|Y|²` for `H = c⁻¹ 𝔼[Y w^* | m]`. -/
lemma meanSq_zPart_le (hm : m ≤ m0) {Y : Ω → Vec k} {w : Ω → Vec d} (hY : MemLp Y 2 P)
    (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ} (hc : 0 < c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    ENNReal.ofReal c * meanSq P (zPart P m c Y w) ≤ meanSq P Y := by
  set H := zPart P m c Y w with hHdef
  have hH : StronglyMeasurable[m] H := stronglyMeasurable_zPart c Y w
  have hYw : Integrable (fun ω => Mat.outer (Y ω) (w ω)) P := integrable_outer_of_memLp hY hw
  -- the entries of `c H` are the conditional expectations of `Y_a w_b`
  have hent : ∀ a b, P[fun ω => Y ω a * w ω b | m] =ᵐ[P] fun ω => c * H ω (a, b) := by
    intro a b
    have h := (EuclideanSpace.proj (a, b) : Mat k d →L[ℝ] ℝ).comp_condExp_comm (m := m) hYw
    filter_upwards [h] with ω h1
    simp only [Function.comp_def] at h1
    have e : (fun ω => (EuclideanSpace.proj (a, b) : Mat k d →L[ℝ] ℝ)
        (Mat.outer (Y ω) (w ω))) = fun ω => Y ω a * w ω b := rfl
    rw [e] at h1
    rw [← h1]
    simp [hHdef, zPart, hc.ne']
  set S : ℕ → Set Ω := fun r => {ω | ‖H ω‖ ≤ r} with hS
  have hSm : ∀ r : ℕ, MeasurableSet[m] (S r) := fun r =>
    measurableSet_le hH.norm.measurable measurable_const
  have hmono : Monotone S := fun r s hrs ω (hω : ‖H ω‖ ≤ r) =>
    show ‖H ω‖ ≤ (s : ℝ) from hω.trans (by exact_mod_cast hrs)
  have hunion : ⋃ r, S r = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ?_
    obtain ⟨r, hr⟩ := exists_nat_ge ‖H ω‖
    exact ⟨r, hr⟩
  -- the bound on each `S r`
  have hr : ∀ r : ℕ, ENNReal.ofReal c * ∫⁻ ω, ‖(S r).indicator H ω‖ₑ ^ 2 ∂P ≤ meanSq P Y := by
    intro r
    set H' := (S r).indicator H
    have hH' : StronglyMeasurable[m] H' := hH.indicator (hSm r)
    have hH'r : ∀ ω, ‖H' ω‖ ≤ r := fun ω => by
      by_cases hω : ω ∈ S r
      · rw [show H' ω = H ω from Set.indicator_of_mem hω _]; exact hω
      · simp [H', hω]
    have hent' : ∀ a b ω, ‖H' ω (a, b)‖ ≤ r := fun a b ω =>
      (PiLp.norm_apply_le _ (a, b)).trans (hH'r ω)
    have hhab : ∀ a b, StronglyMeasurable[m] (fun ω => H' ω (a, b)) := fun a b =>
      (EuclideanSpace.proj (a, b) : Mat k d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hH'
    have hmemH : MemLp H' 2 P :=
      MemLp.of_bound (hH'.mono hm).aestronglyMeasurable _ (ae_of_all _ hH'r)
    have hmemHw : MemLp (fun ω => Mat.mulVec (H' ω) (w ω)) 2 P := by
      refine (hw.const_smul (r : ℝ)).of_le
        (continuous_mulVec.comp_aestronglyMeasurable
          ((hH'.mono hm).aestronglyMeasurable.prodMk hw.1)) (ae_of_all _ fun ω => ?_)
      refine (norm_mulVec_le _ _).trans ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_right (hH'r ω) (norm_nonneg _)
    have hYa : ∀ a, MemLp (fun ω => Y ω a) 2 P := fun a =>
      (EuclideanSpace.proj a : Vec k →L[ℝ] ℝ).comp_memLp' hY
    have hwb : ∀ b, MemLp (fun ω => w ω b) 2 P := fun b =>
      (EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).comp_memLp' hw
    have hterm : ∀ a b, Integrable (fun ω => H' ω (a, b) * (Y ω a * w ω b)) P := fun a b =>
      ((hYa a).integrable_mul (hwb b)).bdd_mul ((hhab a b).mono hm).aestronglyMeasurable
        (ae_of_all _ (hent' a b))
    -- `∫ ⟨Y, H' w⟩ = c ∫ |H'|²`
    have hcross : ∫ ω, ∑ a, ∑ b, H' ω (a, b) * (Y ω a * w ω b) ∂P
        = c * ∫ ω, ‖H' ω‖ ^ 2 ∂P := by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b]
      simp_rw [integral_finsetSum _ fun b _ => hterm _ b]
      have hab : ∀ a b, ∫ ω, H' ω (a, b) * (Y ω a * w ω b) ∂P
          = c * ∫ ω, H' ω (a, b) ^ 2 ∂P := by
        intro a b
        rw [integral_mul_eq_integral_mul_condExp (g := fun ω => Y ω a * w ω b) hm (hhab a b)
          (hent' a b) ((hYa a).integrable_mul (hwb b)), ← integral_const_mul]
        refine integral_congr_ae ((hent a b).mono fun ω hω => ?_)
        simp only [hω, H']
        by_cases hωS : ω ∈ S r
        · simp [hωS]; ring
        · simp [hωS]
      simp_rw [hab, ← Finset.mul_sum]
      congr 1
      have h2 : ∀ a b, Integrable (fun ω => H' ω (a, b) ^ 2) P := fun a b => by
        simpa [sq] using
          (MemLp.of_bound ((hhab a b).mono hm).aestronglyMeasurable _
            (ae_of_all _ (hent' a b))).integrable_sq
      simp_rw [← integral_finsetSum _ fun b _ => h2 _ b]
      rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h2 a b]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [Mat.norm_sq_eq]
    -- `∫ |H' w|² = c ∫ |H'|²`
    have hiso : ∫ ω, ‖Mat.mulVec (H' ω) (w ω)‖ ^ 2 ∂P = c * ∫ ω, ‖H' ω‖ ^ 2 ∂P := by
      have h := integral_norm_add_mulVec_sq_of_bdd (P := P) hm (A := fun _ => (0 : Vec k))
        stronglyMeasurable_const hH' (r := r) (fun _ => by simp) hH'r hw hmean hcov
      simpa using h
    -- the expansion of `0 ≤ ∫ |Y - H' w|²`
    have hpt : ∀ ω, ‖Y ω - Mat.mulVec (H' ω) (w ω)‖ ^ 2 = ‖Y ω‖ ^ 2
        - 2 * ∑ a, ∑ b, H' ω (a, b) * (Y ω a * w ω b) + ‖Mat.mulVec (H' ω) (w ω)‖ ^ 2 := by
      intro ω
      have hi : ⟪Y ω, Mat.mulVec (H' ω) (w ω)⟫_ℝ = ∑ a, ∑ b, H' ω (a, b) * (Y ω a * w ω b) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Mat.mulVec_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [norm_sub_sq_real, hi]
    have hY2 := hY.norm.integrable_sq
    have hHw2 := hmemHw.norm.integrable_sq
    have hX2 : Integrable (fun ω => 2 * ∑ a, ∑ b, H' ω (a, b) * (Y ω a * w ω b)) P :=
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b).const_mul 2
    have h0 : 0 ≤ ∫ ω, ‖Y ω - Mat.mulVec (H' ω) (w ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ => by positivity
    have hA := integral_add (hY2.sub hX2) hHw2
    have hB := integral_sub hY2 hX2
    simp only [Pi.sub_apply] at hA hB
    rw [integral_congr_ae (ae_of_all _ hpt), hA, hB, integral_const_mul, hcross, hiso] at h0
    have hle : c * ∫ ω, ‖H' ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂P := by linarith
    have e1 := meanSq_eq_ofReal_integral (P := P) hmemH
    have e2 := meanSq_eq_ofReal_integral (P := P) hY
    unfold meanSq at e1
    rw [e1, e2, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal hle
  have hsup : ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂P = ⨆ r : ℕ, ∫⁻ ω, ‖(S r).indicator H ω‖ₑ ^ 2 ∂P := by
    have hmeas : ∀ r : ℕ, ∫⁻ ω, ‖(S r).indicator H ω‖ₑ ^ 2 ∂P = ∫⁻ ω in S r, ‖H ω‖ₑ ^ 2 ∂P := by
      intro r
      rw [← lintegral_indicator (hm _ (hSm r))]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ S r <;> simp [hω]
    simp_rw [hmeas]
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le, hunion, Measure.restrict_univ]
  unfold meanSq
  rw [hsup, ENNReal.mul_iSup]
  exact iSup_le hr

/-- The `Z`-part is square integrable. -/
lemma memLp_zPart (hm : m ≤ m0) {Y : Ω → Vec k} {w : Ω → Vec d} (hY : MemLp Y 2 P)
    (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ} (hc : 0 < c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    MemLp (zPart P m c Y w) 2 P := by
  refine memLp_of_meanSq_lt_top ((stronglyMeasurable_zPart c Y w).mono hm).aestronglyMeasurable ?_
  have h := meanSq_zPart_le hm hY hw hmean hc hcov
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hlt := h.trans_lt (meanSq_lt_top_of_memLp hY)
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  rw [hne, ENNReal.mul_top hc'] at hlt
  exact lt_irrefl _ hlt

/-- `H w` is square integrable for a square-integrable `H` measurable for `m`. -/
lemma memLp_mulVec_of_condCov (hm : m ≤ m0) {H : Ω → Mat k d} {w : Ω → Vec d}
    (hH : StronglyMeasurable[m] H) (hH2 : MemLp H 2 P) (hw : MemLp w 2 P)
    (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ} (hc : 0 ≤ c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    MemLp (fun ω => Mat.mulVec (H ω) (w ω)) 2 P := by
  have hmeas := continuous_mulVec.comp_aestronglyMeasurable
    ((hH.mono hm).aestronglyMeasurable.prodMk hw.1)
  have h := lintegral_norm_add_mulVec_sq (P := P) hm (A := fun _ => (0 : Vec k))
    stronglyMeasurable_const hH hw hmean hc hcov
  simp only [zero_add, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_const, zero_mul] at h
  refine memLp_of_meanSq_lt_top hmeas ?_
  unfold meanSq
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (meanSq_lt_top_of_memLp hH2)

/-- The remainder is square integrable. -/
lemma memLp_orthPart (hm : m ≤ m0) {Y : Ω → Vec k} {w : Ω → Vec d} (hY : MemLp Y 2 P)
    (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ} (hc : 0 < c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    MemLp (orthPart P m c Y w) 2 P :=
  (hY.sub (hY.condExp (m := m) one_le_two)).sub
    (memLp_mulVec_of_condCov hm (stronglyMeasurable_zPart c Y w)
      (memLp_zPart hm hY hw hmean hc hcov) hw hmean hc.le hcov)

omit [IsFiniteMeasure P] in
/-- The remainder is measurable for any σ-algebra `m' ≥ m` for which `Y` and `w` are. -/
lemma stronglyMeasurable_orthPart {m' : MeasurableSpace Ω} (hmm' : m ≤ m') {Y : Ω → Vec k}
    {w : Ω → Vec d} (hY : StronglyMeasurable[m'] Y) (hw : StronglyMeasurable[m'] w) (c : ℝ) :
    StronglyMeasurable[m'] (orthPart P m c Y w) :=
  (hY.sub (stronglyMeasurable_condExp.mono hmm')).sub
    (continuous_mulVec.comp_stronglyMeasurable
      (((stronglyMeasurable_zPart c Y w).mono hmm').prodMk hw))

/-- The remainder has conditional mean zero: `𝔼[R | m] = 0`. -/
lemma condExp_orthPart (hm : m ≤ m0) {Y : Ω → Vec k} {w : Ω → Vec d} (hY : MemLp Y 2 P)
    (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ} (hc : 0 < c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    P[orthPart P m c Y w | m] =ᵐ[P] 0 := by
  have hH := stronglyMeasurable_zPart (P := P) (m := m) c Y w
  have hHw := memLp_mulVec_of_condCov hm hH (memLp_zPart hm hY hw hmean hc hcov) hw hmean
    hc.le hcov
  have hYi := hY.integrable one_le_two
  have hEi : Integrable (P[Y | m]) P := integrable_condExp
  have h1 : P[P[Y | m] | m] = P[Y | m] :=
    condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hEi
  have h2 := condExp_bilin_of_stronglyMeasurable_left (m := m) Mat.mulVecL
    (f := zPart P m c Y w) (g := w) hH (by simpa using hHw.integrable one_le_two)
    (hw.integrable one_le_two)
  simp only [Mat.mulVecL_apply] at h2
  have he : orthPart P m c Y w
      = Y - P[Y | m] - fun ω => Mat.mulVec (zPart P m c Y w ω) (w ω) := rfl
  rw [he]
  filter_upwards [condExp_sub (hYi.sub hEi) (hHw.integrable one_le_two) m,
    condExp_sub hYi hEi m, h2, hmean] with ω e1 e2 e3 e4
  simp only [Pi.sub_apply] at e1 e2 ⊢
  rw [e1, e2, h1, e3, e4]
  ext a; simp

/-- The remainder is orthogonal to `w`: `𝔼[R w^* | m] = 0`. -/
lemma condExp_outer_orthPart (hm : m ≤ m0) {Y : Ω → Vec k} {w : Ω → Vec d} (hY : MemLp Y 2 P)
    (hw : MemLp w 2 P) (hmean : P[w | m] =ᵐ[P] 0) {c : ℝ} (hc : 0 < c)
    (hcov : P[fun ω => Mat.outer (w ω) (w ω) | m] =ᵐ[P] fun _ => c • Mat.identity d) :
    P[fun ω => Mat.outer (orthPart P m c Y w ω) (w ω) | m] =ᵐ[P] 0 := by
  set H := zPart P m c Y w
  have hH : StronglyMeasurable[m] H := stronglyMeasurable_zPart c Y w
  have hH2 : MemLp H 2 P := memLp_zPart hm hY hw hmean hc hcov
  have hHw := memLp_mulVec_of_condCov hm hH hH2 hw hmean hc.le hcov
  have hE2 : MemLp (P[Y | m]) 2 P := hY.condExp one_le_two
  set F1 : Ω → Mat k d := fun ω => Mat.outer (Y ω) (w ω)
  set F2 : Ω → Mat k d := fun ω => Mat.outer (P[Y | m] ω) (w ω)
  set F3 : Ω → Mat k d := fun ω => Mat.outer (Mat.mulVec (H ω) (w ω)) (w ω)
  have i1 : Integrable F1 P := integrable_outer_of_memLp hY hw
  have i2 : Integrable F2 P := integrable_outer_of_memLp hE2 hw
  have i3 : Integrable F3 P := integrable_outer_of_memLp hHw hw
  have iww : Integrable (fun ω => Mat.outer (w ω) (w ω)) P := integrable_outer_of_memLp hw hw
  have hdec : (fun ω => Mat.outer (orthPart P m c Y w ω) (w ω)) = F1 - F2 - F3 := by
    funext ω; ext ⟨a, b⟩; simp [F1, F2, F3, orthPart, H, sub_mul]
  have c1 : P[F1 | m] = c • H := by
    simp only [H, zPart, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, F1]
  have c2 : P[F2 | m] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_stronglyMeasurable_left (m := m) Mat.outerL
      (f := P[Y | m]) (g := w) stronglyMeasurable_condExp (by simpa using i2)
      (hw.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, hmean] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  have c3 : P[F3 | m] =ᵐ[P] c • H := by
    have hF3 : F3 = fun ω => Mat.matMulL (H ω) (Mat.outer (w ω) (w ω)) := by
      funext ω; exact Mat.outer_mulVec _ _ _
    have h := condExp_bilin_of_stronglyMeasurable_left (m := m) Mat.matMulL
      (f := H) (g := fun ω => Mat.outer (w ω) (w ω)) hH (by rw [← hF3]; exact i3) iww
    rw [hF3]
    filter_upwards [h, hcov] with ω h1 h2
    rw [h1, h2, Mat.matMulL_smul_identity]
    rfl
  rw [hdec]
  filter_upwards [condExp_sub (i1.sub i2) i3 m, condExp_sub i1 i2 m, c2, c3] with ω e1 e2 h2 h3
  simp only [Pi.sub_apply] at e1 e2 ⊢
  rw [e1, e2, c1, h2, h3]
  simp

end Decomposition

end MVFBSDE
