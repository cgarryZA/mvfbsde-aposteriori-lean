/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PartitionLambda
import MVFBSDE.PartitionEfficiency
import MVFBSDE.StabilityTools

/-!
# One step of the stability argument on a partition

The one-step identities of the proofs of Proposition 2.1 and Lemma A.2 on a partition
`0 = t_0 < ⋯ < t_N = T`, with the step `Δ_i = t_{i+1} - t_i` in place of `τ_N`: the
conditional orthogonality of martingale increments, the duality identity
`𝔼⟨p + K ΔW_i, q + z ΔW_i + μ⟩ = 𝔼⟨p, q⟩ + Δ_i 𝔼⟨K, z⟩`, the orthogonal decompositions of
`𝔼|A + H ΔW_i|²` and `𝔼|A + H ΔW_i + μ|²`, and the bound of one step of `𝔼⟨G δX, δY⟩`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ}
  {N n m d : ℕ} {π : Partition T N}

/-- The increments of a grid martingale have conditional mean zero. -/
lemma IsGridMartingaleOn.condExp_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure P] {U : Fin (N + 1) → Ω → E}
    (hU : IsGridMartingaleOn P 𝓕 π U) (i : Fin N) :
    P[increment U i | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0 := by
  have h0 := hU.condExp_succ i
  have h1 : P[U i.castSucc | 𝓕 (π.t i.castSucc)] = U i.castSucc :=
    condExp_of_stronglyMeasurable (𝓕.le _) (hU.adapted i.castSucc) (hU.integrable _)
  have hsub := condExp_sub (m := 𝓕 (π.t i.castSucc)) (hU.integrable i.succ)
    (hU.integrable i.castSucc)
  have he : increment U i = U i.succ - U i.castSucc := rfl
  rw [he]
  filter_upwards [hsub, h0] with ω h2 h3
  rw [h2, Pi.sub_apply, h1, h3, Pi.zero_apply, sub_self]

/-- For a square-integrable martingale `M` strongly orthogonal to the driving martingale `W`,
`𝔼_i[ΔM_i ΔW_i^*] = 0`. -/
lemma condExp_outer_increment_eq_zero_on [IsFiniteMeasure P] {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W)
    {M : Fin (N + 1) → Ω → Vec k} (hML2 : GridAdaptedL2On P 𝓕 π M)
    (hM : IsGridMartingaleOn P 𝓕 π M) (hMW : StronglyOrthogonalOn P 𝓕 π M W) (i : Fin N) :
    P[fun ω => Mat.outer (increment M i ω) (increment W i ω) | 𝓕 (π.t i.castSucc)]
      =ᵐ[P] 0 := by
  set m := 𝓕 (π.t i.castSucc)
  have hm : m ≤ m0 := 𝓕.le _
  have hM' := (hML2 i.succ).2
  have hM0 := (hML2 i.castSucc).2
  have hW' := (hW.adaptedL2 i.succ).2
  have hW0 := (hW.adaptedL2 i.castSucc).2
  have hdM : MemLp (increment M i) 2 P := hM'.sub hM0
  have hdW : MemLp (increment W i) 2 P := hW'.sub hW0
  -- the four pieces
  set F1 : Ω → Mat k d := fun ω => Mat.outer (M i.succ ω) (W i.succ ω)
  set F2 : Ω → Mat k d := fun ω => Mat.outer (M i.castSucc ω) (W i.castSucc ω)
  set F3 : Ω → Mat k d := fun ω => Mat.outer (increment M i ω) (W i.castSucc ω)
  set F4 : Ω → Mat k d := fun ω => Mat.outer (M i.castSucc ω) (increment W i ω)
  have i1 : Integrable F1 P := integrable_outer_of_memLp hM' hW'
  have i2 : Integrable F2 P := integrable_outer_of_memLp hM0 hW0
  have i3 : Integrable F3 P := integrable_outer_of_memLp hdM hW0
  have i4 : Integrable F4 P := integrable_outer_of_memLp hM0 hdW
  have hdec : (fun ω => Mat.outer (increment M i ω) (increment W i ω)) = F1 - F2 - F3 - F4 := by
    funext ω; ext ⟨a, b⟩; simp [F1, F2, F3, F4]; ring
  have c1 : P[F1 | m] =ᵐ[P] F2 := hMW.condExp_succ i
  have c2 : P[F2 | m] = F2 := condExp_of_stronglyMeasurable hm (hMW.adapted i.castSucc) i2
  have c3 : P[F3 | m] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_aestronglyMeasurable_right (m := m) Mat.outerL
      (f := increment M i) (g := W i.castSucc)
      (hW.adaptedL2 i.castSucc).1.aestronglyMeasurable (by simp only [Mat.outerL_apply]; exact i3)
      (hdM.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, hM.condExp_increment i] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  have c4 : P[F4 | m] =ᵐ[P] 0 := by
    have h := condExp_bilin_of_aestronglyMeasurable_left (m := m) Mat.outerL
      (f := M i.castSucc) (g := increment W i)
      (hML2 i.castSucc).1.aestronglyMeasurable (by simp only [Mat.outerL_apply]; exact i4)
      (hdW.integrable one_le_two)
    simp only [Mat.outerL_apply] at h
    filter_upwards [h, hW.condExp_increment i] with ω h1 h2
    rw [h1, h2]; ext ⟨a, b⟩; simp
  rw [hdec]
  filter_upwards [condExp_sub ((i1.sub i2).sub i3) i4 m, condExp_sub (i1.sub i2) i3 m,
    condExp_sub i1 i2 m, c1, c3, c4] with ω e1 e2 e3 h1 h3 h4
  simp only [Pi.sub_apply] at e1 e2 e3 ⊢
  rw [e1, e2, e3, h1, c2, h3, h4]
  simp

/-- `H ΔW_i` is square integrable for a square-integrable `H` measurable for `𝓕_{t_i}`. -/
lemma memLp_mulVec_increment_on [IsFiniteMeasure P] {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    {H : Ω → Mat k d} (hH : StronglyMeasurable[𝓕 (π.t i.castSucc)] H) (hH2 : MemLp H 2 P) :
    MemLp (fun ω => Mat.mulVec (H ω) (increment W i ω)) 2 P := by
  have hw := hW.memLp_increment i
  have hm := continuous_mulVec.comp_aestronglyMeasurable
    ((hH.mono (𝓕.le _)).aestronglyMeasurable.prodMk hw.1)
  have h := lintegral_norm_add_mulVec_sq (P := P) (𝓕.le _) (A := fun _ => (0 : Vec k))
    stronglyMeasurable_const hH hw (hW.condExp_increment i) ((π.step_pos i).le) (hW.condCov i)
  simp only [zero_add, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_const, zero_mul] at h
  refine memLp_of_meanSq_lt_top hm ?_
  unfold meanSq
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (meanSq_lt_top_of_memLp hH2)

/-- **One step of the duality argument.** For `p, q ∈ ℝ^k` and `K, z ∈ ℝ^{k×d}` in
`L²(𝓕_{t_i})` and a square-integrable `μ` with `𝔼_i[μ] = 0` and `𝔼_i[μ ΔW_i^*] = 0`,
`𝔼⟨p + K ΔW_i, q + z ΔW_i + μ⟩ = 𝔼⟨p, q⟩ + Δ_i 𝔼⟨K, z⟩`. -/
lemma integral_inner_step_on [IsFiniteMeasure P] {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    {p q : Ω → Vec k} {K z : Ω → Mat k d} {μ : Ω → Vec k}
    (hp : MemL2At P (𝓕 (π.t i.castSucc)) p) (hq : MemL2At P (𝓕 (π.t i.castSucc)) q)
    (hK : MemL2At P (𝓕 (π.t i.castSucc)) K) (hz : MemL2At P (𝓕 (π.t i.castSucc)) z)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0) :
    ∫ ω, ⟪p ω + Mat.mulVec (K ω) (increment W i ω),
        q ω + Mat.mulVec (z ω) (increment W i ω) + μ ω⟫_ℝ ∂P
      = ∫ ω, ⟪p ω, q ω⟫_ℝ ∂P + π.step i * ∫ ω, ⟪K ω, z ω⟫_ℝ ∂P := by
  set m := 𝓕 (π.t i.castSucc)
  set w := increment W i
  set τ := π.step i
  have hm : m ≤ m0 := 𝓕.le _
  have hw := hW.memLp_increment i
  have hKw : MemLp (fun ω => Mat.mulVec (K ω) (w ω)) 2 P :=
    memLp_mulVec_increment_on hW i hK.1 hK.2
  have hzw : MemLp (fun ω => Mat.mulVec (z ω) (w ω)) 2 P :=
    memLp_mulVec_increment_on hW i hz.1 hz.2
  set zp : Ω → Vec d := fun ω => Mat.mulVec (Mat.ofMatrix (Mat.toMatrix (z ω)).transpose) (p ω)
  set Kq : Ω → Vec d := fun ω => Mat.mulVec (Mat.ofMatrix (Mat.toMatrix (K ω)).transpose) (q ω)
  set R : Ω → Mat d d := fun ω => Mat.leftMul (Mat.toMatrix (K ω)).transpose (z ω)
  set Q : Ω → Mat d d := fun ω => Mat.outer (w ω) (w ω) - τ • Mat.identity d
  have hzp : StronglyMeasurable[m] zp :=
    continuous_mulVec.comp_stronglyMeasurable
      ((Mat.continuous_transpose.comp_stronglyMeasurable hz.1).prodMk hp.1)
  have hKq : StronglyMeasurable[m] Kq :=
    continuous_mulVec.comp_stronglyMeasurable
      ((Mat.continuous_transpose.comp_stronglyMeasurable hK.1).prodMk hq.1)
  have hR : StronglyMeasurable[m] R :=
    Mat.continuous_leftMul_transpose.comp_stronglyMeasurable (hK.1.prodMk hz.1)
  have hwi : Integrable w P := hw.integrable one_le_two
  have hQi : Integrable Q P :=
    (integrable_outer_of_memLp hw hw).sub (integrable_const _)
  have hQ0 : P[Q | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (m := m) (integrable_outer_of_memLp hw hw)
      (integrable_const (τ • Mat.identity d)), hW.condCov i] with ω h1 h2
    change P[(fun ω => Mat.outer (w ω) (w ω)) - fun _ => τ • Mat.identity d | m] ω = 0
    rw [h1, Pi.sub_apply, h2, condExp_const hm]
    simp [τ]
  -- the pointwise expansion
  have hexp : ∀ ω, ⟪p ω + Mat.mulVec (K ω) (w ω), q ω + Mat.mulVec (z ω) (w ω) + μ ω⟫_ℝ
      = ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ + ⟪p ω, μ ω⟫_ℝ + ⟪Kq ω, w ω⟫_ℝ
        + ⟪R ω, Q ω⟫_ℝ + ⟪K ω, Mat.outer (μ ω) (w ω)⟫_ℝ := by
    intro ω
    have e1 : ⟪p ω, Mat.mulVec (z ω) (w ω)⟫_ℝ = ⟪zp ω, w ω⟫_ℝ :=
      Mat.inner_mulVec_right (p ω) (z ω) (w ω)
    have e2 : ⟪q ω, Mat.mulVec (K ω) (w ω)⟫_ℝ = ⟪Kq ω, w ω⟫_ℝ :=
      Mat.inner_mulVec_right (q ω) (K ω) (w ω)
    have e3 : ⟪Mat.mulVec (K ω) (w ω), Mat.mulVec (z ω) (w ω)⟫_ℝ
        = ⟪R ω, Mat.outer (w ω) (w ω)⟫_ℝ := Mat.inner_mulVec_mulVec (K ω) (z ω) (w ω)
    have e4 : ⟪K ω, z ω⟫_ℝ = ⟪R ω, Mat.identity d⟫_ℝ := Mat.inner_eq_inner_identity (K ω) (z ω)
    have e5 := Mat.inner_mulVec_left_eq_inner_outer (K ω) (μ ω) (w ω)
    simp only [Q, inner_sub_right, inner_smul_right, inner_add_left, inner_add_right]
    rw [real_inner_comm (q ω) (Mat.mulVec (K ω) (w ω))]
    rw [e1, e2, e3, e5, ← e4]
    ring
  -- integrability of each term
  have i0 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ) P := integrable_inner_of_memLp hp.2 hq.2
  have iKz : Integrable (fun ω => ⟪K ω, z ω⟫_ℝ) P := integrable_inner_of_memLp hK.2 hz.2
  have i1 : Integrable (fun ω => ⟪zp ω, w ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hp.2 hzw).congr
      (ae_of_all _ fun ω => Mat.inner_mulVec_right (p ω) (z ω) (w ω))
  have i2 : Integrable (fun ω => ⟪p ω, μ ω⟫_ℝ) P := integrable_inner_of_memLp hp.2 hμ
  have i3 : Integrable (fun ω => ⟪Kq ω, w ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hq.2 hKw).congr
      (ae_of_all _ fun ω => Mat.inner_mulVec_right (q ω) (K ω) (w ω))
  have i4 : Integrable (fun ω => ⟪R ω, Q ω⟫_ℝ) P :=
    ((integrable_inner_of_memLp hKw hzw).sub (iKz.const_mul τ)).congr
      (ae_of_all _ fun ω => by
        simp only [Q, inner_sub_right, inner_smul_right, Pi.sub_apply]
        rw [Mat.inner_mulVec_mulVec, ← Mat.inner_eq_inner_identity])
  have i5 : Integrable (fun ω => ⟪K ω, Mat.outer (μ ω) (w ω)⟫_ℝ) P :=
    (integrable_inner_of_memLp hKw hμ).congr
      (ae_of_all _ fun ω => Mat.inner_mulVec_left_eq_inner_outer (K ω) (μ ω) (w ω))
  -- the terms of mean zero
  have z1 : ∫ ω, ⟪zp ω, w ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hzp.aestronglyMeasurable hwi
      (hW.condExp_increment i) i1
  have z2 : ∫ ω, ⟪p ω, μ ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hp.1.aestronglyMeasurable
      (hμ.integrable one_le_two) hμ0 i2
  have z3 : ∫ ω, ⟪Kq ω, w ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hKq.aestronglyMeasurable hwi
      (hW.condExp_increment i) i3
  have z4 : ∫ ω, ⟪R ω, Q ω⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hR.aestronglyMeasurable hQi hQ0 i4
  have z5 : ∫ ω, ⟪K ω, Mat.outer (μ ω) (w ω)⟫_ℝ ∂P = 0 :=
    integral_inner_eq_zero_of_condExp hm hK.1.aestronglyMeasurable
      (integrable_outer_of_memLp hμ hw) hμW i5
  have j1 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ) P := i0.add (iKz.const_mul τ)
  have j2 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ) P := j1.add i1
  have j3 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ
      + ⟪p ω, μ ω⟫_ℝ) P := j2.add i2
  have j4 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ
      + ⟪p ω, μ ω⟫_ℝ + ⟪Kq ω, w ω⟫_ℝ) P := j3.add i3
  have j5 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, z ω⟫_ℝ + ⟪zp ω, w ω⟫_ℝ
      + ⟪p ω, μ ω⟫_ℝ + ⟪Kq ω, w ω⟫_ℝ + ⟪R ω, Q ω⟫_ℝ) P := j4.add i4
  simp_rw [hexp]
  rw [integral_add j5 i5, integral_add j4 i4, integral_add j3 i3, integral_add j2 i2,
    integral_add j1 i1, integral_add i0 (iKz.const_mul τ), integral_const_mul, z1, z2, z3, z4,
    z5]
  ring

/-- **The one-step orthogonal decomposition** with real integrals: for `A ∈ L²(𝓕_{t_i})` and
`H ∈ L²(𝓕_{t_i})`, `𝔼|A + H ΔW_i|² = 𝔼|A|² + Δ_i 𝔼|H|²`. -/
lemma integral_norm_add_mulVec_sq_on [IsFiniteMeasure P] {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    {A : Ω → Vec k} {H : Ω → Mat k d} (hA : MemL2At P (𝓕 (π.t i.castSucc)) A)
    (hH : MemL2At P (𝓕 (π.t i.castSucc)) H) :
    ∫ ω, ‖A ω + Mat.mulVec (H ω) (increment W i ω)‖ ^ 2 ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + π.step i * ∫ ω, ‖H ω‖ ^ 2 ∂P := by
  have h := lintegral_norm_add_mulVec_sq (P := P) (𝓕.le _) hA.1 hH.1 (hW.memLp_increment i)
    (hW.condExp_increment i) ((π.step_pos i).le) (hW.condCov i)
  have hHw := memLp_mulVec_increment_on hW i hH.1 hH.2
  have h' : meanSq P (fun ω => A ω + Mat.mulVec (H ω) (increment W i ω))
      = meanSq P A + ENNReal.ofReal (π.step i) * meanSq P H := h
  rw [meanSq_eq_ofReal_integral (X := fun ω => A ω + Mat.mulVec (H ω) (increment W i ω))
      (hA.2.add hHw), meanSq_eq_ofReal_integral hA.2,
    meanSq_eq_ofReal_integral hH.2, ← ENNReal.ofReal_mul ((π.step_pos i).le),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
      (mul_nonneg ((π.step_pos i).le) (integral_nonneg fun _ => by positivity))] at h'
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity)
    (add_nonneg (integral_nonneg fun _ => by positivity)
      (mul_nonneg ((π.step_pos i).le) (integral_nonneg fun _ => by positivity)))).1 h'

/-- **The one-step orthogonal decomposition with an orthogonal martingale increment**: for
`A, H ∈ L²(𝓕_{t_i})` and a square-integrable `μ` with `𝔼_i[μ] = 0` and `𝔼_i[μ ΔW_i^*] = 0`,
`𝔼|A + H ΔW_i + μ|² = 𝔼|A|² + Δ_i 𝔼|H|² + 𝔼|μ|²`. -/
lemma integral_norm_add_mulVec_add_sq_on [IsFiniteMeasure P] {k : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    {A : Ω → Vec k} {H : Ω → Mat k d} {μ : Ω → Vec k}
    (hA : MemL2At P (𝓕 (π.t i.castSucc)) A) (hH : MemL2At P (𝓕 (π.t i.castSucc)) H)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0) :
    ∫ ω, ‖A ω + Mat.mulVec (H ω) (increment W i ω) + μ ω‖ ^ 2 ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + π.step i * ∫ ω, ‖H ω‖ ^ 2 ∂P + ∫ ω, ‖μ ω‖ ^ 2 ∂P := by
  set V : Ω → Vec k := fun ω => A ω + Mat.mulVec (H ω) (increment W i ω)
  have hHw := memLp_mulVec_increment_on hW i hH.1 hH.2
  have hV : MemLp V 2 P := hA.2.add hHw
  have h1 := integral_inner_step_on hW i hA hA hH hH hμ hμ0 hμW
  have h0 : MemL2At P (𝓕 (π.t i.castSucc)) (fun _ => (0 : Vec k)) :=
    ⟨stronglyMeasurable_const, MemLp.zero'⟩
  have h0' : MemL2At P (𝓕 (π.t i.castSucc)) (fun _ => (0 : Mat k d)) :=
    ⟨stronglyMeasurable_const, MemLp.zero'⟩
  have h2 := integral_inner_step_on hW i hA h0 hH h0' hμ hμ0 hμW
  simp only [Mat.mulVec_zero_left, zero_add, inner_zero_right, integral_zero, mul_zero,
    add_zero] at h2
  have e : ∀ ω, ‖V ω + μ ω‖ ^ 2 = ⟪V ω, V ω + μ ω⟫_ℝ + ⟪V ω, μ ω⟫_ℝ + ‖μ ω‖ ^ 2 := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_comm (μ ω) (V ω)]
    ring
  have i1 : Integrable (fun ω => ⟪V ω, V ω + μ ω⟫_ℝ) P := integrable_inner_of_memLp hV (hV.add hμ)
  have i2 : Integrable (fun ω => ⟪V ω, μ ω⟫_ℝ) P := integrable_inner_of_memLp hV hμ
  have i3 := hμ.norm.integrable_sq
  change ∫ ω, ‖V ω + μ ω‖ ^ 2 ∂P = _
  have e1 := integral_add (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [integral_congr_ae (ae_of_all _ e), e1, e2]
  have h1' : ∫ ω, ⟪V ω, V ω + μ ω⟫_ℝ ∂P
      = ∫ ω, ‖A ω‖ ^ 2 ∂P + π.step i * ∫ ω, ‖H ω‖ ^ 2 ∂P := by
    rw [show (fun ω => ⟪V ω, V ω + μ ω⟫_ℝ) = fun ω => ⟪A ω + Mat.mulVec (H ω)
        (increment W i ω), A ω + Mat.mulVec (H ω) (increment W i ω) + μ ω⟫_ℝ from rfl, h1]
    simp only [real_inner_self_eq_norm_sq]
  rw [h1', show (fun ω => ⟪V ω, μ ω⟫_ℝ) = fun ω => ⟪A ω + Mat.mulVec (H ω)
      (increment W i ω), μ ω⟫_ℝ from rfl, h2]
  ring


/-- **The expectation of one step of `⟨G δX, δY⟩`.** If `X' = X + Δ_i A + B ΔW_i` and
`Y' = Y - Δ_i F + Z ΔW_i + μ` with `X, A, B, Y, F, Z` in `L²(𝓕_{t_i})` and `μ` as in
`integral_inner_step_on`, then `𝔼⟨G X', Y'⟩ = 𝔼⟨G X, Y⟩
+ Δ_i 𝔼[⟨A, G^* Y⟩ - ⟨G X, F⟩ + ⟨B, G^* Z⟩ - Δ_i ⟨G A, F⟩]`. -/
lemma integral_inner_G_step_on [IsFiniteMeasure P]
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    (G : Matrix (Fin m) (Fin n) ℝ) {X X' A : Ω → Vec n} {B : Ω → Mat n d}
    {Y Y' F : Ω → Vec m} {Z : Ω → Mat m d} {μ : Ω → Vec m}
    (hX : MemL2At P (𝓕 (π.t i.castSucc)) X) (hA : MemL2At P (𝓕 (π.t i.castSucc)) A)
    (hB : MemL2At P (𝓕 (π.t i.castSucc)) B) (hY : MemL2At P (𝓕 (π.t i.castSucc)) Y)
    (hF : MemL2At P (𝓕 (π.t i.castSucc)) F) (hZ : MemL2At P (𝓕 (π.t i.castSucc)) Z)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0)
    (hX' : ∀ᵐ ω ∂P, X' ω = X ω + π.step i • A ω + Mat.mulVec (B ω) (increment W i ω))
    (hY' : ∀ᵐ ω ∂P,
      Y' ω = Y ω - π.step i • F ω + Mat.mulVec (Z ω) (increment W i ω) + μ ω) :
    ∫ ω, ⟪Matrix.toEuclideanLin G (X' ω), Y' ω⟫_ℝ ∂P
      = ∫ ω, ⟪Matrix.toEuclideanLin G (X ω), Y ω⟫_ℝ ∂P
        + π.step i * ∫ ω, (⟪A ω, Matrix.toEuclideanLin G.transpose (Y ω)⟫_ℝ
          - ⟪Matrix.toEuclideanLin G (X ω), F ω⟫_ℝ
          + ⟪B ω, Mat.leftMul G.transpose (Z ω)⟫_ℝ
          - π.step i * ⟪Matrix.toEuclideanLin G (A ω), F ω⟫_ℝ) ∂P := by
  set τ := π.step i
  set w := increment W i
  set Lg : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  have hLg : ∀ v, Lg v = Matrix.toEuclideanLin G v := fun _ => rfl
  set p : Ω → Vec m := fun ω => Lg (X ω) + τ • Lg (A ω)
  set K : Ω → Mat m d := fun ω => Mat.leftMulL G (B ω)
  set q : Ω → Vec m := fun ω => Y ω - τ • F ω
  have hp : MemL2At P (𝓕 (π.t i.castSucc)) p := (hX.clm Lg).add ((hA.clm Lg).const_smul τ)
  have hK : MemL2At P (𝓕 (π.t i.castSucc)) K := hB.clm (Mat.leftMulL G)
  have hq : MemL2At P (𝓕 (π.t i.castSucc)) q := hY.sub (hF.const_smul τ)
  have hstep := integral_inner_step_on hW i hp hq hK hZ hμ hμ0 hμW
  have hae : (fun ω => ⟪Matrix.toEuclideanLin G (X' ω), Y' ω⟫_ℝ) =ᵐ[P]
      fun ω => ⟪p ω + Mat.mulVec (K ω) (w ω), q ω + Mat.mulVec (Z ω) (w ω) + μ ω⟫_ℝ := by
    filter_upwards [hX', hY'] with ω h1 h2
    rw [h1, h2]
    simp only [p, K, q, hLg, Mat.leftMulL_apply, map_add, map_smul, toEuclideanLin_mulVec]
  rw [integral_congr_ae hae, hstep]
  -- the pointwise identity
  have hpt : ∀ ω, ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, Z ω⟫_ℝ
      = ⟪Matrix.toEuclideanLin G (X ω), Y ω⟫_ℝ
        + τ * (⟪A ω, Matrix.toEuclideanLin G.transpose (Y ω)⟫_ℝ
          - ⟪Matrix.toEuclideanLin G (X ω), F ω⟫_ℝ
          + ⟪B ω, Mat.leftMul G.transpose (Z ω)⟫_ℝ
          - τ * ⟪Matrix.toEuclideanLin G (A ω), F ω⟫_ℝ) := by
    intro ω
    simp only [p, K, q, hLg, Mat.leftMulL_apply, inner_add_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [inner_leftMul_left, inner_toEuclideanLin_left G (A ω)]
    ring
  have i1 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ) P := integrable_inner_of_memLp hp.2 hq.2
  have i2 : Integrable (fun ω => ⟪K ω, Z ω⟫_ℝ) P := integrable_inner_of_memLp hK.2 hZ.2
  have i3 : Integrable (fun ω => ⟪Matrix.toEuclideanLin G (X ω), Y ω⟫_ℝ) P :=
    integrable_inner_of_memLp (hX.clm Lg).2 hY.2
  have i12 : Integrable (fun ω => ⟪p ω, q ω⟫_ℝ + τ * ⟪K ω, Z ω⟫_ℝ) P := i1.add (i2.const_mul τ)
  have i4 : Integrable (fun ω => τ * (⟪A ω, Matrix.toEuclideanLin G.transpose (Y ω)⟫_ℝ
          - ⟪Matrix.toEuclideanLin G (X ω), F ω⟫_ℝ
          + ⟪B ω, Mat.leftMul G.transpose (Z ω)⟫_ℝ
          - τ * ⟪Matrix.toEuclideanLin G (A ω), F ω⟫_ℝ)) P :=
    (i12.sub i3).congr (ae_of_all _ fun ω => by simp only [Pi.sub_apply, hpt ω]; ring)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i2.const_mul τ),
    ← integral_add i3 i4]
  exact integral_congr_ae (ae_of_all _ hpt)



/-- **The bound of one step of `⟨G δX, δY⟩`.** For the differences `x, y, z` of two solutions
of (2.3) at `t_i`, with `δb^λ = (1-λ)β₁(-G^* y) + λ Δb`, `δσ^λ = (1-λ)β₁(-G^* z) + λ Δσ`,
`δf^λ = (1-λ)β₂ G x + λ Δf` and the data differences `db, dσ, df`, the increment of
`𝔼⟨G δX, δY⟩` over one step is at most
`Δ_i (-𝔼[β₂|Gx|² + β₁(|G^*y|² + |G^*z|²)] + 𝔼[the data terms] + Δ_i C₀ 𝔼[|x|² + |y|² + |z|²])`,
given the monotonicity and the drift bounds. -/
lemma step_bound_on [IsFiniteMeasure P]
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    (G : Matrix (Fin m) (Fin n) ℝ) {normG : ℝ} (hn : 0 ≤ normG)
    (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ normG * ‖v‖) {β₁ β₂ lam ε₂ ε₃ C₀ : ℝ}
    (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    {x x' Δb db : Ω → Vec n} {Δσ dσ : Ω → Mat n d} {y y' Δf df μ : Ω → Vec m}
    {z : Ω → Mat m d}
    (hx : MemL2At P (𝓕 (π.t i.castSucc)) x) (hy : MemL2At P (𝓕 (π.t i.castSucc)) y)
    (hz : MemL2At P (𝓕 (π.t i.castSucc)) z) (hΔb : MemL2At P (𝓕 (π.t i.castSucc)) Δb)
    (hΔσ : MemL2At P (𝓕 (π.t i.castSucc)) Δσ) (hΔf : MemL2At P (𝓕 (π.t i.castSucc)) Δf)
    (hdb : MemL2At P (𝓕 (π.t i.castSucc)) db) (hdσ : MemL2At P (𝓕 (π.t i.castSucc)) dσ)
    (hdf : MemL2At P (𝓕 (π.t i.castSucc)) df)
    (hμ : MemLp μ 2 P) (hμ0 : P[μ | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0)
    (hμW : P[fun ω => Mat.outer (μ ω) (increment W i ω) | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0)
    (hx' : ∀ᵐ ω ∂P, x' ω = x ω
      + π.step i • (((1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)
        + lam • Δb ω) + db ω)
      + Mat.mulVec (((1 - lam) • β₁ • -Mat.leftMul G.transpose (z ω) + lam • Δσ ω) + dσ ω)
        (increment W i ω))
    (hy' : ∀ᵐ ω ∂P, y' ω = y ω
      - π.step i • (((1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω) + df ω)
      + Mat.mulVec (z ω) (increment W i ω) + μ ω)
    (hmono : ∫ ω, (⟪(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω) + lam • Δb ω,
          Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
        + ⟪(1 - lam) • β₁ • -Mat.leftMul G.transpose (z ω) + lam • Δσ ω,
          Mat.leftMul G.transpose (z ω)⟫_ℝ
        + ⟪-((1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω),
          Matrix.toEuclideanLin G (x ω)⟫_ℝ) ∂P
      ≤ -∫ ω, (β₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + β₁ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)) ∂P)
    (hdrift : ∫ ω, (normG ^ 2 * ‖(1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω)
        + lam • Δb ω‖ ^ 2
        + ‖(1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω‖ ^ 2) ∂P
      ≤ C₀ * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P) :
    ∫ ω, ⟪Matrix.toEuclideanLin G (x' ω), y' ω⟫_ℝ ∂P
        - ∫ ω, ⟪Matrix.toEuclideanLin G (x ω), y ω⟫_ℝ ∂P
      ≤ π.step i * (-∫ ω, (β₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + β₁ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)) ∂P
        + ∫ ω, (ε₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + ε₃ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)
          + (1 / (4 * ε₂) + π.step i) * ‖df ω‖ ^ 2
          + (1 / (4 * ε₃) + π.step i * normG ^ 2) * ‖db ω‖ ^ 2
          + 1 / (4 * ε₃) * ‖dσ ω‖ ^ 2) ∂P
        + π.step i * (C₀ * ∫ ω, (‖x ω‖ ^ 2 + ‖y ω‖ ^ 2 + ‖z ω‖ ^ 2) ∂P)) := by
  set τ := π.step i
  have hτ : 0 ≤ τ := (π.step_pos i).le
  set m' := 𝓕 (π.t i.castSucc)
  set Lx : Vec n →L[ℝ] Vec m := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  set Ly : Vec m →L[ℝ] Vec n :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G.transpose)
  set Lz : Mat m d →L[ℝ] Mat n d := Mat.leftMulL G.transpose
  have hgx : MemL2At P m' fun ω => Matrix.toEuclideanLin G (x ω) := hx.clm Lx
  have hgy : MemL2At P m' fun ω => Matrix.toEuclideanLin G.transpose (y ω) := hy.clm Ly
  have hgz : MemL2At P m' fun ω => Mat.leftMul G.transpose (z ω) := hz.clm Lz
  set δb := fun ω => (1 - lam) • β₁ • -Matrix.toEuclideanLin G.transpose (y ω) + lam • Δb ω
  set δσ := fun ω => (1 - lam) • β₁ • -Mat.leftMul G.transpose (z ω) + lam • Δσ ω
  set δf := fun ω => (1 - lam) • β₂ • Matrix.toEuclideanLin G (x ω) + lam • Δf ω
  have hδb : MemL2At P m' δb := (hgy.neg.const_smul β₁ |>.const_smul (1 - lam)).add
    (hΔb.const_smul lam)
  have hδσ : MemL2At P m' δσ := (hgz.neg.const_smul β₁ |>.const_smul (1 - lam)).add
    (hΔσ.const_smul lam)
  have hδf : MemL2At P m' δf := ((hgx.const_smul β₂).const_smul (1 - lam)).add
    (hΔf.const_smul lam)
  have hA : MemL2At P m' fun ω => δb ω + db ω := hδb.add hdb
  have hB : MemL2At P m' fun ω => δσ ω + dσ ω := hδσ.add hdσ
  have hF : MemL2At P m' fun ω => δf ω + df ω := hδf.add hdf
  have hstep := integral_inner_G_step_on hW i G hx hA hB hy hF hz hμ hμ0 hμW hx' hy'
  rw [hstep, add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  -- the pointwise bound and integrability
  have hpt := fun ω => step_integrand_le G hn hG hτ hε₂ hε₃ (x ω) (y ω) (z ω) (δb ω) (db ω)
    (δσ ω) (dσ ω) (δf ω) (df ω)
  have iΦ : Integrable (fun ω => ⟪δb ω + db ω, Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
      - ⟪Matrix.toEuclideanLin G (x ω), δf ω + df ω⟫_ℝ
      + ⟪δσ ω + dσ ω, Mat.leftMul G.transpose (z ω)⟫_ℝ
      - τ * ⟪Matrix.toEuclideanLin G (δb ω + db ω), δf ω + df ω⟫_ℝ) P :=
    (((integrable_inner_of_memLp hA.2 hgy.2).sub (integrable_inner_of_memLp hgx.2 hF.2)).add
      (integrable_inner_of_memLp hB.2 hgz.2)).sub
      ((integrable_inner_of_memLp (hA.clm Lx).2 hF.2).const_mul τ)
  have iM : Integrable (fun ω => ⟪δb ω, Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
      + ⟪δσ ω, Mat.leftMul G.transpose (z ω)⟫_ℝ
      + ⟪-δf ω, Matrix.toEuclideanLin G (x ω)⟫_ℝ) P :=
    ((integrable_inner_of_memLp hδb.2 hgy.2).add (integrable_inner_of_memLp hδσ.2 hgz.2)).add
      (integrable_inner_of_memLp hδf.neg.2 hgx.2)
  have iR : Integrable (fun ω => ε₂ * ‖Matrix.toEuclideanLin G (x ω)‖ ^ 2
          + ε₃ * (‖Matrix.toEuclideanLin G.transpose (y ω)‖ ^ 2
            + ‖Mat.leftMul G.transpose (z ω)‖ ^ 2)
          + (1 / (4 * ε₂) + τ) * ‖df ω‖ ^ 2
          + (1 / (4 * ε₃) + τ * normG ^ 2) * ‖db ω‖ ^ 2
          + 1 / (4 * ε₃) * ‖dσ ω‖ ^ 2) P :=
    (((((hgx.2.norm.integrable_sq).const_mul ε₂).add (((hgy.2.norm.integrable_sq).add
      (hgz.2.norm.integrable_sq)).const_mul ε₃)).add ((hdf.2.norm.integrable_sq).const_mul _)).add
      ((hdb.2.norm.integrable_sq).const_mul _)).add ((hdσ.2.norm.integrable_sq).const_mul _)
  have iD : Integrable (fun ω => normG ^ 2 * ‖δb ω‖ ^ 2 + ‖δf ω‖ ^ 2) P :=
    ((hδb.2.norm.integrable_sq).const_mul _).add (hδf.2.norm.integrable_sq)
  have hsum := integral_mono iΦ ((iM.add iR).add (iD.const_mul τ)) hpt
  have e1 := integral_add (iM.add iR) (iD.const_mul τ)
  have e2 := integral_add iM iR
  simp only [Pi.add_apply] at e1 e2 hsum
  rw [e1, e2, integral_const_mul] at hsum
  have hmono' : ∫ ω, (⟪δb ω, Matrix.toEuclideanLin G.transpose (y ω)⟫_ℝ
      + ⟪δσ ω, Mat.leftMul G.transpose (z ω)⟫_ℝ
      + ⟪-δf ω, Matrix.toEuclideanLin G (x ω)⟫_ℝ) ∂P ≤ _ := hmono
  nlinarith [mul_le_mul_of_nonneg_left hdrift hτ]

end MVFBSDE
