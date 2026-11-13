/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.Stability
import MVFBSDE.OrthDecomp

/-!
# Proofs of the representation claims of Remark 2.1

* `rmk21_prp_M_zero`: under the predictable representation property, `ΔM_i = Z_i ΔW_i` for
  the martingale component `M` of a tuple in `𝒮_N`; strong orthogonality gives
  `𝔼|ΔM_i|² = 𝔼⟨Z_i ΔW_i, ΔM_i⟩ = 0`, and `M_0 = 0`.
* `rmk21_bernoulli_prp_dim_one`: for a real driving martingale with two-valued increments, the
  grid σ-algebra `𝓕_{t_{i+1}}` lies in `𝓕_{t_i} ⊔ σ(ΔW_i)`, on whose π-system of sets
  `A ∩ {ΔW_i ∈ B}` every indicator of `{ΔW_i ∈ B}` is affine in `ΔW_i`; so the orthogonal
  remainder of `ΔU_i` against `ΔW_i` integrates to zero over every set of `𝓕_{t_{i+1}}` and
  vanishes. Neither independence of the increments nor of `𝓖` is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace MVFBSDE.Acceptance

/-- Remark 2.1 (arXiv v3, l. 903–911), `rmk21_prp_M_zero`. -/
theorem rmk21_prp_M_zero : PaperSpec.rmk21_prp_M_zero := by
  intro n m d _ _ _ T hT N _ Ω m0 P _ 𝓕 W hW hPRP _ u hu
  obtain ⟨Z, hZ, hZeq⟩ := hPRP u.M hu.M hu.martingale
  have hinc : ∀ i : Fin N, increment u.M i =ᵐ[P] 0 := by
    intro i
    have hdM : MemLp (increment u.M i) 2 P := (hu.M i.succ).2.sub (hu.M i.castSucc).2
    have h0 : MemL2At P (𝓕 (gridTime T N i)) (fun _ : Ω => (0 : Vec m)) :=
      ⟨stronglyMeasurable_const, MemLp.zero'⟩
    have h0' : MemL2At P (𝓕 (gridTime T N i)) (fun _ : Ω => (0 : Mat m d)) :=
      ⟨stronglyMeasurable_const, MemLp.zero'⟩
    have key := integral_inner_step hT.le hW i h0 h0 (hZ i) h0' hdM
      (hu.martingale.condExp_increment i)
      (condExp_outer_increment_eq_zero hW hu.M hu.martingale hu.orthogonal i)
    simp only [zero_add, Mat.mulVec, inner_zero_right, integral_zero, mul_zero] at key
    have hsq : (fun ω => ‖increment u.M i ω‖ ^ 2) =ᵐ[P]
        fun ω => ⟪Mat.mulVec (Z i ω) (increment W i ω),
          Mat.mulVec 0 (increment W i ω) + increment u.M i ω⟫_ℝ := by
      filter_upwards [hZeq i] with ω hω
      have h00 : Mat.mulVec (0 : Mat m d) (increment W i ω) = 0 := by
        have ht : Mat.toMatrix (0 : Mat m d) = 0 := by ext a b; rfl
        ext a; simp [Mat.mulVec, ht]
      rw [h00, zero_add, ← hω, real_inner_self_eq_norm_sq]
    have hint : ∫ ω, ‖increment u.M i ω‖ ^ 2 ∂P = 0 := by
      rw [integral_congr_ae hsq]
      simpa [Mat.mulVec] using key
    have hzero := (integral_eq_zero_iff_of_nonneg (fun ω => by positivity)
      hdM.norm.integrable_sq).1 hint
    filter_upwards [hzero] with ω hω
    simpa using hω
  intro i
  induction i using Fin.induction with
  | zero => exact hu.M_zero
  | succ i ih =>
    filter_upwards [ih, hinc i] with ω h1 h2
    have : u.M i.succ ω = increment u.M i ω + u.M i.castSucc ω := by
      simp [increment]
    rw [this, h1, h2]; simp


section TwoValued

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- For an integrable `V` with `𝔼[V | m] = 0` and a continuous linear functional `L`,
`∫_A L(V) = 0` on every set `A` of `m`. -/
lemma setIntegral_clm_eq_zero_of_condExp {m : MeasurableSpace Ω} (hm : m ≤ m0) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {V : Ω → E}
    (hV : Integrable V P) (h0 : P[V | m] =ᵐ[P] 0) (L : E →L[ℝ] ℝ) {A : Set Ω}
    (hA : MeasurableSet[m] A) : ∫ ω in A, L (V ω) ∂P = 0 := by
  have hLV : Integrable (fun ω => L (V ω)) P := L.integrable_comp hV
  rw [← setIntegral_condExp hm hLV hA]
  have h := L.comp_condExp_comm (m := m) hV
  refine (setIntegral_congr_ae (hm _ hA) ?_).trans (integral_zero _ _)
  filter_upwards [h, h0] with ω h1 h2 _
  simp only [Function.comp_def] at h1
  rw [← h1, h2]; simp

omit [IsFiniteMeasure P] in
/-- An indicator of `{w ∈ B}` is affine in a random variable `w ∈ ℝ^1` taking at most two
values almost surely. -/
lemma exists_indicator_affine {w : Ω → Vec 1} (h2 : ∃ a b : ℝ, ∀ᵐ ω ∂P, w ω 0 = a ∨ w ω 0 = b)
    (B : Set (Vec 1)) : ∃ α β : ℝ, ∀ᵐ ω ∂P,
      B.indicator (fun _ => (1 : ℝ)) (w ω) = α + β * w ω 0 := by
  obtain ⟨a, b, hab⟩ := h2
  have hv : ∀ ω (c : ℝ), w ω 0 = c → w ω = WithLp.toLp 2 (fun _ : Fin 1 => c) := by
    intro ω c hc
    ext j
    rw [Subsingleton.elim j 0]
    simpa using hc
  set ia := B.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 (fun _ : Fin 1 => a))
  set ib := B.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 (fun _ : Fin 1 => b))
  by_cases h : a = b
  · subst h
    refine ⟨ia, 0, ?_⟩
    filter_upwards [hab] with ω hω
    have hω' : w ω 0 = a := by rcases hω with h | h <;> exact h
    rw [hv ω a hω']; simp [ia]
  · have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    refine ⟨ia - (ib - ia) / (b - a) * a, (ib - ia) / (b - a), ?_⟩
    filter_upwards [hab] with ω hω
    rcases hω with hω | hω
    · rw [hv ω a hω]
      change ia = _
      ring
    · rw [hv ω b hω]
      change ib = _
      field_simp
      ring

/-- A square-integrable `R ∈ ℝ^k`, measurable for `m ⊔ σ(w)`, with `𝔼[R | m] = 0` and
`𝔼[R w^* | m] = 0`, vanishes when `w ∈ ℝ^1` takes at most two values almost surely. -/
lemma ae_eq_zero_of_two_valued {m : MeasurableSpace Ω} (hm : m ≤ m0) {k : ℕ} {R : Ω → Vec k}
    {w : Ω → Vec 1} (hwm : Measurable[m0] w)
    (hR : StronglyMeasurable[m ⊔ MeasurableSpace.comap w inferInstance] R) (hR2 : MemLp R 2 P)
    (hw : MemLp w 2 P) (h2 : ∃ a b : ℝ, ∀ᵐ ω ∂P, w ω 0 = a ∨ w ω 0 = b)
    (hR0 : P[R | m] =ᵐ[P] 0) (hRw : P[fun ω => Mat.outer (R ω) (w ω) | m] =ᵐ[P] 0) :
    R =ᵐ[P] 0 := by
  set H := m ⊔ MeasurableSpace.comap w inferInstance with hHdef
  have hH : H ≤ m0 := sup_le hm hwm.comap_le
  have hRi : Integrable R P := hR2.integrable one_le_two
  have hRwi : Integrable (fun ω => Mat.outer (R ω) (w ω)) P := integrable_outer_of_memLp hR2 hw
  suffices hc : ∀ a : Fin k, (fun ω => R ω a) =ᵐ[P] 0 by
    filter_upwards [ae_all_iff.2 hc] with ω hω
    ext a; simpa using hω a
  intro a
  set r : Ω → ℝ := fun ω => R ω a
  have hri : Integrable r P := (EuclideanSpace.proj a : Vec k →L[ℝ] ℝ).integrable_comp hRi
  have hrw : Integrable (fun ω => r ω * w ω 0) P :=
    (EuclideanSpace.proj (a, (0 : Fin 1)) : Mat k 1 →L[ℝ] ℝ).integrable_comp hRwi
  have hA0 : ∀ A, MeasurableSet[m] A → ∫ ω in A, r ω ∂P = 0 := fun A hA =>
    setIntegral_clm_eq_zero_of_condExp hm hRi hR0 (EuclideanSpace.proj a) hA
  have hA1 : ∀ A, MeasurableSet[m] A → ∫ ω in A, r ω * w ω 0 ∂P = 0 := fun A hA =>
    setIntegral_clm_eq_zero_of_condExp hm hRwi hRw (EuclideanSpace.proj (a, (0 : Fin 1))) hA
  -- the π-system of the sets `A ∩ {w ∈ B}`
  set p : Set (Set Ω) := {s | ∃ A B, MeasurableSet[m] A ∧ MeasurableSet B ∧ s = A ∩ w ⁻¹' B}
  have hp : IsPiSystem p := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩ _
    refine ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', ?_⟩
    rw [Set.preimage_inter, Set.inter_inter_inter_comm]
  have hgen : H = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, Set.univ, hA, MeasurableSet.univ,
        by simp⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, B, MeasurableSet.univ, hB,
        by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (le_sup_left (a := m) _ hA).inter (le_sup_right (b := MeasurableSpace.comap w
        inferInstance) _ ⟨B, hB, rfl⟩)
  have hbasic : ∀ s ∈ p, ∫ ω in s, r ω ∂P = 0 := by
    rintro _ ⟨A, B, hA, hB, rfl⟩
    obtain ⟨α, β, hαβ⟩ := exists_indicator_affine (P := P) h2 B
    rw [← setIntegral_indicator (hwm hB)]
    have he : (w ⁻¹' B).indicator r =ᵐ[P] fun ω => α * r ω + β * (r ω * w ω 0) := by
      filter_upwards [hαβ] with ω hω
      have : (w ⁻¹' B).indicator r ω = B.indicator (fun _ => (1 : ℝ)) (w ω) * r ω := by
        by_cases hωB : w ω ∈ B
        · simp [Set.indicator_of_mem, hωB]
        · simp [Set.indicator_of_notMem, hωB]
      rw [this, hω]; ring
    rw [setIntegral_congr_ae (hm _ hA) (he.mono fun ω h _ => h),
      integral_add (hri.const_mul α).integrableOn (hrw.const_mul β).integrableOn,
      integral_const_mul, integral_const_mul, hA0 A hA, hA1 A hA]
    simp
  have hall : ∀ s, MeasurableSet[H] s → ∫ ω in s, r ω ∂P = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hgen hp with
    | empty => simp
    | basic t ht => exact hbasic t ht
    | compl t htm iht =>
      rw [setIntegral_compl (hH _ htm) hri, iht, sub_zero]
      simpa using hA0 Set.univ MeasurableSet.univ
    | iUnion f hfd hfm ihf =>
      rw [integral_iUnion (fun i => hH _ (hfm i)) hfd hri.integrableOn]
      simp [ihf]
  have hrH : StronglyMeasurable[H] r :=
    (EuclideanSpace.proj a : Vec k →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hR
  have h := ae_eq_condExp_of_forall_setIntegral_eq hH hri (g := fun _ => (0 : ℝ))
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => by simp [hall s hs])
    stronglyMeasurable_const.aestronglyMeasurable
  rw [condExp_of_stronglyMeasurable hH hrH hri] at h
  exact h.symm

omit [IsFiniteMeasure P] in
/-- The grid σ-algebra `𝓕_{t_{i+1}}` of the augmented filtration generated by `W` and `𝓖` lies in
`𝓕_{t_i} ⊔ σ(ΔW_i)`. -/
lemma filtration_succ_le_sup_increment {𝓕 : Filtration ℝ m0} {T : ℝ} {N d : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W) {𝓖 : MeasurableSpace Ω}
    (hF : ∀ i : Fin (N + 1), 𝓕 (gridTime T N i) =
      𝓖 ⊔ (⨆ (j : Fin (N + 1)) (_ : j ≤ i), MeasurableSpace.comap (W j) inferInstance)
        ⊔ MeasurableSpace.generateFrom {A | MeasurableSet[m0] A ∧ P A = 0}) (i : Fin N) :
    𝓕 (gridTime T N (i + 1 : ℕ)) ≤
      𝓕 (gridTime T N i) ⊔ MeasurableSpace.comap (increment W i) inferInstance := by
  have hFi := hF i.castSucc
  have hFs := hF i.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hFi hFs
  rw [hFs]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [hFi]; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · refine iSup₂_le fun j hj => ?_
    by_cases hji : j ≤ i.castSucc
    · rw [hFi]
      exact (le_iSup₂ (f := fun (j : Fin (N + 1)) (_ : j ≤ i.castSucc) =>
        MeasurableSpace.comap (W j) inferInstance) j hji).trans
        (le_sup_right.trans le_sup_left) |>.trans le_sup_left
    · have hj' : j = i.succ := by
        apply Fin.ext
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hj hji ⊢
        omega
      subst hj'
      have hWi : Measurable[𝓕 (gridTime T N i)] (W i.castSucc) :=
        (hW.adaptedL2 i.castSucc).1.measurable
      have hsum : W i.succ = fun ω => W i.castSucc ω + increment W i ω := by
        funext ω; simp [increment]
      rw [hsum]
      exact ((hWi.mono le_sup_left le_rfl).add
        ((comap_measurable (increment W i)).mono le_sup_right le_rfl)).comap_le
  · rw [hFi]; exact le_sup_right.trans le_sup_left

end TwoValued

/-- Remark 2.1 (arXiv v3, l. 903–906), the example in dimension one,
`rmk21_bernoulli_prp_dim_one`. -/
theorem rmk21_bernoulli_prp_dim_one : PaperSpec.rmk21_bernoulli_prp_dim_one := by
  intro m _ T hT N hN Ω m0 P _ 𝓕 W hW h2 _ hG U hU hUm
  obtain ⟨𝓖, -, -, hF⟩ := hG
  have hc : 0 < stepSize T N := div_pos hT (by exact_mod_cast hN)
  refine ⟨fun i => zPart P (𝓕 (gridTime T N i)) (stepSize T N) (increment U i) (increment W i),
    fun i => ?_, fun i => ?_⟩
  · exact ⟨stronglyMeasurable_zPart _ _ _, memLp_zPart (𝓕.le _)
      ((hU i.succ).2.sub (hU i.castSucc).2) (hW.memLp_increment i) (hW.condExp_increment i) hc
      (hW.condCov i)⟩
  set mi := 𝓕 (gridTime T N i)
  have hm : mi ≤ m0 := 𝓕.le _
  have hY : MemLp (increment U i) 2 P := (hU i.succ).2.sub (hU i.castSucc).2
  have hw := hW.memLp_increment i
  have hle : mi ≤ 𝓕 (gridTime T N (i + 1 : ℕ)) :=
    filtration_gridTime_mono hT.le (Nat.le_succ _)
  have hYs : StronglyMeasurable[𝓕 (gridTime T N (i + 1 : ℕ))] (increment U i) :=
    (hU i.succ).1.sub ((hU i.castSucc).1.mono hle)
  have hws : StronglyMeasurable[𝓕 (gridTime T N (i + 1 : ℕ))] (increment W i) :=
    (hW.adaptedL2 i.succ).1.sub ((hW.adaptedL2 i.castSucc).1.mono hle)
  have hRs := stronglyMeasurable_orthPart (P := P) (c := stepSize T N) hle hYs hws
  have hR0 := ae_eq_zero_of_two_valued (P := P) hm (hws.measurable.mono (𝓕.le _) le_rfl)
    (hRs.mono (filtration_succ_le_sup_increment hW hF i))
    (memLp_orthPart hm hY hw (hW.condExp_increment i) hc (hW.condCov i)) hw
    (h2 i 0) (condExp_orthPart hm hY hw (hW.condExp_increment i) hc (hW.condCov i))
    (condExp_outer_orthPart hm hY hw (hW.condExp_increment i) hc (hW.condCov i))
  filter_upwards [hR0, hUm.condExp_increment i] with ω h1 h3
  rw [eq_condExp_add_zPart_add_orthPart (P := P) (m := mi) (stepSize T N) (increment U i)
    (increment W i) ω, h1, h3]
  simp [mi]

end MVFBSDE.Acceptance
