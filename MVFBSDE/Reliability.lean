/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Continuation

/-!
# The auxiliary processes and the reliability of the estimator

The auxiliary processes `(X̄, Ȳ, Z̄, M̄)` of Section 3 of the paper (arXiv v3) built from a tuple
`û ∈ 𝒮_N` lie in `𝒮_N` when the generator is adapted, and they solve the family (2.3) at `λ = 1`
with the zero generator, the initial value `X̂_0` and the sources
`φ_i = b(t_i, Θ̂_i, ℙ_{Θ̂_i})`, `ψ_i = σ(t_i, Θ̂_i, ℙ_{Θ̂_i})`, `γ_i = f(t_i, Θ̂_i, ℙ_{Θ̂_i})`,
`η = Ȳ_N`. The right side of Proposition 2.1 for this comparison is bounded by the four terms of
the estimator (3.1) in the form `error_law_Theta_bar_bwd_imp`.

* `Reliability.auxiliary_inSN` is the membership of the auxiliary processes in `𝒮_N`.
* `Reliability.zeroGen` is the zero generator and `Reliability.auxSources` the sources above.
* `Reliability.auxiliary_solvesLambda` is the equation the auxiliary processes solve.
* `Reliability.errorSq_le_of_stab` passes from the estimate of Proposition 2.1 to the estimate
  of Theorem 3.2.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

namespace Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The zero generator. -/
def zeroGen : Generator Ω n m d :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ => 0⟩

lemma zeroGen_isMeasurable (T : ℝ) : (zeroGen : Generator Ω n m d).IsMeasurable (m0 := m0) T :=
  ⟨fun _ _ _ _ => measurable_const, fun _ _ _ _ => measurable_const,
    fun _ _ _ _ => measurable_const, fun _ _ => measurable_const⟩

lemma zeroGen_isAdapted (𝓕 : Filtration ℝ m0) (T : ℝ) :
    (zeroGen : Generator Ω n m d).IsAdapted 𝓕 T :=
  ⟨fun _ _ _ _ => measurable_const, fun _ _ _ _ => measurable_const,
    fun _ _ _ _ => measurable_const, fun _ _ => measurable_const⟩

lemma zeroGen_coeffIntegrability (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (zeroGen : Generator Ω n m d) :=
  ⟨fun _ _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
    fun _ _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
    fun _ _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩, ⟨stronglyMeasurable_const, MemLp.zero'⟩⟩

lemma zero_sources_admissible (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ) (N : ℕ) :
    (0 : Sources Ω n m d N).Admissible P 𝓕 T N :=
  ⟨fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩, ⟨stronglyMeasurable_const, MemLp.zero'⟩⟩

@[simp] lemma zero_φ (i : Fin N) (ω : Ω) : (0 : Sources Ω n m d N).φ i ω = 0 := rfl
@[simp] lemma zero_ψ (i : Fin N) (ω : Ω) : (0 : Sources Ω n m d N).ψ i ω = 0 := rfl
@[simp] lemma zero_γ (i : Fin N) (ω : Ω) : (0 : Sources Ω n m d N).γ i ω = 0 := rfl
@[simp] lemma zero_η (ω : Ω) : (0 : Sources Ω n m d N).η ω = 0 := rfl

/-- A solution of (2.1) solves (2.3) with `λ = 1` and zero sources. -/
lemma solvesLambda_one {P : Measure Ω} {T : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N} (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) (h : SolvesScheme P T N ξ₀ gen W u) :
    SolvesLambda P T N G β₁ β₂ 1 ξ₀ gen 0 W u where
  forward i := (h.forward i).mono fun ω hω => by rw [hω]; simp
  backward i := (h.backward i).mono fun ω hω => by rw [hω]; simp
  initial := h.initial
  terminal := h.terminal.mono fun ω hω => by rw [hω]; simp

variable {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {W : Fin (N + 1) → Ω → Vec d}
  {gen : Generator Ω n m d}

lemma auxiliary_X_zero (u : Tuple Ω n m d N) : (u.auxiliary P T N gen W).X 0 = u.X 0 := by
  simp [Tuple.auxiliary]

lemma auxiliary_Y_zero (u : Tuple Ω n m d N) : (u.auxiliary P T N gen W).Y 0 = u.Y 0 := by
  simp [Tuple.auxiliary]

lemma auxiliary_X_succ (u : Tuple Ω n m d N) (i : Fin N) (ω : Ω) :
    (u.auxiliary P T N gen W).X i.succ ω = (u.auxiliary P T N gen W).X i.castSucc ω
      + (stepSize T N • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
        + Mat.mulVec (gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) (increment W i ω)) := by
  simp [Tuple.auxiliary]

lemma auxiliary_Y_succ (u : Tuple Ω n m d N) (i : Fin N) (ω : Ω) :
    (u.auxiliary P T N gen W).Y i.succ ω = (u.auxiliary P T N gen W).Y i.castSucc ω
      + (-(stepSize T N • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)))
        + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω) := by
  simp [Tuple.auxiliary]

variable [IsProbabilityMeasure P] {L : ℝ}

/-- A coefficient adapted, Lipschitz in the state and the law, and square integrable at
`(0, δ₀)`, taken along an adapted square-integrable tuple at a grid time, lies in `L²(𝓕_{t_j})`. -/
lemma coef_memL2 (hT : 0 < T) (hN : 1 ≤ N) {F : Type} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hφ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    (hL : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω t))
    (h0 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => φ ω t 0 (Measure.dirac 0))
    {u : Tuple Ω n m d N} (hu : u.IsAdaptedL2 P 𝓕 T N) (j : Fin N) :
    MemL2At P (𝓕 (gridTime T N j))
      fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) := by
  obtain ⟨hX, hY, hZ⟩ := hu
  have ht : gridTime T N j ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hN j.2.le
  have hΘ : MemL2At P (𝓕 (gridTime T N j)) (u.Θ j) :=
    ⟨stronglyMeasurable_tripleMk (hX j.castSucc).1 (hY j.castSucc).1 (hZ j).1,
      memLp_tripleMk (hX j.castSucc).2 (hY j.castSucc).2 (hZ j).2⟩
  have hsm : StronglyMeasurable[𝓕 (gridTime T N j)]
      fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) :=
    (measurable_comp_prodMk (φ := fun ω θ => φ ω (gridTime T N j) θ (law P (u.Θ j)))
      (hφ _ ht _ (law_mem_P2 hΘ.2)) hΘ.1.measurable).stronglyMeasurable
  exact ⟨hsm, memLp_of_isLipschitzW2 (hL _ ht) (h0 _ ht).2 hΘ.2
    (hsm.mono (𝓕.le _)).aestronglyMeasurable⟩

/-- `H ΔW_i ∈ L²(𝓕_{t_{i+1}})` for `H ∈ L²(𝓕_{t_i})`. -/
lemma mulVec_increment_memL2 (hT : 0 < T) (hW : IsDrivingMartingale P 𝓕 T N W) (i : Fin N)
    {k : ℕ} {H : Ω → Mat k d} (hH : MemL2At P (𝓕 (gridTime T N i)) H) :
    MemL2At P (𝓕 (gridTime T N i.succ)) fun ω => Mat.mulVec (H ω) (increment W i ω) := by
  rw [Fin.val_succ]
  exact ⟨continuous_mulVec.comp_stronglyMeasurable
      ((hH.1.mono (filtration_gridTime_mono hT.le (Nat.le_succ i))).prodMk
        (hW.stronglyMeasurable_increment hT.le i)),
    memLp_mulVec_increment hT.le hW i hH.1 hH.2⟩

/-- The membership of the auxiliary processes in `𝒮_N`: for an adapted generator with
(H.1)(2) and (H.1)(3) and `û ∈ 𝒮_N`, `(X̄, Ȳ, Z̄, M̄) ∈ 𝒮_N`. -/
theorem auxiliary_inSN (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) :
    InSN P 𝓕 T N W (u.auxiliary P T N gen W) := by
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  have hmono : ∀ i : Fin N, 𝓕 (gridTime T N i.castSucc) ≤ 𝓕 (gridTime T N i.succ) := fun i =>
    filtration_gridTime_mono hT.le (by simp)
  have hmono' : ∀ i : Fin N, 𝓕 (gridTime T N i) ≤ 𝓕 (gridTime T N i.succ) := fun i =>
    filtration_gridTime_mono hT.le (by simp)
  have hτ : ∀ i : Fin N, ∀ {k : ℕ} {V : Ω → Vec k}, MemL2At P (𝓕 (gridTime T N i)) V →
      MemL2At P (𝓕 (gridTime T N i.succ)) fun ω => stepSize T N • V ω := fun i _ _ hV =>
    (hV.mono' (hmono' i)).const_smul _
  have hX : GridAdaptedL2 P 𝓕 T N (u.auxiliary P T N gen W).X := by
    intro i
    induction i using Fin.induction with
    | zero => rw [auxiliary_X_zero]; exact hu.X 0
    | succ i ih =>
      have e : (u.auxiliary P T N gen W).X i.succ = fun ω =>
          (u.auxiliary P T N gen W).X i.castSucc ω
            + (stepSize T N • gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
              + Mat.mulVec (gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)))
                (increment W i ω)) := funext (auxiliary_X_succ u i)
      rw [e]
      exact (ih.mono' (hmono i)).add ((hτ i (coef_memL2 hT hN gen.b had.b hLb hci.b
        hu.isAdaptedL2 i)).add (mulVec_increment_memL2 hT hW i
          (coef_memL2 hT hN gen.σ had.σ hLσ hci.σ hu.isAdaptedL2 i)))
  have hY : GridAdaptedL2 P 𝓕 T N (u.auxiliary P T N gen W).Y := by
    intro i
    induction i using Fin.induction with
    | zero => rw [auxiliary_Y_zero]; exact hu.Y 0
    | succ i ih =>
      have e : (u.auxiliary P T N gen W).Y i.succ = fun ω =>
          (u.auxiliary P T N gen W).Y i.castSucc ω
            + (-(stepSize T N • gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i)))
              + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω) :=
        funext (auxiliary_Y_succ u i)
      rw [e]
      exact (ih.mono' (hmono i)).add ((((hτ i (coef_memL2 hT hN gen.f had.f hLf hci.f
        hu.isAdaptedL2 i)).neg).add (mulVec_increment_memL2 hT hW i (hu.Z i))).add
          ((hu.M i.succ).sub ((hu.M i.castSucc).mono' (hmono i))))
  exact ⟨hX, hY, hu.Z, hu.M, hu.M_zero, hu.martingale, hu.orthogonal⟩

/-- The sources with which the auxiliary processes solve (2.3) at `λ = 1` for the zero generator:
`φ_i = b(t_i, Θ̂_i, ℙ_{Θ̂_i})`, `ψ_i = σ(t_i, Θ̂_i, ℙ_{Θ̂_i})`, `γ_i = f(t_i, Θ̂_i, ℙ_{Θ̂_i})` and
`η = Ȳ_N`. -/
def auxSources (P : Measure Ω) (T : ℝ) (N : ℕ) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Sources Ω n m d N where
  φ i ω := gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
  ψ i ω := gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
  γ i ω := gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))
  η := (u.auxiliary P T N gen W).Y (Fin.last N)

/-- The sources `auxSources` are admissible. -/
lemma auxSources_admissible (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) :
    (auxSources P T N gen W u).Admissible P 𝓕 T N := by
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  refine ⟨fun i => coef_memL2 hT hN gen.b had.b hLb hci.b hu.isAdaptedL2 i,
    fun i => coef_memL2 hT hN gen.σ had.σ hLσ hci.σ hu.isAdaptedL2 i,
    fun i => coef_memL2 hT hN gen.f had.f hLf hci.f hu.isAdaptedL2 i, ?_⟩
  have := (auxiliary_inSN hT hN had hlip hci hW hu).Y (Fin.last N)
  rwa [gridTime_last hN] at this

omit [IsProbabilityMeasure P] in
/-- The auxiliary processes solve (2.3) at `λ = 1` with the zero generator, the initial value
`X̂_0` and the sources `auxSources`, for any `G, β₁, β₂`. -/
lemma auxiliary_solvesLambda (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (u : Tuple Ω n m d N) :
    SolvesLambda P T N G β₁ β₂ 1 (u.X 0) zeroGen (auxSources P T N gen W u) W
      (u.auxiliary P T N gen W) where
  forward i := ae_of_all _ fun ω => by
    simp only [increment, auxiliary_X_succ]
    simp [zeroGen, auxSources]
  backward i := ae_of_all _ fun ω => by
    simp only [increment, auxiliary_Y_succ]
    simp [zeroGen, auxSources, Tuple.auxiliary]
  initial := by rw [auxiliary_X_zero]
  terminal := ae_of_all _ fun ω => by simp [zeroGen, auxSources]

section Bound

variable {E : Type*} [NormedAddCommGroup E]

omit [IsProbabilityMeasure P] in
lemma meanSq_sub_comm (U V : Ω → E) :
    meanSq P (fun ω => U ω - V ω) = meanSq P (fun ω => V ω - U ω) := by
  unfold meanSq
  congr 1
  funext ω
  rw [← enorm_neg, neg_sub]

end Bound

omit [IsProbabilityMeasure P] in
lemma errorSq_comm (u v : Tuple Ω n m d N) : errorSq P T N u v = errorSq P T N v u := by
  unfold errorSq
  simp only [meanSq_sub_comm (u.X _), meanSq_sub_comm (u.Y _), meanSq_sub_comm (u.Z _),
    meanSq_sub_comm (u.M _)]

/-- The right side of Proposition 2.1 for the solution and the auxiliary processes:
`𝔼|ξ₀ - X̂_0|² + 𝔼|g(X̄_N, ℙ_{X̄_N}) - Ȳ_N|²
+ ∑_{i<N} (𝔼|f̄_i - f̂_i|² + 𝔼|b̄_i - b̂_i|² + 𝔼|σ̄_i - σ̂_i|²) τ_N`, the coefficients taken at
`(t_i, Θ̄_i, ℙ_{Θ̄_i})` and at `(t_i, Θ̂_i, ℙ_{Θ̂_i})`. -/
def auxGap (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : ℝ≥0∞ :=
  let v := u.auxiliary P T N gen W
  meanSq P (fun ω => ξ₀ ω - u.X 0 ω)
    + meanSq P (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - v.Y (Fin.last N) ω)
    + ∑ i : Fin N,
        (meanSq P (fun ω => gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.f ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) * ENNReal.ofReal (stepSize T N)
          + meanSq P (fun ω => gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.b ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) * ENNReal.ofReal (stepSize T N)
          + meanSq P (fun ω => gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.σ ω (gridTime T N i) (u.Θ i ω) (law P (u.Θ i))) * ENNReal.ofReal (stepSize T N))

/-- The four terms of the estimator (3.1) written with the auxiliary processes
(`error_law_Theta_bar_bwd_imp`). -/
def auxEstimator (P : Measure Ω) (T : ℝ) (N : ℕ) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : ℝ≥0∞ :=
  meanSq P (fun ω => u.X 0 ω - ξ₀ ω)
    + meanSq P (fun ω => u.Y (Fin.last N) ω
        - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))))
    + (⨆ i : Fin N, meanSq P fun ω => u.X i.succ ω - (u.auxiliary P T N gen W).X i.succ ω)
    + (⨆ i : Fin N, meanSq P fun ω => u.Y i.succ ω - (u.auxiliary P T N gen W).Y i.succ ω)

/-- The constant of Theorem 3.2 from a constant `C₀` of Proposition 2.1:
`2 + 2 C₀ (9 + 2 · 4L² + 3 T · 4L²)`. -/
def relConstENN (C₀ T L : ℝ) : ℝ≥0∞ :=
  2 + 2 * ENNReal.ofReal C₀ * (9 + 2 * ENNReal.ofReal (4 * L ^ 2)
    + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2))

lemma relConstENN_ne_top (C₀ T L : ℝ) : relConstENN C₀ T L ≠ ∞ := by
  unfold relConstENN
  simp [ENNReal.mul_eq_top, ENNReal.add_eq_top]

/-- The constant `relConstENN C₀ T L` as a real number. -/
def relConst (C₀ T L : ℝ) : ℝ := (relConstENN C₀ T L).toReal

lemma ofReal_relConst (C₀ T L : ℝ) : ENNReal.ofReal (relConst C₀ T L) = relConstENN C₀ T L :=
  ENNReal.ofReal_toReal (relConstENN_ne_top C₀ T L)

lemma relConst_pos (C₀ T L : ℝ) : 0 < relConst C₀ T L := by
  unfold relConst
  refine ENNReal.toReal_pos ?_ (relConstENN_ne_top C₀ T L)
  unfold relConstENN
  simp

/-- **From Proposition 2.1 to Theorem 3.2.** If the error between a solution `u` of (2.1) and the
auxiliary processes of `û` is at most `C₀` times `auxGap`, then the error between `û` and `u` is
at most `relConstENN C₀ T L` times the four terms of the estimator. -/
theorem errorSq_le_of_stab (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) {ξ₀ : Ω → Vec n} {û u : Tuple Ω n m d N}
    (hû : InSN P 𝓕 T N W û) {C₀ : ℝ}
    (hstab : errorSq P T N u (û.auxiliary P T N gen W)
      ≤ ENNReal.ofReal C₀ * auxGap P T N ξ₀ gen W û) :
    errorSq P T N û u ≤ relConstENN C₀ T L * auxEstimator P T N ξ₀ gen W û := by
  set v := û.auxiliary P T N gen W with hv
  have hvS : InSN P 𝓕 T N W v := auxiliary_inSN hT hN had hlip hci hW hû
  set A := meanSq P (fun ω => û.X 0 ω - ξ₀ ω) with hA
  set B := meanSq P (fun ω => û.Y (Fin.last N) ω
      - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) with hB
  set SX := ⨆ i : Fin N, meanSq P fun ω => û.X i.succ ω - v.X i.succ ω with hSX
  set SY := ⨆ i : Fin N, meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω with hSY
  set K := ENNReal.ofReal (4 * L ^ 2) with hK
  set τ := stepSize T N with hτdef
  have hEst : auxEstimator P T N ξ₀ gen W û = A + B + SX + SY := rfl
  rw [hEst]
  set E := A + B + SX + SY with hE
  have hAE : A ≤ E := le_self_add.trans (le_self_add.trans le_self_add)
  have hBE : B ≤ E := le_add_self.trans (le_self_add.trans le_self_add)
  have hSXYE : SX + SY ≤ E := by
    rw [hE, add_assoc]; exact le_add_self
  have hSXE : SX ≤ E := le_self_add.trans hSXYE
  have hSYE : SY ≤ E := le_add_self.trans hSXYE
  -- the differences at every index
  have hdX : ∀ k : Fin (N + 1), meanSq P (fun ω => û.X k ω - v.X k ω) ≤ SX := by
    intro k
    induction k using Fin.cases with
    | zero => simp [hv, auxiliary_X_zero, meanSq]
    | succ i => exact le_iSup (fun i : Fin N => meanSq P fun ω => û.X i.succ ω - v.X i.succ ω) i
  have hdY : ∀ k : Fin (N + 1), meanSq P (fun ω => û.Y k ω - v.Y k ω) ≤ SY := by
    intro k
    induction k using Fin.cases with
    | zero => simp [hv, auxiliary_Y_zero, meanSq]
    | succ i => exact le_iSup (fun i : Fin N => meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω) i
  -- the Lipschitz bound for the coefficients
  have hlipΘ : ∀ {F : Type} [NormedAddCommGroup F]
      (φ : Ω → Triple n m d → Measure (Triple n m d) → F),
      (∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω)) → ∀ i : Fin N,
      meanSq P (fun ω => φ ω (v.Θ i ω) (law P (v.Θ i)) - φ ω (û.Θ i ω) (law P (û.Θ i)))
        ≤ K * (SX + SY) := by
    intro F _ φ hφ i
    refine (meanSq_sub_le_of_isLipschitzW2 hφ (hvS.memLp_Θ i) (hû.memLp_Θ i)).trans ?_
    gcongr
    have h := meanSq_tripleMk_sub_le (P := P) (X₁ := v.X i.castSucc) (X₂ := û.X i.castSucc)
      (Y₁ := v.Y i.castSucc) (Y₂ := û.Y i.castSucc) (Z₁ := v.Z i) (Z₂ := û.Z i)
      ((hvS.X _).2.sub (hû.X _).2).1 ((hvS.Y _).2.sub (hû.Y _).2).1
    have hZ : meanSq P (fun ω => v.Z i ω - û.Z i ω) = 0 := by simp [hv, Tuple.auxiliary, meanSq]
    rw [hZ, add_zero, meanSq_sub_comm (v.X _), meanSq_sub_comm (v.Y _)] at h
    exact h.trans (add_le_add (hdX _) (hdY _))
  have hLt : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => h.1 t ht
  have ht : ∀ i : Fin N, gridTime T N i ∈ Set.Icc 0 T := fun i =>
    gridTime_mem_Icc hT.le hN i.2.le
  -- the sum
  have hNτ : (N : ℝ≥0∞) * ENNReal.ofReal τ = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [τ, stepSize]
    field_simp
  have hsum : ∑ i : Fin N,
        (meanSq P (fun ω => gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.f ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal τ
          + meanSq P (fun ω => gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.b ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal τ
          + meanSq P (fun ω => gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.σ ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal τ)
      ≤ 3 * ENNReal.ofReal T * K * E := by
    calc _ ≤ ∑ _i : Fin N, (K * (SX + SY) * ENNReal.ofReal τ + K * (SX + SY) * ENNReal.ofReal τ
            + K * (SX + SY) * ENNReal.ofReal τ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          · exact hlipΘ (fun ω => gen.f ω (gridTime T N i))
              ((hLt _ (ht i)).mono fun _ h => h.2.2) i
          · exact hlipΘ (fun ω => gen.b ω (gridTime T N i))
              ((hLt _ (ht i)).mono fun _ h => h.1) i
          · exact hlipΘ (fun ω => gen.σ ω (gridTime T N i))
              ((hLt _ (ht i)).mono fun _ h => h.2.1) i
      _ = 3 * ((N : ℝ≥0∞) * ENNReal.ofReal τ) * K * (SX + SY) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 3 * ENNReal.ofReal T * K * E := by rw [hNτ]; gcongr
  -- the terminal term
  have hXN : MemL2At P (𝓕 T) (û.X (Fin.last N)) := by
    have := hû.X (Fin.last N); rwa [gridTime_last hN] at this
  have hXN' : MemL2At P (𝓕 T) (v.X (Fin.last N)) := by
    have := hvS.X (Fin.last N); rwa [gridTime_last hN] at this
  have hgm : ∀ {X : Ω → Vec n}, MemL2At P (𝓕 T) X →
      AEStronglyMeasurable (fun ω => gen.g ω (X ω) (law P X)) P := fun {X} hX =>
    ((measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P X))
      (had.g _ (law_mem_P2 hX.2)) hX.1.measurable).mono (𝓕.le T) le_rfl).aestronglyMeasurable
  have hterm : meanSq P (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - v.Y (Fin.last N) ω) ≤ 2 * K * E + 4 * E + 4 * E := by
    have e : (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - v.Y (Fin.last N) ω) = fun ω =>
          (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
            - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))))
          + ((gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))) - û.Y (Fin.last N) ω)
            + (û.Y (Fin.last N) ω - v.Y (Fin.last N) ω)) := by
      funext ω; abel
    rw [e]
    refine (meanSq_add_le (U := fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
      - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))))
      ((hgm hXN').sub (hgm hXN))).trans ?_
    have h1 : meanSq P (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) ≤ K * E := by
      refine (meanSq_sub_le_of_isLipschitzW2 (hlip.ae.mono fun _ h => h.2) hXN'.2 hXN.2).trans ?_
      gcongr
      rw [meanSq_sub_comm]
      exact (hdX _).trans hSXE
    have h2 := meanSq_add_le (P := P)
      (U := fun ω => gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))
        - û.Y (Fin.last N) ω) (V := fun ω => û.Y (Fin.last N) ω - v.Y (Fin.last N) ω)
      ((hgm hXN).sub (hû.Y _).2.1)
    have h3 : meanSq P (fun ω => gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))
        - û.Y (Fin.last N) ω) ≤ E := by rw [meanSq_sub_comm]; exact hBE
    have h4 : meanSq P (fun ω => û.Y (Fin.last N) ω - v.Y (Fin.last N) ω) ≤ E :=
      (hdY _).trans hSYE
    calc _ ≤ 2 * (K * E) + 2 * (2 * E + 2 * E) :=
          add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right (h2.trans
            (add_le_add (mul_le_mul_right h3 2) (mul_le_mul_right h4 2))) 2)
      _ = 2 * K * E + 4 * E + 4 * E := by ring
  -- the right side of Proposition 2.1
  have hgap : auxGap P T N ξ₀ gen W û
      ≤ (9 + 2 * K + 3 * ENNReal.ofReal T * K) * E := by
    have h0 : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) ≤ E := by rw [meanSq_sub_comm]; exact hAE
    calc auxGap P T N ξ₀ gen W û ≤ E + (2 * K * E + 4 * E + 4 * E) + 3 * ENNReal.ofReal T * K * E :=
          add_le_add (add_le_add h0 hterm) hsum
      _ = (9 + 2 * K + 3 * ENNReal.ofReal T * K) * E := by ring
  -- the triangle inequality
  have htri : errorSq P T N û u ≤ 2 * (SX + SY) + 2 * errorSq P T N v u := by
    unfold errorSq
    have hXY : ∀ k : Fin (N + 1),
        meanSq P (fun ω => û.X k ω - u.X k ω) + meanSq P (fun ω => û.Y k ω - u.Y k ω)
          ≤ 2 * (SX + SY) + 2 * (meanSq P (fun ω => v.X k ω - u.X k ω)
            + meanSq P (fun ω => v.Y k ω - u.Y k ω)) := by
      intro k
      have ex : (fun ω => û.X k ω - u.X k ω)
          = fun ω => (û.X k ω - v.X k ω) + (v.X k ω - u.X k ω) := by funext ω; abel
      have ey : (fun ω => û.Y k ω - u.Y k ω)
          = fun ω => (û.Y k ω - v.Y k ω) + (v.Y k ω - u.Y k ω) := by funext ω; abel
      rw [ex, ey]
      calc _ ≤ (2 * meanSq P (fun ω => û.X k ω - v.X k ω)
              + 2 * meanSq P (fun ω => v.X k ω - u.X k ω))
            + (2 * meanSq P (fun ω => û.Y k ω - v.Y k ω)
              + 2 * meanSq P (fun ω => v.Y k ω - u.Y k ω)) :=
            add_le_add (meanSq_add_le ((hû.X k).2.sub (hvS.X k).2).1)
              (meanSq_add_le ((hû.Y k).2.sub (hvS.Y k).2).1)
        _ ≤ (2 * SX + 2 * meanSq P (fun ω => v.X k ω - u.X k ω))
            + (2 * SY + 2 * meanSq P (fun ω => v.Y k ω - u.Y k ω)) := by
            gcongr
            · exact hdX k
            · exact hdY k
        _ = _ := by ring
    set S := ⨆ k : Fin (N + 1), meanSq P (fun ω => v.X k ω - u.X k ω)
      + meanSq P (fun ω => v.Y k ω - u.Y k ω) with hS
    have hsup : (⨆ k : Fin (N + 1), meanSq P (fun ω => û.X k ω - u.X k ω)
        + meanSq P (fun ω => û.Y k ω - u.Y k ω)) ≤ 2 * (SX + SY) + 2 * S :=
      iSup_le fun k => (hXY k).trans (add_le_add le_rfl (mul_le_mul_right
        (le_iSup (fun k : Fin (N + 1) => meanSq P (fun ω => v.X k ω - u.X k ω)
          + meanSq P (fun ω => v.Y k ω - u.Y k ω)) k) 2))
    have hZ : ∀ i : Fin N, meanSq P (fun ω => û.Z i ω - u.Z i ω) =
        meanSq P (fun ω => v.Z i ω - u.Z i ω) := fun i => rfl
    have hM : meanSq P (fun ω => û.M (Fin.last N) ω - u.M (Fin.last N) ω) =
        meanSq P (fun ω => v.M (Fin.last N) ω - u.M (Fin.last N) ω) := rfl
    simp only [hZ, hM]
    set R := ∑ i : Fin N, meanSq P (fun ω => v.Z i ω - u.Z i ω) * ENNReal.ofReal (stepSize T N)
      + meanSq P (fun ω => v.M (Fin.last N) ω - u.M (Fin.last N) ω)
    calc _ ≤ (2 * (SX + SY) + 2 * S) + R := by
          rw [add_assoc _ _ (meanSq P _)]
          exact add_le_add hsup le_rfl
      _ ≤ 2 * (SX + SY) + 2 * (S + R) := by
          rw [add_assoc, mul_add 2 S R]
          refine add_le_add le_rfl (add_le_add le_rfl ?_)
          rw [two_mul]
          exact le_add_self
      _ = _ := by simp only [S, R, add_assoc]
  rw [errorSq_comm (P := P) v u] at htri
  calc errorSq P T N û u ≤ 2 * (SX + SY) + 2 * (ENNReal.ofReal C₀ * auxGap P T N ξ₀ gen W û) := by
        refine htri.trans ?_
        gcongr
    _ ≤ 2 * E + 2 * (ENNReal.ofReal C₀ * ((9 + 2 * K + 3 * ENNReal.ofReal T * K) * E)) := by
        gcongr
    _ = relConstENN C₀ T L * E := by
        simp only [relConstENN, hK]
        ring

end Reliability

end MVFBSDE
