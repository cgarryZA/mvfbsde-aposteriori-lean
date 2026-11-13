/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PartitionStabilityTheorem
import MVFBSDE.Reliability

/-!
# The auxiliary processes and the reliability of the estimator on a partition

The argument of Theorem 3.2 on a partition `0 = t_0 < ⋯ < t_N = T` of `[0, T]`. The auxiliary
processes of a tuple `û` of the solution space of the partition lie in that space when the
generator is adapted, and they solve (2.3) on the partition at `λ = 1` with the zero generator,
the initial value `X̂_0` and the sources `b, σ, f` at `(t_i, Θ̂_i, ℙ_{Θ̂_i})` and `η = Ȳ_N`. The
estimate of Proposition 2.1 on the partition between them and a solution of (2.1) then gives
the reliability bound.

* `Reliability.auxiliaryOn_inSNOn` is the membership of the auxiliary processes.
* `Reliability.estimatorOn_eq_auxEstimatorOn` writes the estimator with the auxiliary processes.
* `Reliability.errorSqOn_le_of_stab` passes from the estimate of Proposition 2.1 to the bound of
  Theorem 3.2, with the constant `Reliability.relConstENN C₀ T L` of the uniform grid.
* `Reliability.errorSqOn_le_estimatorOn` is Theorem 3.2 on a partition with small steps.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

namespace Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

lemma zero_sources_admissibleOn (P : Measure Ω) (𝓕 : Filtration ℝ m0) {T : ℝ}
    (π : Partition T N) : (0 : Sources Ω n m d N).AdmissibleOn P 𝓕 π :=
  ⟨fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩, ⟨stronglyMeasurable_const, MemLp.zero'⟩⟩

/-- A solution of (2.1) on a partition solves (2.3) on it with `λ = 1` and zero sources. -/
lemma solvesLambdaOn_one {P : Measure Ω} {T : ℝ} {π : Partition T N} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N}
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (h : SolvesSchemeOn P π ξ₀ gen W u) :
    SolvesLambdaOn P π G β₁ β₂ 1 ξ₀ gen 0 W u where
  forward i := (h.forward i).mono fun ω hω => by rw [hω]; simp
  backward i := (h.backward i).mono fun ω hω => by rw [hω]; simp
  initial := h.initial
  terminal := h.terminal.mono fun ω hω => by rw [hω]; simp

variable {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ} {π : Partition T N}
  {W : Fin (N + 1) → Ω → Vec d} {gen : Generator Ω n m d}

lemma auxiliaryOn_X_zero (u : Tuple Ω n m d N) : (u.auxiliaryOn P π gen W).X 0 = u.X 0 := by
  simp [Tuple.auxiliaryOn]

lemma auxiliaryOn_Y_zero (u : Tuple Ω n m d N) : (u.auxiliaryOn P π gen W).Y 0 = u.Y 0 := by
  simp [Tuple.auxiliaryOn]

lemma auxiliaryOn_X_succ (u : Tuple Ω n m d N) (i : Fin N) (ω : Ω) :
    (u.auxiliaryOn P π gen W).X i.succ ω = (u.auxiliaryOn P π gen W).X i.castSucc ω
      + (π.step i • gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
        + Mat.mulVec (gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
          (increment W i ω)) := by
  simp [Tuple.auxiliaryOn]

lemma auxiliaryOn_Y_succ (u : Tuple Ω n m d N) (i : Fin N) (ω : Ω) :
    (u.auxiliaryOn P π gen W).Y i.succ ω = (u.auxiliaryOn P π gen W).Y i.castSucc ω
      + (-(π.step i • gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
        + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω) := by
  simp [Tuple.auxiliaryOn]

variable [IsProbabilityMeasure P] {L : ℝ}

/-- A coefficient adapted, Lipschitz in the state and the law, and square integrable at
`(0, δ₀)`, taken along a tuple of the solution space of a partition at `t_j`, lies in
`L²(𝓕_{t_j})`. -/
lemma coef_memL2On {F : Type} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hφ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    (hL : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω t))
    (h0 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => φ ω t 0 (Measure.dirac 0))
    {u : Tuple Ω n m d N} (hu : InSNOn P 𝓕 π W u) (j : Fin N) :
    MemL2At P (𝓕 (π.t j.castSucc))
      fun ω => φ ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j)) := by
  have ht : π.t j.castSucc ∈ Set.Icc 0 T := π.t_mem_Icc _
  have hsm : StronglyMeasurable[𝓕 (π.t j.castSucc)]
      fun ω => φ ω (π.t j.castSucc) (u.Θ j ω) (law P (u.Θ j)) :=
    (measurable_comp_prodMk (φ := fun ω θ => φ ω (π.t j.castSucc) θ (law P (u.Θ j)))
      (hφ _ ht _ (law_mem_P2 (hu.memLp_Θ j))) (hu.stronglyMeasurable_Θ j).measurable
      ).stronglyMeasurable
  exact ⟨hsm, memLp_of_isLipschitzW2 (hL _ ht) (h0 _ ht).2 (hu.memLp_Θ j)
    (hsm.mono (𝓕.le _)).aestronglyMeasurable⟩

/-- `H ΔW_i ∈ L²(𝓕_{t_{i+1}})` for `H ∈ L²(𝓕_{t_i})`. -/
lemma mulVec_increment_memL2On (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N)
    {k : ℕ} {H : Ω → Mat k d} (hH : MemL2At P (𝓕 (π.t i.castSucc)) H) :
    MemL2At P (𝓕 (π.t i.succ)) fun ω => Mat.mulVec (H ω) (increment W i ω) :=
  ⟨continuous_mulVec.comp_stronglyMeasurable
      ((hH.1.mono (π.filtration_mono Fin.castSucc_lt_succ.le)).prodMk
        (hW.stronglyMeasurable_increment i)),
    memLp_mulVec_increment_on hW i hH.1 hH.2⟩

/-- The membership of the auxiliary processes in the solution space of a partition: for an
adapted generator with (H.1)(2) and (H.1)(3) and `û` in that space, so is `(X̄, Ȳ, Z̄, M̄)`. -/
theorem auxiliaryOn_inSNOn (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingaleOn P 𝓕 π W) {u : Tuple Ω n m d N} (hu : InSNOn P 𝓕 π W u) :
    InSNOn P 𝓕 π W (u.auxiliaryOn P π gen W) := by
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  have hmono : ∀ i : Fin N, 𝓕 (π.t i.castSucc) ≤ 𝓕 (π.t i.succ) := fun i =>
    π.filtration_mono Fin.castSucc_lt_succ.le
  have hτ : ∀ i : Fin N, ∀ {k : ℕ} {V : Ω → Vec k}, MemL2At P (𝓕 (π.t i.castSucc)) V →
      MemL2At P (𝓕 (π.t i.succ)) fun ω => π.step i • V ω := fun i _ _ hV =>
    (hV.mono' (hmono i)).const_smul _
  have hX : GridAdaptedL2On P 𝓕 π (u.auxiliaryOn P π gen W).X := by
    intro i
    induction i using Fin.induction with
    | zero => rw [auxiliaryOn_X_zero]; exact hu.X 0
    | succ i ih =>
      have e : (u.auxiliaryOn P π gen W).X i.succ = fun ω =>
          (u.auxiliaryOn P π gen W).X i.castSucc ω
            + (π.step i • gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
              + Mat.mulVec (gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
                (increment W i ω)) := funext (auxiliaryOn_X_succ u i)
      rw [e]
      exact (ih.mono' (hmono i)).add ((hτ i (coef_memL2On gen.b had.b hLb hci.b hu i)).add
        (mulVec_increment_memL2On hW i (coef_memL2On gen.σ had.σ hLσ hci.σ hu i)))
  have hY : GridAdaptedL2On P 𝓕 π (u.auxiliaryOn P π gen W).Y := by
    intro i
    induction i using Fin.induction with
    | zero => rw [auxiliaryOn_Y_zero]; exact hu.Y 0
    | succ i ih =>
      have e : (u.auxiliaryOn P π gen W).Y i.succ = fun ω =>
          (u.auxiliaryOn P π gen W).Y i.castSucc ω
            + (-(π.step i • gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
              + Mat.mulVec (u.Z i ω) (increment W i ω) + increment u.M i ω) :=
        funext (auxiliaryOn_Y_succ u i)
      rw [e]
      exact (ih.mono' (hmono i)).add ((((hτ i (coef_memL2On gen.f had.f hLf hci.f hu i)).neg).add
        (mulVec_increment_memL2On hW i (hu.Z i))).add
          ((hu.M i.succ).sub ((hu.M i.castSucc).mono' (hmono i))))
  exact ⟨hX, hY, hu.Z, hu.M, hu.M_zero, hu.martingale, hu.orthogonal⟩

/-- The sources with which the auxiliary processes solve (2.3) on a partition at `λ = 1` for
the zero generator. -/
def auxSourcesOn (P : Measure Ω) (π : Partition T N) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : Sources Ω n m d N where
  φ i ω := gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
  ψ i ω := gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
  γ i ω := gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))
  η := (u.auxiliaryOn P π gen W).Y (Fin.last N)

/-- The sources `auxSourcesOn` are admissible. -/
lemma auxSourcesOn_admissibleOn (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingaleOn P 𝓕 π W) {u : Tuple Ω n m d N} (hu : InSNOn P 𝓕 π W u) :
    (auxSourcesOn P π gen W u).AdmissibleOn P 𝓕 π := by
  have hLb : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).1
  have hLσ : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.1
  have hLf : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => (h.1 t ht).2.2
  refine ⟨fun i => coef_memL2On gen.b had.b hLb hci.b hu i,
    fun i => coef_memL2On gen.σ had.σ hLσ hci.σ hu i,
    fun i => coef_memL2On gen.f had.f hLf hci.f hu i, ?_⟩
  have := (auxiliaryOn_inSNOn had hlip hci hW hu).Y (Fin.last N)
  rwa [π.t_last] at this

omit [IsProbabilityMeasure P] in
/-- The auxiliary processes solve (2.3) on the partition at `λ = 1` with the zero generator,
the initial value `X̂_0` and the sources `auxSourcesOn`. -/
lemma auxiliaryOn_solvesLambdaOn (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (u : Tuple Ω n m d N) :
    SolvesLambdaOn P π G β₁ β₂ 1 (u.X 0) zeroGen (auxSourcesOn P π gen W u) W
      (u.auxiliaryOn P π gen W) where
  forward i := ae_of_all _ fun ω => by
    simp only [increment, auxiliaryOn_X_succ]
    simp [zeroGen, auxSourcesOn]
  backward i := ae_of_all _ fun ω => by
    simp only [increment, auxiliaryOn_Y_succ]
    simp [zeroGen, auxSourcesOn, Tuple.auxiliaryOn]
  initial := by rw [auxiliaryOn_X_zero]
  terminal := ae_of_all _ fun ω => by simp [zeroGen, auxSourcesOn]

omit [IsProbabilityMeasure P] in
lemma errorSqOn_comm (u v : Tuple Ω n m d N) : errorSqOn P π u v = errorSqOn P π v u := by
  unfold errorSqOn
  simp only [meanSq_sub_comm (u.X _), meanSq_sub_comm (u.Y _), meanSq_sub_comm (u.Z _),
    meanSq_sub_comm (u.M _)]

/-- The right side of Proposition 2.1 on a partition for the solution and the auxiliary
processes, with the steps `Δ_i` as weights. -/
def auxGapOn (P : Measure Ω) (π : Partition T N) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : ℝ≥0∞ :=
  let v := u.auxiliaryOn P π gen W
  meanSq P (fun ω => ξ₀ ω - u.X 0 ω)
    + meanSq P (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - v.Y (Fin.last N) ω)
    + ∑ i : Fin N,
        (meanSq P (fun ω => gen.f ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
            - gen.f ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))) * ENNReal.ofReal (π.step i)
          + meanSq P (fun ω => gen.b ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
            - gen.b ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i))) * ENNReal.ofReal (π.step i)
          + meanSq P (fun ω => gen.σ ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
            - gen.σ ω (π.t i.castSucc) (u.Θ i ω) (law P (u.Θ i)))
              * ENNReal.ofReal (π.step i))

/-- The four terms of the estimator on a partition written with the auxiliary processes. -/
def auxEstimatorOn (P : Measure Ω) (π : Partition T N) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (W : Fin (N + 1) → Ω → Vec d) (u : Tuple Ω n m d N) : ℝ≥0∞ :=
  meanSq P (fun ω => u.X 0 ω - ξ₀ ω)
    + meanSq P (fun ω => u.Y (Fin.last N) ω
        - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))))
    + (⨆ i : Fin N, meanSq P fun ω => u.X i.succ ω - (u.auxiliaryOn P π gen W).X i.succ ω)
    + (⨆ i : Fin N, meanSq P fun ω => u.Y i.succ ω - (u.auxiliaryOn P π gen W).Y i.succ ω)

omit [IsProbabilityMeasure P] in
/-- The estimator on a partition written with the auxiliary processes: for a tuple with
`M̂_0 = 0`, `ℰ_π(û)` is the sum of `𝔼|X̂_0 - ξ₀|²`, `𝔼|Ŷ_N - g(X̂_N, ℙ_{X̂_N})|²`,
`max_i 𝔼|X̂_{i+1} - X̄_{i+1}|²` and `max_i 𝔼|Ŷ_{i+1} - Ȳ_{i+1}|²`. -/
theorem estimatorOn_eq_auxEstimatorOn (ξ₀ : Ω → Vec n) {û : Tuple Ω n m d N}
    (hM0 : û.M 0 =ᵐ[P] 0) :
    estimatorOn P π ξ₀ gen W û = auxEstimatorOn P π ξ₀ gen W û := by
  set v := û.auxiliaryOn P π gen W with hv
  have hX : ∀ i : Fin N, ∀ ω, v.X i.succ ω = û.X 0 ω + ∑ j ∈ Finset.Iic i,
      (π.step j • gen.b ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
        + Mat.mulVec (gen.σ ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j)))
          (increment W j ω)) := by
    intro i ω
    have h := Fin.sum_Iic_sub i (fun k => v.X k ω)
    have h0 : v.X 0 ω = û.X 0 ω := by simp [hv, Tuple.auxiliaryOn]
    rw [h0] at h
    rw [eq_add_of_sub_eq' h.symm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp [hv, Tuple.auxiliaryOn]
  have hY : ∀ i : Fin N, ∀ ω, v.Y i.succ ω = û.Y 0 ω + ∑ j ∈ Finset.Iic i,
      (-(π.step j • gen.f ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j)))
        + Mat.mulVec (û.Z j ω) (increment W j ω) + increment û.M j ω) := by
    intro i ω
    have h := Fin.sum_Iic_sub i (fun k => v.Y k ω)
    have h0 : v.Y 0 ω = û.Y 0 ω := by simp [hv, Tuple.auxiliaryOn]
    rw [h0] at h
    rw [eq_add_of_sub_eq' h.symm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp [hv, Tuple.auxiliaryOn]
  have hXterm : ∀ i : Fin N, (meanSq P fun ω => û.X i.succ ω - û.X 0 ω
      - ∑ j ∈ Finset.Iic i,
          (π.step j • gen.b ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
            + Mat.mulVec (gen.σ ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j)))
              (increment W j ω)))
      = meanSq P fun ω => û.X i.succ ω - v.X i.succ ω := by
    intro i
    congr 1
    funext ω
    rw [hX i ω]
    abel
  have hYterm : ∀ i : Fin N, (meanSq P fun ω => û.Y i.succ ω - û.Y 0 ω
      + ∑ j ∈ Finset.Iic i,
          (π.step j • gen.f ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
            - Mat.mulVec (û.Z j ω) (increment W j ω))
      - û.M i.succ ω)
      = meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω := by
    intro i
    unfold meanSq
    refine lintegral_congr_ae ?_
    filter_upwards [hM0] with ω hω
    have hM : ∑ j ∈ Finset.Iic i, increment û.M j ω = û.M i.succ ω - û.M 0 ω :=
      Fin.sum_Iic_sub i (fun k => û.M k ω)
    rw [hY i ω]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hM, hω, Pi.zero_apply]
    abel_nf
  simp only [estimatorOn, hXterm, hYterm]
  rfl

/-- **From Proposition 2.1 to Theorem 3.2 on a partition.** If the error between a solution `u`
of (2.1) and the auxiliary processes of `û` is at most `C₀` times `auxGapOn`, then the error
between `û` and `u` is at most `relConstENN C₀ T L` times the four terms of the estimator. -/
theorem errorSqOn_le_of_stab (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingaleOn P 𝓕 π W) {ξ₀ : Ω → Vec n} {û u : Tuple Ω n m d N}
    (hû : InSNOn P 𝓕 π W û) {C₀ : ℝ}
    (hstab : errorSqOn P π u (û.auxiliaryOn P π gen W)
      ≤ ENNReal.ofReal C₀ * auxGapOn P π ξ₀ gen W û) :
    errorSqOn P π û u ≤ relConstENN C₀ T L * auxEstimatorOn P π ξ₀ gen W û := by
  set v := û.auxiliaryOn P π gen W with hv
  have hvS : InSNOn P 𝓕 π W v := auxiliaryOn_inSNOn had hlip hci hW hû
  set A := meanSq P (fun ω => û.X 0 ω - ξ₀ ω) with hA
  set B := meanSq P (fun ω => û.Y (Fin.last N) ω
      - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) with hB
  set SX := ⨆ i : Fin N, meanSq P fun ω => û.X i.succ ω - v.X i.succ ω with hSX
  set SY := ⨆ i : Fin N, meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω with hSY
  set K := ENNReal.ofReal (4 * L ^ 2) with hK
  have hEst : auxEstimatorOn P π ξ₀ gen W û = A + B + SX + SY := rfl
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
    | zero => simp [hv, auxiliaryOn_X_zero, meanSq]
    | succ i => exact le_iSup (fun i : Fin N => meanSq P fun ω => û.X i.succ ω - v.X i.succ ω) i
  have hdY : ∀ k : Fin (N + 1), meanSq P (fun ω => û.Y k ω - v.Y k ω) ≤ SY := by
    intro k
    induction k using Fin.cases with
    | zero => simp [hv, auxiliaryOn_Y_zero, meanSq]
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
    have hZ : meanSq P (fun ω => v.Z i ω - û.Z i ω) = 0 := by simp [hv, Tuple.auxiliaryOn, meanSq]
    rw [hZ, add_zero, meanSq_sub_comm (v.X _), meanSq_sub_comm (v.Y _)] at h
    exact h.trans (add_le_add (hdX _) (hdY _))
  have hLt : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => h.1 t ht
  have ht : ∀ i : Fin N, π.t i.castSucc ∈ Set.Icc 0 T := fun i =>
    π.t_mem_Icc _
  -- the sum
  have hsum : ∑ i : Fin N,
        (meanSq P (fun ω => gen.f ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
            - gen.f ω (π.t i.castSucc) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal (π.step i)
          + meanSq P (fun ω => gen.b ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
            - gen.b ω (π.t i.castSucc) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal (π.step i)
          + meanSq P (fun ω => gen.σ ω (π.t i.castSucc) (v.Θ i ω) (law P (v.Θ i))
            - gen.σ ω (π.t i.castSucc) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal (π.step i))
      ≤ 3 * ENNReal.ofReal T * K * E := by
    calc _ ≤ ∑ i : Fin N, (K * (SX + SY) * ENNReal.ofReal (π.step i)
            + K * (SX + SY) * ENNReal.ofReal (π.step i)
            + K * (SX + SY) * ENNReal.ofReal (π.step i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          · exact hlipΘ (fun ω => gen.f ω (π.t i.castSucc))
              ((hLt _ (ht i)).mono fun _ h => h.2.2) i
          · exact hlipΘ (fun ω => gen.b ω (π.t i.castSucc))
              ((hLt _ (ht i)).mono fun _ h => h.1) i
          · exact hlipΘ (fun ω => gen.σ ω (π.t i.castSucc))
              ((hLt _ (ht i)).mono fun _ h => h.2.1) i
      _ = 3 * (∑ i : Fin N, ENNReal.ofReal (π.step i)) * K * (SX + SY) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 3 * ENNReal.ofReal T * K * E := by rw [π.sum_ofReal_step]; gcongr
  -- the terminal term
  have hXN : MemL2At P (𝓕 T) (û.X (Fin.last N)) := by
    have := hû.X (Fin.last N); rwa [π.t_last] at this
  have hXN' : MemL2At P (𝓕 T) (v.X (Fin.last N)) := by
    have := hvS.X (Fin.last N); rwa [π.t_last] at this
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
  have hgap : auxGapOn P π ξ₀ gen W û
      ≤ (9 + 2 * K + 3 * ENNReal.ofReal T * K) * E := by
    have h0 : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) ≤ E := by rw [meanSq_sub_comm]; exact hAE
    calc auxGapOn P π ξ₀ gen W û ≤ E + (2 * K * E + 4 * E + 4 * E) + 3 * ENNReal.ofReal T * K * E :=
          add_le_add (add_le_add h0 hterm) hsum
      _ = (9 + 2 * K + 3 * ENNReal.ofReal T * K) * E := by ring
  -- the triangle inequality
  have htri : errorSqOn P π û u ≤ 2 * (SX + SY) + 2 * errorSqOn P π v u := by
    unfold errorSqOn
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
    set R := ∑ i : Fin N, meanSq P (fun ω => v.Z i ω - u.Z i ω) * ENNReal.ofReal (π.step i)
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
  rw [errorSqOn_comm (P := P) v u] at htri
  calc errorSqOn P π û u ≤ 2 * (SX + SY) + 2 * (ENNReal.ofReal C₀ * auxGapOn P π ξ₀ gen W û) := by
        refine htri.trans ?_
        gcongr
    _ ≤ 2 * E + 2 * (ENNReal.ofReal C₀ * ((9 + 2 * K + 3 * ENNReal.ofReal T * K) * E)) := by
        gcongr
    _ = relConstENN C₀ T L * E := by
        simp only [relConstENN, hK]
        ring

/-- **Theorem 3.2 on a partition with adapted coefficients.** Under (H.1) for an adapted
generator there are `C > 0` and `δ > 0` such that on every partition of `[0, T]` with all steps
at most `δ`, for every tuple `û` of its solution space and every solution `u` of (2.1) on it,
the error of `û` against `u` is at most `C` times the estimator. -/
theorem errorSqOn_le_estimatorOn (hT : 0 < T) {ξ₀ : Ω → Vec n} {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ : ℝ} (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted 𝓕 T) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ), 1 ≤ N → ∀ π : Partition T N,
      (∀ i : Fin N, π.step i ≤ δ) →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingaleOn P 𝓕 π W →
      ∀ û : Tuple Ω n m d N, InSNOn P 𝓕 π W û →
      ∀ u : Tuple Ω n m d N, IsSolutionOn P 𝓕 π ξ₀ gen W u →
        errorSqOn P π û u ≤ ENNReal.ofReal C * estimatorOn P π ξ₀ gen W û := by
  obtain ⟨τ₀, hτ₀, C₀, hC₀, H⟩ := StabOn.exists_step_const hT L hH.monotone.constants
  refine ⟨relConst (2 * C₀) T L, relConst_pos _ _ _, τ₀, hτ₀,
    fun N hN π hπ W hW û hû u hu => ?_⟩
  rw [ofReal_relConst, estimatorOn_eq_auxEstimatorOn ξ₀ hû.M_zero]
  refine errorSqOn_le_of_stab had hH.lipschitz hH.integrable.coeff hW hû ?_
  have hX0 : MemL2At P (𝓕 0) (û.X 0) := by
    have := hû.X 0; rwa [π.t_zero] at this
  refine (StabOn.errorSqOn_le_of_real hT hH had (zeroGen_isAdapted 𝓕 T) hN
    ⟨zero_le_one, le_rfl⟩ (zero_sources_admissibleOn P 𝓕 π)
    (auxSourcesOn_admissibleOn had hH.lipschitz hH.integrable.coeff hW hû)
    hH.integrable.init hX0 hW hu.1 (solvesLambdaOn_one G β₁ β₂ hu.2)
    (auxiliaryOn_inSNOn had hH.lipschitz hH.integrable.coeff hW hû)
    (auxiliaryOn_solvesLambdaOn G β₁ β₂ û) (by positivity) fun S => H S hπ).trans_eq ?_
  simp [auxGapOn, zeroGen, auxSourcesOn]

end Reliability

end MVFBSDE
