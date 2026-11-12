/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Moments
import MVFBSDE.Estimator

/-!
# The estimator is bounded by the error

For a generator that is adapted and Lipschitz with constant `L`, the estimator
`ℰ_π(û)` of a tuple `û ∈ 𝒮_N` is at most `C(T, L)` times the squared error of `û` against any
solution of (2.1) on `π_N`, with the explicit constant `efficiencyConstant T L`.

* `MVFBSDE.efficiencyConstant T L` is the constant.
* `MVFBSDE.estimator_le_errorSq` is the bound.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

/-- The sum `1 + (2 + 2K) + (16 + 4K T (T + 1) + 2K (T + 1)) + (24 + 4K T (T + 1))`, with
`K = 4 L²`, in `[0, ∞)`: the constant of the bound of the estimator by the error. -/
def efficiencyConstantENN (T L : ℝ) : ℝ≥0∞ :=
  1 + (2 + 2 * ENNReal.ofReal (4 * L ^ 2))
    + (16 + 4 * ENNReal.ofReal (4 * L ^ 2) * ENNReal.ofReal T * (ENNReal.ofReal T + 1)
      + 2 * ENNReal.ofReal (4 * L ^ 2) * (ENNReal.ofReal T + 1))
    + (24 + 4 * ENNReal.ofReal (4 * L ^ 2) * ENNReal.ofReal T * (ENNReal.ofReal T + 1))

lemma efficiencyConstantENN_ne_top (T L : ℝ) : efficiencyConstantENN T L ≠ ∞ := by
  unfold efficiencyConstantENN
  simp [ENNReal.add_eq_top, ENNReal.mul_eq_top]

/-- The constant `efficiencyConstantENN T L` of the bound of the estimator by the error, as a
real number; it is a function of `T` and `L` only. -/
def efficiencyConstant (T L : ℝ) : ℝ := (efficiencyConstantENN T L).toReal

lemma ofReal_efficiencyConstant (T L : ℝ) :
    ENNReal.ofReal (efficiencyConstant T L) = efficiencyConstantENN T L :=
  ENNReal.ofReal_toReal (efficiencyConstantENN_ne_top T L)

lemma efficiencyConstant_pos (T L : ℝ) : 0 < efficiencyConstant T L := by
  refine ENNReal.toReal_pos ?_ (efficiencyConstantENN_ne_top T L)
  unfold efficiencyConstantENN
  exact ne_of_gt (lt_of_lt_of_le one_pos (le_self_add.trans (le_self_add.trans le_self_add)))

/-- Composition of a function measurable on `Ω × E` for `m' ⊗ 𝓑` with `ω ↦ (ω, X ω)`. -/
lemma measurable_comp_prodMk {m' : MeasurableSpace Ω} {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] {φ : Ω → E → F}
    (hφ : Measurable[m'.prod inferInstance] fun p : Ω × E => φ p.1 p.2) {X : Ω → E}
    (hX : Measurable[m'] X) : Measurable[m'] fun ω => φ ω (X ω) :=
  hφ.comp (measurable_id.prodMk hX)

/-- **The bound of the estimator by the error.** For an adapted generator satisfying
(H.1)(2) with constant `L`, every `N ≥ 1`, every driving martingale `W`, every `û ∈ 𝒮_N` and
every solution `u` of (2.1) on `π_N`, `ℰ_π(û) ≤ C(T, L) · Err(û, u)`. -/
theorem estimator_le_errorSq [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
    (hT : 0 < T) {L : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    (hadapt : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L) {N : ℕ} (hN : 1 ≤ N)
    {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingale P 𝓕 T N W)
    {û u : Tuple Ω n m d N} (hû : InSN P 𝓕 T N W û) (hu : IsSolution P 𝓕 T N ξ₀ gen W u) :
    estimator P T N ξ₀ gen W û ≤ ENNReal.ofReal (efficiencyConstant T L) * errorSq P T N û u := by
  obtain ⟨huS, hsol⟩ := hu
  set τ := stepSize T N with hτdef
  have hτ : 0 ≤ τ := stepSize_nonneg hT.le N
  have hNτ : (N : ℝ≥0∞) * ENNReal.ofReal τ = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [τ, stepSize]
    field_simp
  set E := errorSq P T N û u with hE
  set K := ENNReal.ofReal (4 * L ^ 2) with hK
  set T' := ENNReal.ofReal T with hT'
  set t : Fin N → ℝ := fun j => gridTime T N j with ht_def
  have ht : ∀ j : Fin N, t j ∈ Set.Icc 0 T := fun j => gridTime_mem_Icc hT.le hN j.2.le
  -- the parts of the error
  have hEXY : ∀ i, meanSq P (fun ω => û.X i ω - u.X i ω) + meanSq P (fun ω => û.Y i ω - u.Y i ω)
      ≤ E := fun i => (le_iSup (fun i => meanSq P (fun ω => û.X i ω - u.X i ω)
        + meanSq P (fun ω => û.Y i ω - u.Y i ω)) i).trans (le_self_add.trans le_self_add)
  have hEX : ∀ i, meanSq P (fun ω => û.X i ω - u.X i ω) ≤ E := fun i =>
    le_self_add.trans (hEXY i)
  have hEY : ∀ i, meanSq P (fun ω => û.Y i ω - u.Y i ω) ≤ E := fun i =>
    le_add_self.trans (hEXY i)
  have hEZ : ∑ i : Fin N, meanSq P (fun ω => û.Z i ω - u.Z i ω) * ENNReal.ofReal τ ≤ E :=
    le_add_self.trans le_self_add
  have hEM : meanSq P (fun ω => û.M (Fin.last N) ω - u.M (Fin.last N) ω) ≤ E := le_add_self
  -- measurability
  have smX : ∀ (v : Tuple Ω n m d N), InSN P 𝓕 T N W v → ∀ i, StronglyMeasurable (v.X i) :=
    fun v hv i => (hv.X i).1.mono (𝓕.le _)
  have smY : ∀ (v : Tuple Ω n m d N), InSN P 𝓕 T N W v → ∀ i, StronglyMeasurable (v.Y i) :=
    fun v hv i => (hv.Y i).1.mono (𝓕.le _)
  have smZ : ∀ (v : Tuple Ω n m d N), InSN P 𝓕 T N W v → ∀ i, StronglyMeasurable (v.Z i) :=
    fun v hv i => (hv.Z i).1.mono (𝓕.le _)
  have smM : ∀ (v : Tuple Ω n m d N), InSN P 𝓕 T N W v → ∀ i, StronglyMeasurable (v.M i) :=
    fun v hv i => (hv.M i).1.mono (𝓕.le _)
  have coefA : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology F] (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ s ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 s).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 s p.2 μ) →
      ∀ v : Tuple Ω n m d N, InSN P 𝓕 T N W v → ∀ j : Fin N,
        StronglyMeasurable[𝓕 (t j)] fun ω => φ ω (t j) (v.Θ j ω) (law P (v.Θ j)) := by
    intro F _ _ _ _ φ hφ v hv j
    exact (measurable_comp_prodMk (φ := fun ω θ => φ ω (t j) θ (law P (v.Θ j)))
      (hφ _ (ht j) _ (law_mem_P2 (hv.memLp_Θ j)))
      (hv.stronglyMeasurable_Θ j).measurable).stronglyMeasurable
  have coefD : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology F] (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ s ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 s).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 s p.2 μ) →
      ∀ j : Fin N, StronglyMeasurable[𝓕 (t j)] fun ω =>
        φ ω (t j) (û.Θ j ω) (law P (û.Θ j)) - φ ω (t j) (u.Θ j ω) (law P (u.Θ j)) :=
    fun φ hφ j => (coefA φ hφ û hû j).sub (coefA φ hφ u huS j)
  -- the second moments of the differences of the triples
  set D : Fin N → ℝ≥0∞ := fun j => meanSq P (fun ω => û.Θ j ω - u.Θ j ω) with hD
  have hDle : ∀ j, D j ≤ meanSq P (fun ω => û.X j.castSucc ω - u.X j.castSucc ω)
      + meanSq P (fun ω => û.Y j.castSucc ω - u.Y j.castSucc ω)
      + meanSq P (fun ω => û.Z j ω - u.Z j ω) := fun j =>
    meanSq_tripleMk_sub_le ((smX û hû _).sub (smX u huS _)).aestronglyMeasurable
      ((smY û hû _).sub (smY u huS _)).aestronglyMeasurable
  have hSD : ∑ j : Fin N, ENNReal.ofReal τ * D j ≤ (T' + 1) * E := by
    calc ∑ j : Fin N, ENNReal.ofReal τ * D j
        ≤ ∑ j : Fin N, (ENNReal.ofReal τ * E
            + meanSq P (fun ω => û.Z j ω - u.Z j ω) * ENNReal.ofReal τ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_mul_right (hDle j) _).trans ?_
          rw [mul_add, mul_comm (ENNReal.ofReal τ) (meanSq P _)]
          gcongr
          exact hEXY _
      _ = (N * ENNReal.ofReal τ) * E
            + ∑ j : Fin N, meanSq P (fun ω => û.Z j ω - u.Z j ω) * ENNReal.ofReal τ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
      _ ≤ T' * E + E := by rw [hNτ]; gcongr
      _ = (T' + 1) * E := by ring
  -- the Lipschitz bounds
  have hLip : ∀ {F : Type} [NormedAddCommGroup F]
      (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω (t j))) → ∀ j : Fin N,
        meanSq P (fun ω => φ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - φ ω (t j) (u.Θ j ω) (law P (u.Θ j))) ≤ K * D j :=
    fun φ h j => meanSq_sub_le_of_isLipschitzW2 (φ := fun ω => φ ω (t j)) (h j)
      (hû.memLp_Θ j) (huS.memLp_Θ j)
  have hLb : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω (t j)) := fun j =>
    hlip.ae.mono fun ω h => (h.1 _ (ht j)).1
  have hLσ : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.σ ω (t j)) := fun j =>
    hlip.ae.mono fun ω h => (h.1 _ (ht j)).2.1
  have hLf : ∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.f ω (t j)) := fun j =>
    hlip.ae.mono fun ω h => (h.1 _ (ht j)).2.2
  -- the sum of the drift-type terms
  have hdrift : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
      [BorelSpace F] [SecondCountableTopology F]
      (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ s ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 s).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 s p.2 μ) →
      (∀ j : Fin N, ∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω (t j))) → ∀ i : Fin N,
      meanSq P (fun ω => ∑ j ∈ Finset.Iic i, τ • (φ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - φ ω (t j) (u.Θ j ω) (law P (u.Θ j)))) ≤ K * T' * ((T' + 1) * E) := by
    intro F _ _ _ _ _ φ hφm hφl i
    calc meanSq P (fun ω => ∑ j ∈ Finset.Iic i, τ • (φ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - φ ω (t j) (u.Θ j ω) (law P (u.Θ j))))
        ≤ (Finset.Iic i).card * ∑ j ∈ Finset.Iic i, meanSq P (fun ω => τ •
            (φ ω (t j) (û.Θ j ω) (law P (û.Θ j)) - φ ω (t j) (u.Θ j ω) (law P (u.Θ j)))) :=
          meanSq_sum_le _ fun j _ =>
            (((coefD φ hφm j).mono (𝓕.le _)).const_smul τ).aestronglyMeasurable
      _ ≤ N * ∑ j : Fin N, ENNReal.ofReal (τ ^ 2) * (K * D j) := by
          gcongr
          · have := Finset.card_le_univ (Finset.Iic i)
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
          · refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
            refine Finset.sum_le_sum fun j _ => ?_
            rw [meanSq_smul]
            gcongr
            exact hLip φ hφl j
      _ = K * (N * ENNReal.ofReal τ) * ∑ j : Fin N, ENNReal.ofReal τ * D j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_pow hτ]
          ring
      _ ≤ K * T' * ((T' + 1) * E) := by rw [hNτ]; gcongr
  -- the sum of the martingale-type terms
  have hmart : ∀ {k : ℕ} (H : Fin N → Ω → Mat k d),
      (∀ j : Fin N, StronglyMeasurable[𝓕 (t j)] (H j)) → ∀ i : Fin N,
      meanSq P (fun ω => ∑ j ∈ Finset.Iic i, Mat.mulVec (H j ω) (increment W j ω))
        = ENNReal.ofReal τ * ∑ j ∈ Finset.Iic i, meanSq P (H j) :=
    fun H hH i => lintegral_norm_sum_mulVec_increment_sq hT.le hW hH i
  have smSum : ∀ {k : ℕ} (H : Fin N → Ω → Mat k d),
      (∀ j : Fin N, StronglyMeasurable (H j)) → ∀ i : Fin N,
      StronglyMeasurable (fun ω => ∑ j ∈ Finset.Iic i, Mat.mulVec (H j ω) (increment W j ω)) :=
    fun H hH i => Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      continuous_mulVec.comp_stronglyMeasurable ((hH j).prodMk
        (((hW.adaptedL2 j.succ).1.mono (𝓕.le _)).sub ((hW.adaptedL2 j.castSucc).1.mono
          (𝓕.le _))))
  have hfwd := ae_all_iff.2 hsol.forward
  have hbwd := ae_all_iff.2 hsol.backward
  -- the four terms of the estimator
  have h1 : meanSq P (fun ω => û.X 0 ω - ξ₀ ω) ≤ E := by
    rw [meanSq_congr_ae (hsol.initial.mono fun ω hω => by
      simp only; rw [← hω] : (fun ω => û.X 0 ω - ξ₀ ω) =ᵐ[P] fun ω => û.X 0 ω - u.X 0 ω)]
    exact hEX 0
  have h2 : meanSq P (fun ω => û.Y (Fin.last N) ω
      - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) ≤ (2 + 2 * K) * E := by
    have hae : (fun ω => û.Y (Fin.last N) ω
        - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) =ᵐ[P]
        fun ω => (û.Y (Fin.last N) ω - u.Y (Fin.last N) ω)
          - (gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))
            - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))) := by
      filter_upwards [hsol.terminal] with ω hω
      rw [hω]; abel
    have hg := meanSq_sub_le_of_isLipschitzW2 (φ := gen.g) (hlip.ae.mono fun ω h => h.2)
      (hû.X (Fin.last N)).2 (huS.X (Fin.last N)).2
    rw [meanSq_congr_ae hae]
    calc _ ≤ 2 * meanSq P (fun ω => û.Y (Fin.last N) ω - u.Y (Fin.last N) ω)
          + 2 * meanSq P (fun ω => gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))
            - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))) :=
          meanSq_sub_le ((smY û hû _).sub (smY u huS _)).aestronglyMeasurable
      _ ≤ 2 * E + 2 * (K * E) := by
          gcongr
          · exact hEY _
          · exact hg.trans (by gcongr; exact hEX _)
      _ = (2 + 2 * K) * E := by ring
  have h3 : ∀ i : Fin N, meanSq P (fun ω => û.X i.succ ω - û.X 0 ω
      - ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
            + Mat.mulVec (gen.σ ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j)))
              (increment W j ω)))
      ≤ (16 + 4 * K * T' * (T' + 1) + 2 * K * (T' + 1)) * E := by
    intro i
    have hae : (fun ω => û.X i.succ ω - û.X 0 ω
        - ∑ j ∈ Finset.Iic i,
            (stepSize T N • gen.b ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
              + Mat.mulVec (gen.σ ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j)))
                (increment W j ω))) =ᵐ[P]
        fun ω => ((û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω)
          - ∑ j ∈ Finset.Iic i, τ • (gen.b ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))))
          - ∑ j ∈ Finset.Iic i, Mat.mulVec (gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω) := by
      filter_upwards [hfwd] with ω hω
      have hs : u.X i.succ ω - u.X 0 ω = ∑ j ∈ Finset.Iic i,
          (τ • gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))
            + Mat.mulVec (gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω)) := by
        rw [← Fin.sum_Iic_sub i (fun k => u.X k ω)]
        exact Finset.sum_congr rfl fun j _ => hω j
      rw [eq_add_of_sub_eq' hs]
      simp only [smul_sub, Mat.mulVec_sub_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        τ, t]
      abel
    rw [meanSq_congr_ae hae]
    have hc := hdrift gen.b hadapt.b hLb i
    have he : meanSq P (fun ω => ∑ j ∈ Finset.Iic i,
        Mat.mulVec (gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω))
        ≤ K * ((T' + 1) * E) := by
      rw [hmart _ (coefD gen.σ hadapt.σ) i]
      calc ENNReal.ofReal τ * ∑ j ∈ Finset.Iic i, meanSq P (fun ω =>
            gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j)) - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j)))
          ≤ ENNReal.ofReal τ * ∑ j : Fin N, K * D j := by
            gcongr
            refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
            exact Finset.sum_le_sum fun j _ => hLip gen.σ hLσ j
        _ = K * ∑ j : Fin N, ENNReal.ofReal τ * D j := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ K * ((T' + 1) * E) := by gcongr
    have hδX : StronglyMeasurable fun ω => (û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω) :=
      ((smX û hû _).sub (smX u huS _)).sub ((smX û hû _).sub (smX u huS _))
    have hsum : StronglyMeasurable fun ω => ∑ j ∈ Finset.Iic i, τ •
        (gen.b ω (t j) (û.Θ j ω) (law P (û.Θ j)) - gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        ((coefD gen.b hadapt.b j).mono (𝓕.le _)).const_smul τ
    calc _ ≤ 2 * meanSq P (fun ω => (û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω)
          - ∑ j ∈ Finset.Iic i, τ • (gen.b ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))))
          + 2 * meanSq P (fun ω => ∑ j ∈ Finset.Iic i,
            Mat.mulVec (gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j))
              - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω)) :=
          meanSq_sub_le (hδX.sub hsum).aestronglyMeasurable
      _ ≤ 2 * (2 * meanSq P (fun ω => (û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω))
            + 2 * (K * T' * ((T' + 1) * E))) + 2 * (K * ((T' + 1) * E)) := by
          gcongr
          exact (meanSq_sub_le hδX.aestronglyMeasurable).trans (by gcongr)
      _ ≤ 2 * (2 * (2 * E + 2 * E) + 2 * (K * T' * ((T' + 1) * E)))
            + 2 * (K * ((T' + 1) * E)) := by
          gcongr
          refine (meanSq_sub_le ((smX û hû _).sub (smX u huS _)).aestronglyMeasurable).trans ?_
          gcongr <;> exact hEX _
      _ = (16 + 4 * K * T' * (T' + 1) + 2 * K * (T' + 1)) * E := by ring
  have h4 : ∀ i : Fin N, meanSq P (fun ω => û.Y i.succ ω - û.Y 0 ω
      + ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.f ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
            - Mat.mulVec (û.Z j ω) (increment W j ω))
      - û.M i.succ ω) ≤ (24 + 4 * K * T' * (T' + 1)) * E := by
    intro i
    have hae : (fun ω => û.Y i.succ ω - û.Y 0 ω
        + ∑ j ∈ Finset.Iic i,
            (stepSize T N • gen.f ω (gridTime T N j) (û.Θ j ω) (law P (û.Θ j))
              - Mat.mulVec (û.Z j ω) (increment W j ω))
        - û.M i.succ ω) =ᵐ[P]
        fun ω => ((û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω)
          + ∑ j ∈ Finset.Iic i, τ • (gen.f ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j))))
          - (∑ j ∈ Finset.Iic i, Mat.mulVec (û.Z j ω - u.Z j ω) (increment W j ω)
            + (û.M i.succ ω - u.M i.succ ω)) := by
      filter_upwards [hbwd, huS.M_zero] with ω hω hM0
      have hs : u.Y i.succ ω - u.Y 0 ω = ∑ j ∈ Finset.Iic i,
          (-(τ • gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j)))
            + Mat.mulVec (u.Z j ω) (increment W j ω) + increment u.M j ω) := by
        rw [← Fin.sum_Iic_sub i (fun k => u.Y k ω)]
        exact Finset.sum_congr rfl fun j _ => hω j
      have hM : ∑ j ∈ Finset.Iic i, increment u.M j ω = u.M i.succ ω - u.M 0 ω :=
        Fin.sum_Iic_sub i (fun k => u.M k ω)
      rw [eq_add_of_sub_eq' hs]
      simp only [smul_sub, Mat.mulVec_sub_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hM, hM0, Pi.zero_apply, τ, t]
      abel
    rw [meanSq_congr_ae hae]
    have hc := hdrift gen.f hadapt.f hLf i
    have hδZ : ∀ j, StronglyMeasurable[𝓕 (t j)] fun ω => û.Z j ω - u.Z j ω := fun j =>
      (hû.Z j).1.sub (huS.Z j).1
    have he : meanSq P (fun ω => ∑ j ∈ Finset.Iic i,
        Mat.mulVec (û.Z j ω - u.Z j ω) (increment W j ω)) ≤ E := by
      rw [hmart (fun j ω => û.Z j ω - u.Z j ω) hδZ i]
      refine le_trans ?_ hEZ
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hMm : meanSq P (fun ω => û.M i.succ ω - u.M i.succ ω) ≤ E :=
      ((hû.martingale.sub huS.martingale).meanSq_le_last hT.le i.succ).trans hEM
    have hδY : StronglyMeasurable fun ω => (û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω) :=
      ((smY û hû _).sub (smY u huS _)).sub ((smY û hû _).sub (smY u huS _))
    have hsum : StronglyMeasurable fun ω => ∑ j ∈ Finset.Iic i, τ •
        (gen.f ω (t j) (û.Θ j ω) (law P (û.Θ j)) - gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j))) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        ((coefD gen.f hadapt.f j).mono (𝓕.le _)).const_smul τ
    have hsumZ := smSum (fun j ω => û.Z j ω - u.Z j ω)
      (fun j => (hδZ j).mono (𝓕.le _)) i
    calc _ ≤ 2 * meanSq P (fun ω => (û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω)
          + ∑ j ∈ Finset.Iic i, τ • (gen.f ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j))))
          + 2 * meanSq P (fun ω => ∑ j ∈ Finset.Iic i,
            Mat.mulVec (û.Z j ω - u.Z j ω) (increment W j ω)
            + (û.M i.succ ω - u.M i.succ ω)) :=
          meanSq_sub_le (hδY.add hsum).aestronglyMeasurable
      _ ≤ 2 * (2 * meanSq P (fun ω => (û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω))
            + 2 * (K * T' * ((T' + 1) * E))) + 2 * (2 * E + 2 * E) := by
          gcongr
          · exact (meanSq_add_le hδY.aestronglyMeasurable).trans (by gcongr)
          · exact (meanSq_add_le hsumZ.aestronglyMeasurable).trans (by gcongr)
      _ ≤ 2 * (2 * (2 * E + 2 * E) + 2 * (K * T' * ((T' + 1) * E))) + 2 * (2 * E + 2 * E) := by
          gcongr
          refine (meanSq_sub_le ((smY û hû _).sub (smY u huS _)).aestronglyMeasurable).trans ?_
          gcongr <;> exact hEY _
      _ = (24 + 4 * K * T' * (T' + 1)) * E := by ring
  -- the constant
  have hC : ENNReal.ofReal (efficiencyConstant T L)
      = 1 + (2 + 2 * K) + (16 + 4 * K * T' * (T' + 1) + 2 * K * (T' + 1))
        + (24 + 4 * K * T' * (T' + 1)) := ofReal_efficiencyConstant T L
  rw [hC]
  unfold estimator
  calc _ ≤ E + (2 + 2 * K) * E + (16 + 4 * K * T' * (T' + 1) + 2 * K * (T' + 1)) * E
        + (24 + 4 * K * T' * (T' + 1)) * E := by
        gcongr
        · exact iSup_le h3
        · exact iSup_le h4
    _ = _ := by ring

end MVFBSDE
