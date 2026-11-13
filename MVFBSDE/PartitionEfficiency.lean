/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Partition
import MVFBSDE.Efficiency

/-!
# The estimator is bounded by the error on a partition

The bound of the estimator by the error (Theorem 3.1) on an arbitrary partition
`0 = t_0 < ⋯ < t_N = T` of `[0, T]`: for a generator that is adapted and Lipschitz with
constant `L`, `estimatorOn π û ≤ C(T, L) · errorSqOn π û u` with the constant
`efficiencyConstant T L` of the uniform bound, for every partition `π`.

* `MVFBSDE.lintegral_norm_sum_mulVec_increment_sq_on` is the discrete Itô isometry
  `𝔼|∑_{j ≤ i} H_j ΔW_j|² = ∑_{j ≤ i} Δ_j 𝔼|H_j|²`.
* `MVFBSDE.meanSq_sum_smul_le` is the weighted Cauchy–Schwarz bound
  `𝔼|∑ a_j V_j|² ≤ (∑ a_j) ∑ a_j 𝔼|V_j|²`.
* `MVFBSDE.estimatorOn_le_errorSqOn` is the bound.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}
  {𝓕 : Filtration ℝ m0} {T : ℝ} {N : ℕ}

/-- The weighted Cauchy–Schwarz bound `𝔼|∑_{j ∈ s} a_j V_j|² ≤ (∑ a_j) ∑ a_j 𝔼|V_j|²` for
nonnegative weights `a_j`. -/
lemma meanSq_sum_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) {a : ι → ℝ} (ha : ∀ j ∈ s, 0 ≤ a j) {V : ι → Ω → E}
    (hV : ∀ j ∈ s, AEStronglyMeasurable (V j) P) :
    meanSq P (fun ω => ∑ j ∈ s, a j • V j ω)
      ≤ ENNReal.ofReal (∑ j ∈ s, a j) * ∑ j ∈ s, ENNReal.ofReal (a j) * meanSq P (V j) := by
  unfold meanSq
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum' _ fun j hj => ((hV j hj).enorm.pow_const 2).const_mul _,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have hA : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha
  have hreal : ‖∑ j ∈ s, a j • V j ω‖ ^ 2 ≤ (∑ j ∈ s, a j) * ∑ j ∈ s, a j * ‖V j ω‖ ^ 2 := by
    have h1 : ‖∑ j ∈ s, a j • V j ω‖ ≤ ∑ j ∈ s, a j * ‖V j ω‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha j hj)]
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun j => a j * ‖V j ω‖)
      (f := a) (g := fun j => a j * ‖V j ω‖ ^ 2) ha
      (fun j hj => mul_nonneg (ha j hj) (by positivity)) (fun j _ => le_of_eq (by ring))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  simp only [enorm_sq_eq_ofReal]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_sum_of_nonneg fun j hj =>
    mul_nonneg (ha j hj) (by positivity)]
  congr 1
  exact Finset.sum_congr rfl fun j hj => ENNReal.ofReal_mul (ha j hj)

namespace Partition

variable (π : Partition T N)

lemma step_nonneg (i : Fin N) : 0 ≤ π.step i := (π.step_pos i).le

/-- The partial sums of the steps are at most `T`. -/
lemma sum_step_le (s : Finset (Fin N)) : ∑ i ∈ s, π.step i ≤ T := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => π.step_nonneg i).trans_eq π.sum_step

lemma sum_ofReal_step : ∑ i : Fin N, ENNReal.ofReal (π.step i) = ENNReal.ofReal T := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => π.step_nonneg i, π.sum_step]

lemma filtration_mono {j k : Fin (N + 1)} (h : j ≤ k) : 𝓕 (π.t j) ≤ 𝓕 (π.t k) :=
  𝓕.mono (π.t_mono h)

end Partition

section Driver

variable {π : Partition T N} {W : Fin (N + 1) → Ω → Vec d}

/-- The increments of a driving martingale on a partition have conditional mean zero. -/
lemma IsDrivingMartingaleOn.condExp_increment [IsFiniteMeasure P]
    (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N) :
    P[increment W i | 𝓕 (π.t i.castSucc)] =ᵐ[P] 0 := by
  have h0 := hW.martingale.condExp_succ i
  have h1 : P[W i.castSucc | 𝓕 (π.t i.castSucc)] = W i.castSucc :=
    condExp_of_stronglyMeasurable (𝓕.le _) (hW.martingale.adapted i.castSucc)
      (hW.martingale.integrable _)
  have hsub := condExp_sub (m := 𝓕 (π.t i.castSucc)) (hW.martingale.integrable i.succ)
    (hW.martingale.integrable i.castSucc)
  have he : increment W i = W i.succ - W i.castSucc := rfl
  rw [he]
  filter_upwards [hsub, h0] with ω h2 h3
  rw [h2, Pi.sub_apply, h1, h3, Pi.zero_apply, sub_self]

lemma IsDrivingMartingaleOn.memLp_increment (hW : IsDrivingMartingaleOn P 𝓕 π W) (i : Fin N) :
    MemLp (increment W i) 2 P :=
  (hW.adaptedL2 i.succ).2.sub (hW.adaptedL2 i.castSucc).2

lemma IsDrivingMartingaleOn.stronglyMeasurable_increment (hW : IsDrivingMartingaleOn P 𝓕 π W)
    (i : Fin N) : StronglyMeasurable[𝓕 (π.t i.succ)] (increment W i) :=
  (hW.adaptedL2 i.succ).1.sub
    ((hW.adaptedL2 i.castSucc).1.mono (π.filtration_mono Fin.castSucc_lt_succ.le))

/-- **The discrete Itô isometry on a partition.** For `H_j ∈ ℝ^{k×d}` measurable for
`𝓕_{t_j}`, `𝔼|∑_{j ≤ i} H_j ΔW_j|² = ∑_{j ≤ i} Δ_j 𝔼|H_j|²` in `[0, ∞]`. -/
theorem lintegral_norm_sum_mulVec_increment_sq_on [IsFiniteMeasure P] {k : ℕ}
    (hW : IsDrivingMartingaleOn P 𝓕 π W) {H : Fin N → Ω → Mat k d}
    (hH : ∀ j : Fin N, StronglyMeasurable[𝓕 (π.t j.castSucc)] (H j)) (i : Fin N) :
    ∫⁻ ω, ‖∑ j ∈ Finset.Iic i, Mat.mulVec (H j ω) (increment W j ω)‖ₑ ^ 2 ∂P
      = ∑ j ∈ Finset.Iic i, ENNReal.ofReal (π.step j) * ∫⁻ ω, ‖H j ω‖ₑ ^ 2 ∂P := by
  set s : ℕ → Finset (Fin N) := fun k => Finset.univ.filter fun j => (j : ℕ) < k
  set τk : ℕ → ℝ := fun k => π.t ⟨min k N, by omega⟩ with hτk
  have hτmono : ∀ {a b : ℕ}, a ≤ b → 𝓕 (τk a) ≤ 𝓕 (τk b) := fun h =>
    𝓕.mono (π.t_mono (Fin.mk_le_mk.2 (min_le_min_right N h)))
  have key : ∀ k, StronglyMeasurable[𝓕 (τk k)]
        (fun ω => ∑ j ∈ s k, Mat.mulVec (H j ω) (increment W j ω)) ∧
      ∫⁻ ω, ‖∑ j ∈ s k, Mat.mulVec (H j ω) (increment W j ω)‖ₑ ^ 2 ∂P
        = ∑ j ∈ s k, ENNReal.ofReal (π.step j) * ∫⁻ ω, ‖H j ω‖ₑ ^ 2 ∂P := by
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
        have e0 : τk k = π.t j₀.castSucc := by
          simp only [τk]; congr 1; ext; simp [j₀]; omega
        have e1 : τk (k + 1) = π.t j₀.succ := by
          simp only [τk]; congr 1; ext; simp [j₀]; omega
        have hHj : StronglyMeasurable[𝓕 (τk k)] (H j₀) := by rw [e0]; exact hH j₀
        have hprod : StronglyMeasurable[𝓕 (τk (k + 1))]
            (fun ω => Mat.mulVec (H j₀ ω) (increment W j₀ ω)) :=
          continuous_mulVec.comp_stronglyMeasurable
            ((hHj.mono (hτmono (Nat.le_succ k))).prodMk
              (by rw [e1]; exact hW.stronglyMeasurable_increment j₀))
        refine ⟨hprod.add (ih.1.mono (hτmono (Nat.le_succ k))), ?_⟩
        have hmean := hW.condExp_increment j₀
        have hcov := hW.condCov j₀
        rw [← e0] at hmean hcov
        have h1 := lintegral_norm_add_mulVec_sq (P := P) (𝓕.le _) ih.1 hHj
          (hW.memLp_increment j₀) hmean (π.step_pos j₀).le hcov
        simp only [add_comm (Mat.mulVec _ _)]
        rw [h1, ih.2, add_comm]
      · have hs : s (k + 1) = s k := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; have := j.2; omega
          · intro h; omega
        rw [hs]
        exact ⟨ih.1.mono (hτmono (Nat.le_succ k)), ih.2⟩
  have hI : Finset.Iic i = s (i + 1) := by
    ext j
    simp only [Finset.mem_Iic, s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.le_iff_val_le_val]
    omega
  rw [hI]
  exact (key _).2

end Driver

section Martingale

variable {π : Partition T N} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

lemma IsGridMartingaleOn.sub {U V : Fin (N + 1) → Ω → E} (hU : IsGridMartingaleOn P 𝓕 π U)
    (hV : IsGridMartingaleOn P 𝓕 π V) :
    IsGridMartingaleOn P 𝓕 π fun i ω => U i ω - V i ω := by
  refine ⟨fun i => (hU.adapted i).sub (hV.adapted i), fun i => (hU.integrable i).sub
    (hV.integrable i), fun i => ?_⟩
  filter_upwards [condExp_sub (m := 𝓕 (π.t i.castSucc)) (hU.integrable i.succ)
    (hV.integrable i.succ), hU.condExp_succ i, hV.condExp_succ i] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h1
  change P[U i.succ - V i.succ | _] ω = _
  rw [h1, h2, h3]

/-- A martingale on the partition is the conditional expectation of its terminal value. -/
lemma IsGridMartingaleOn.condExp_last [IsFiniteMeasure P] {U : Fin (N + 1) → Ω → E}
    (hU : IsGridMartingaleOn P 𝓕 π U) (i : Fin (N + 1)) :
    P[U (Fin.last N) | 𝓕 (π.t i)] =ᵐ[P] U i := by
  suffices h : ∀ k (i : ℕ) (hi : i + k = N),
      P[U (Fin.last N) | 𝓕 (π.t ⟨i, by omega⟩)] =ᵐ[P] U ⟨i, by omega⟩ by
    exact h (N - i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    have : (⟨i, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp; omega)
    rw [this, condExp_of_stronglyMeasurable (𝓕.le _) (hU.adapted _) (hU.integrable _)]
  | succ k ih =>
    intro i hi
    have hi1 : i < N := by omega
    have h1 := ih (i + 1) (by omega)
    have h2 := hU.condExp_succ ⟨i, hi1⟩
    have hle : 𝓕 (π.t ⟨i, by omega⟩) ≤ 𝓕 (π.t ⟨i + 1, by omega⟩) :=
      π.filtration_mono (Fin.mk_le_mk.2 (Nat.le_succ i))
    have htower := condExp_condExp_of_le (μ := P) (f := U (Fin.last N)) hle (𝓕.le _)
    refine htower.symm.trans ((condExp_congr_ae h1).trans ?_)
    exact h2

/-- `𝔼|U_i|² ≤ 𝔼|U_N|²` for a martingale on the partition. -/
lemma IsGridMartingaleOn.meanSq_le_last [IsFiniteMeasure P] {U : Fin (N + 1) → Ω → E}
    (hU : IsGridMartingaleOn P 𝓕 π U) (i : Fin (N + 1)) :
    meanSq P (U i) ≤ meanSq P (U (Fin.last N)) := by
  rw [← meanSq_congr_ae (hU.condExp_last i), meanSq_eq_eLpNorm_sq, meanSq_eq_eLpNorm_sq]
  gcongr
  exact eLpNorm_condExp_le_eLpNorm _ one_le_two

end Martingale

section InSN

variable {π : Partition T N} {W : Fin (N + 1) → Ω → Vec d}

lemma InSNOn.memLp_Θ {u : Tuple Ω n m d N} (hu : InSNOn P 𝓕 π W u) (i : Fin N) :
    MemLp (u.Θ i) 2 P :=
  memLp_tripleMk (hu.X i.castSucc).2 (hu.Y i.castSucc).2 (hu.Z i).2

lemma InSNOn.stronglyMeasurable_Θ {u : Tuple Ω n m d N} (hu : InSNOn P 𝓕 π W u) (i : Fin N) :
    StronglyMeasurable[𝓕 (π.t i.castSucc)] (u.Θ i) :=
  stronglyMeasurable_tripleMk (hu.X i.castSucc).1 (hu.Y i.castSucc).1 (hu.Z i).1

end InSN

/-- **The bound of the estimator by the error on a partition.** For an adapted generator
satisfying (H.1)(2) with constant `L`, every partition `π` of `[0, T]`, every driving martingale
`W` on `π`, every `û` in the solution space of `π` and every solution `u` of (2.1) on `π`,
`ℰ_π(û) ≤ C(T, L) · Err_π(û, u)`. -/
theorem estimatorOn_le_errorSqOn [IsProbabilityMeasure P] {L : ℝ} {ξ₀ : Ω → Vec n}
    {gen : Generator Ω n m d} (hadapt : gen.IsAdapted 𝓕 T) (hlip : LipschitzH1 P T gen L)
    (π : Partition T N) {W : Fin (N + 1) → Ω → Vec d} (hW : IsDrivingMartingaleOn P 𝓕 π W)
    {û u : Tuple Ω n m d N} (hû : InSNOn P 𝓕 π W û) (hu : IsSolutionOn P 𝓕 π ξ₀ gen W u) :
    estimatorOn P π ξ₀ gen W û ≤ ENNReal.ofReal (efficiencyConstant T L) * errorSqOn P π û u := by
  obtain ⟨huS, hsol⟩ := hu
  set Δ := π.step with hΔdef
  have hΔ : ∀ j, 0 ≤ Δ j := π.step_nonneg
  set E := errorSqOn P π û u with hE
  set K := ENNReal.ofReal (4 * L ^ 2) with hK
  set T' := ENNReal.ofReal T with hT'
  set t : Fin N → ℝ := fun j => π.t j.castSucc with ht_def
  have ht : ∀ j : Fin N, t j ∈ Set.Icc 0 T := fun j => π.t_mem_Icc _
  -- the parts of the error
  have hEXY : ∀ i, meanSq P (fun ω => û.X i ω - u.X i ω) + meanSq P (fun ω => û.Y i ω - u.Y i ω)
      ≤ E := fun i => (le_iSup (fun i => meanSq P (fun ω => û.X i ω - u.X i ω)
        + meanSq P (fun ω => û.Y i ω - u.Y i ω)) i).trans (le_self_add.trans le_self_add)
  have hEX : ∀ i, meanSq P (fun ω => û.X i ω - u.X i ω) ≤ E := fun i =>
    le_self_add.trans (hEXY i)
  have hEY : ∀ i, meanSq P (fun ω => û.Y i ω - u.Y i ω) ≤ E := fun i =>
    le_add_self.trans (hEXY i)
  have hEZ : ∑ i : Fin N, meanSq P (fun ω => û.Z i ω - u.Z i ω) * ENNReal.ofReal (Δ i) ≤ E :=
    le_add_self.trans le_self_add
  have hEM : meanSq P (fun ω => û.M (Fin.last N) ω - u.M (Fin.last N) ω) ≤ E := le_add_self
  -- measurability
  have smX : ∀ (v : Tuple Ω n m d N), InSNOn P 𝓕 π W v → ∀ i, StronglyMeasurable (v.X i) :=
    fun v hv i => (hv.X i).1.mono (𝓕.le _)
  have smY : ∀ (v : Tuple Ω n m d N), InSNOn P 𝓕 π W v → ∀ i, StronglyMeasurable (v.Y i) :=
    fun v hv i => (hv.Y i).1.mono (𝓕.le _)
  have coefA : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology F] (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ s ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
        Measurable[(𝓕 s).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 s p.2 μ) →
      ∀ v : Tuple Ω n m d N, InSNOn P 𝓕 π W v → ∀ j : Fin N,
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
  have hSD : ∑ j : Fin N, ENNReal.ofReal (Δ j) * D j ≤ (T' + 1) * E := by
    calc ∑ j : Fin N, ENNReal.ofReal (Δ j) * D j
        ≤ ∑ j : Fin N, (ENNReal.ofReal (Δ j) * E
            + meanSq P (fun ω => û.Z j ω - u.Z j ω) * ENNReal.ofReal (Δ j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_mul_right (hDle j) _).trans ?_
          rw [mul_add, mul_comm (ENNReal.ofReal (Δ j)) (meanSq P _)]
          gcongr
          exact hEXY _
      _ = (∑ j : Fin N, ENNReal.ofReal (Δ j)) * E
            + ∑ j : Fin N, meanSq P (fun ω => û.Z j ω - u.Z j ω) * ENNReal.ofReal (Δ j) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ T' * E + E := by rw [π.sum_ofReal_step]; gcongr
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
      meanSq P (fun ω => ∑ j ∈ Finset.Iic i, Δ j • (φ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - φ ω (t j) (u.Θ j ω) (law P (u.Θ j)))) ≤ K * T' * ((T' + 1) * E) := by
    intro F _ _ _ _ _ φ hφm hφl i
    calc meanSq P (fun ω => ∑ j ∈ Finset.Iic i, Δ j • (φ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - φ ω (t j) (u.Θ j ω) (law P (u.Θ j))))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.Iic i, Δ j) * ∑ j ∈ Finset.Iic i,
            ENNReal.ofReal (Δ j) * meanSq P (fun ω => φ ω (t j) (û.Θ j ω) (law P (û.Θ j))
              - φ ω (t j) (u.Θ j ω) (law P (u.Θ j))) :=
          meanSq_sum_smul_le _ (fun j _ => hΔ j) fun j _ =>
            ((coefD φ hφm j).mono (𝓕.le _)).aestronglyMeasurable
      _ ≤ T' * ∑ j : Fin N, ENNReal.ofReal (Δ j) * (K * D j) := by
          gcongr
          · exact ENNReal.ofReal_le_ofReal (π.sum_step_le _)
          · refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
            refine Finset.sum_le_sum fun j _ => ?_
            gcongr
            exact hLip φ hφl j
      _ = K * T' * ∑ j : Fin N, ENNReal.ofReal (Δ j) * D j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ K * T' * ((T' + 1) * E) := by gcongr
  -- the sum of the martingale-type terms
  have hmart : ∀ {k : ℕ} (H : Fin N → Ω → Mat k d),
      (∀ j : Fin N, StronglyMeasurable[𝓕 (t j)] (H j)) → ∀ i : Fin N,
      meanSq P (fun ω => ∑ j ∈ Finset.Iic i, Mat.mulVec (H j ω) (increment W j ω))
        = ∑ j ∈ Finset.Iic i, ENNReal.ofReal (Δ j) * meanSq P (H j) :=
    fun H hH i => lintegral_norm_sum_mulVec_increment_sq_on hW hH i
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
          (π.step j • gen.b ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
            + Mat.mulVec (gen.σ ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j)))
              (increment W j ω)))
      ≤ (16 + 4 * K * T' * (T' + 1) + 2 * K * (T' + 1)) * E := by
    intro i
    have hae : (fun ω => û.X i.succ ω - û.X 0 ω
        - ∑ j ∈ Finset.Iic i,
            (π.step j • gen.b ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
              + Mat.mulVec (gen.σ ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j)))
                (increment W j ω))) =ᵐ[P]
        fun ω => ((û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω)
          - ∑ j ∈ Finset.Iic i, Δ j • (gen.b ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))))
          - ∑ j ∈ Finset.Iic i, Mat.mulVec (gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω) := by
      filter_upwards [hfwd] with ω hω
      have hs : u.X i.succ ω - u.X 0 ω = ∑ j ∈ Finset.Iic i,
          (Δ j • gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))
            + Mat.mulVec (gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω)) := by
        rw [← Fin.sum_Iic_sub i (fun k => u.X k ω)]
        exact Finset.sum_congr rfl fun j _ => hω j
      rw [eq_add_of_sub_eq' hs]
      simp only [smul_sub, Mat.mulVec_sub_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Δ, t]
      abel
    rw [meanSq_congr_ae hae]
    have hc := hdrift gen.b hadapt.b hLb i
    have he : meanSq P (fun ω => ∑ j ∈ Finset.Iic i,
        Mat.mulVec (gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j))
          - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j))) (increment W j ω))
        ≤ K * ((T' + 1) * E) := by
      rw [hmart _ (coefD gen.σ hadapt.σ) i]
      calc ∑ j ∈ Finset.Iic i, ENNReal.ofReal (Δ j) * meanSq P (fun ω =>
            gen.σ ω (t j) (û.Θ j ω) (law P (û.Θ j)) - gen.σ ω (t j) (u.Θ j ω) (law P (u.Θ j)))
          ≤ ∑ j : Fin N, ENNReal.ofReal (Δ j) * (K * D j) := by
            refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
            exact Finset.sum_le_sum fun j _ => by gcongr; exact hLip gen.σ hLσ j
        _ = K * ∑ j : Fin N, ENNReal.ofReal (Δ j) * D j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ K * ((T' + 1) * E) := by gcongr
    have hδX : StronglyMeasurable fun ω => (û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω) :=
      ((smX û hû _).sub (smX u huS _)).sub ((smX û hû _).sub (smX u huS _))
    have hsum : StronglyMeasurable fun ω => ∑ j ∈ Finset.Iic i, Δ j •
        (gen.b ω (t j) (û.Θ j ω) (law P (û.Θ j)) - gen.b ω (t j) (u.Θ j ω) (law P (u.Θ j))) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        ((coefD gen.b hadapt.b j).mono (𝓕.le _)).const_smul (Δ j)
    calc _ ≤ 2 * meanSq P (fun ω => (û.X i.succ ω - u.X i.succ ω) - (û.X 0 ω - u.X 0 ω)
          - ∑ j ∈ Finset.Iic i, Δ j • (gen.b ω (t j) (û.Θ j ω) (law P (û.Θ j))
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
          (π.step j • gen.f ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
            - Mat.mulVec (û.Z j ω) (increment W j ω))
      - û.M i.succ ω) ≤ (24 + 4 * K * T' * (T' + 1)) * E := by
    intro i
    have hae : (fun ω => û.Y i.succ ω - û.Y 0 ω
        + ∑ j ∈ Finset.Iic i,
            (π.step j • gen.f ω (π.t j.castSucc) (û.Θ j ω) (law P (û.Θ j))
              - Mat.mulVec (û.Z j ω) (increment W j ω))
        - û.M i.succ ω) =ᵐ[P]
        fun ω => ((û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω)
          + ∑ j ∈ Finset.Iic i, Δ j • (gen.f ω (t j) (û.Θ j ω) (law P (û.Θ j))
            - gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j))))
          - (∑ j ∈ Finset.Iic i, Mat.mulVec (û.Z j ω - u.Z j ω) (increment W j ω)
            + (û.M i.succ ω - u.M i.succ ω)) := by
      filter_upwards [hbwd, huS.M_zero] with ω hω hM0
      have hs : u.Y i.succ ω - u.Y 0 ω = ∑ j ∈ Finset.Iic i,
          (-(Δ j • gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j)))
            + Mat.mulVec (u.Z j ω) (increment W j ω) + increment u.M j ω) := by
        rw [← Fin.sum_Iic_sub i (fun k => u.Y k ω)]
        exact Finset.sum_congr rfl fun j _ => hω j
      have hM : ∑ j ∈ Finset.Iic i, increment u.M j ω = u.M i.succ ω - u.M 0 ω :=
        Fin.sum_Iic_sub i (fun k => u.M k ω)
      rw [eq_add_of_sub_eq' hs]
      simp only [smul_sub, Mat.mulVec_sub_left, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hM, hM0, Pi.zero_apply, Δ, t]
      abel
    rw [meanSq_congr_ae hae]
    have hc := hdrift gen.f hadapt.f hLf i
    have hδZ : ∀ j, StronglyMeasurable[𝓕 (t j)] fun ω => û.Z j ω - u.Z j ω := fun j =>
      (hû.Z j).1.sub (huS.Z j).1
    have he : meanSq P (fun ω => ∑ j ∈ Finset.Iic i,
        Mat.mulVec (û.Z j ω - u.Z j ω) (increment W j ω)) ≤ E := by
      rw [hmart (fun j ω => û.Z j ω - u.Z j ω) hδZ i]
      refine le_trans ?_ hEZ
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hMm : meanSq P (fun ω => û.M i.succ ω - u.M i.succ ω) ≤ E :=
      ((hû.martingale.sub huS.martingale).meanSq_le_last i.succ).trans hEM
    have hδY : StronglyMeasurable fun ω => (û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω) :=
      ((smY û hû _).sub (smY u huS _)).sub ((smY û hû _).sub (smY u huS _))
    have hsum : StronglyMeasurable fun ω => ∑ j ∈ Finset.Iic i, Δ j •
        (gen.f ω (t j) (û.Θ j ω) (law P (û.Θ j)) - gen.f ω (t j) (u.Θ j ω) (law P (u.Θ j))) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        ((coefD gen.f hadapt.f j).mono (𝓕.le _)).const_smul (Δ j)
    have hsumZ := smSum (fun j ω => û.Z j ω - u.Z j ω)
      (fun j => (hδZ j).mono (𝓕.le _)) i
    calc _ ≤ 2 * meanSq P (fun ω => (û.Y i.succ ω - u.Y i.succ ω) - (û.Y 0 ω - u.Y 0 ω)
          + ∑ j ∈ Finset.Iic i, Δ j • (gen.f ω (t j) (û.Θ j ω) (law P (û.Θ j))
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
  unfold estimatorOn
  calc _ ≤ E + (2 + 2 * K) * E + (16 + 4 * K * T' * (T' + 1) + 2 * K * (T' + 1)) * E
        + (24 + 4 * K * T' * (T' + 1)) * E := by
        gcongr
        · exact iSup_le h3
        · exact iSup_le h4
    _ = _ := by ring

end MVFBSDE
