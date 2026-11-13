/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4Witnesses
import MVFBSDE.Examples.FutureGrowth

/-!
# Coefficients that read a future Brownian increment

On a Brownian setting `S` in dimension one, with `B_t` the Brownian motion:

* `S.incSign s t = sgn⁺(B_t - B_s)`, the sign of an increment (`sgnPlus`, with `sgn⁺ 0 = 1`).
  For `0 ≤ s < t` it is measurable for `𝔽_t`, independent of `𝔽_s`, takes the value `1` with
  probability `1/2` and has mean `0`.
* `S.signWalk N`, the walk `W_k = √τ_N ∑_{j<k} sgn⁺(B_{t_{j+1}} - B_{t_j})` on `π_N` with
  `T = 1`, is a driving martingale for `𝔽` (`isDrivingMartingale_signWalk`): its increments are
  `±√τ_N`.
* `S.primeSign w` is a random field `c(ω, t)`, measurable jointly in `(ω, t)`, that reads at a
  time `t = j/p` (`p` prime, `0 < j < p`) the sign of the increment of `B` over `[j/p, (j+1)/p]`,
  multiplied by `w p j`, and vanishes at every other time. Since such a fraction determines `p`
  and `j` (`primeCell_div`), one field reads the increment of the current step on every grid
  `π_p` with `p` prime, at every grid time but `t_0 = 0` (`primeSign_mul_increment`). A field
  `c(·, t)` cannot do this on every grid `π_N`: the grid times of `π_N` belong to `π_{kN}`, whose
  steps shrink to `0`, and the filtration is right-continuous.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MVFBSDE

/-- The sign `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
def sgnPlus (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sgnPlus_sq (x : ℝ) : sgnPlus x ^ 2 = 1 := by unfold sgnPlus; split_ifs <;> norm_num

lemma abs_sgnPlus (x : ℝ) : |sgnPlus x| = 1 := by unfold sgnPlus; split_ifs <;> norm_num

lemma measurable_sgnPlus : Measurable sgnPlus :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- A centred Gaussian law of positive variance gives `[0, ∞)` the mass `1/2`. -/
lemma gaussianReal_Ici_zero {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v (Set.Ici 0) = 2⁻¹ := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) hv
  have hsym : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    have h : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    conv_rhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1
    ext x
    simp
  have hIoi : gaussianReal 0 v (Set.Ioi 0) = gaussianReal 0 v (Set.Ici 0) :=
    measure_congr Ioi_ae_eq_Ici
  have hsum : gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.disjoint_left.2 fun x h1 h2 =>
      absurd (lt_of_lt_of_le (Set.mem_Ioi.1 h2) (Set.mem_Iic.1 h1)) (lt_irrefl _))
      measurableSet_Ioi, Set.Iic_union_Ioi, measure_univ]
  rw [hsym, hIoi] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_two]; exact hsum)

/-- `sgn⁺` has mean `0` under a centred Gaussian law of positive variance. -/
lemma integral_sgnPlus_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, sgnPlus x ∂(gaussianReal 0 v) = 0 := by
  have h : sgnPlus = fun x => (Set.Ici (0 : ℝ)).indicator (fun _ => (2 : ℝ)) x - 1 := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [sgnPlus, hx]; norm_num
    · simp [sgnPlus, hx]
  rw [h, integral_sub ((integrable_const 2).indicator measurableSet_Ici) (integrable_const 1),
    integral_indicator_const _ measurableSet_Ici, integral_const]
  simp [Measure.real, gaussianReal_Ici_zero hv]

/-- A function on `ℝ` that is constant off a countable set is measurable. -/
lemma measurable_of_eq_off_countable {β : Type*} [MeasurableSpace β] {f : ℝ → β} {s : Set ℝ}
    (hs : s.Countable) (b : β) (hf : ∀ t ∉ s, f t = b) : Measurable f := by
  intro U _
  have h : f ⁻¹' U = (f ⁻¹' U ∩ s) ∪ {t | t ∉ s ∧ b ∈ U} := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht, hf]
  rw [h]
  refine (hs.mono Set.inter_subset_right).measurableSet.union ?_
  by_cases hb : b ∈ U
  · have h' : {t | t ∉ s ∧ b ∈ U} = sᶜ := by ext; simp [hb]
    rw [h']
    exact hs.measurableSet.compl
  · simp [hb]

/-! ### Prime cells -/

/-- A pair `(p, j)` with `p` prime and `0 < j < p`: the grid time `j/p` of `π_p`, other than
`0` and `1`. -/
def IsPrimeCell (q : ℕ × ℕ) : Prop := q.1.Prime ∧ 0 < q.2 ∧ q.2 < q.1

/-- A fraction `j/p` with `p` prime and `0 < j < p` determines `p` and `j`. -/
lemma isPrimeCell_unique {p j p' j' : ℕ} (h : IsPrimeCell (p, j)) (h' : IsPrimeCell (p', j'))
    (heq : (j : ℝ) / p = j' / p') : p = p' ∧ j = j' := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have hp' : (p' : ℝ) ≠ 0 := by exact_mod_cast h'.1.ne_zero
  have hn : j * p' = j' * p := by
    rw [div_eq_div_iff hp hp'] at heq
    exact_mod_cast heq
  have hdvd : p ∣ j * p' := ⟨j', by rw [hn]; ring⟩
  rcases (Nat.Prime.dvd_mul h.1).1 hdvd with hj | hpp
  · exact absurd (Nat.le_of_dvd h.2.1 hj) (not_le.2 h.2.2)
  · have hpe : p = p' := (Nat.prime_dvd_prime_iff_eq h.1 h'.1).1 hpp
    subst hpe
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right h.1.pos hn⟩

open Classical in
/-- The prime cell `(p, j)` with `t = j/p`, and `(0, 0)` when there is none. -/
def primeCell (t : ℝ) : ℕ × ℕ :=
  if h : ∃ q : ℕ × ℕ, IsPrimeCell q ∧ t = q.2 / q.1 then h.choose else (0, 0)

lemma primeCell_div {p j : ℕ} (h : IsPrimeCell (p, j)) : primeCell ((j : ℝ) / p) = (p, j) := by
  have hex : ∃ q : ℕ × ℕ, IsPrimeCell q ∧ ((j : ℝ) / p) = q.2 / q.1 := ⟨(p, j), h, rfl⟩
  unfold primeCell
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  obtain ⟨e1, e2⟩ := isPrimeCell_unique h (q := hex.choose) h1 h2
  exact Prod.ext e1.symm e2.symm
where
  /-- The uniqueness lemma for a pair given as one variable. -/
  isPrimeCell_unique {p j : ℕ} (h : IsPrimeCell (p, j)) {q : ℕ × ℕ} (hq : IsPrimeCell q)
      (heq : (j : ℝ) / p = q.2 / q.1) : p = q.1 ∧ j = q.2 :=
    MVFBSDE.isPrimeCell_unique (p' := q.1) (j' := q.2) h hq heq

lemma not_isPrimeCell_zero : ¬ IsPrimeCell (0, 0) := fun h => Nat.not_prime_zero h.1

lemma primeCell_zero : primeCell 0 = (0, 0) := by
  unfold primeCell
  rw [dif_neg]
  rintro ⟨q, hq, h0⟩
  have h1 : (0 : ℝ) < q.2 := by exact_mod_cast hq.2.1
  have h2 : (0 : ℝ) < q.1 := by exact_mod_cast hq.1.pos
  have : (0 : ℝ) < q.2 / q.1 := div_pos h1 h2
  linarith

lemma measurable_primeCell : Measurable primeCell := by
  refine measurable_of_eq_off_countable (Set.countable_range fun q : ℕ × ℕ => (q.2 : ℝ) / q.1)
    (0, 0) fun t ht => ?_
  unfold primeCell
  rw [dif_neg]
  rintro ⟨q, -, rfl⟩
  exact ht ⟨q, rfl⟩

lemma gridTime_one_eq_div (N j : ℕ) : gridTime 1 N j = (j : ℝ) / N := by
  simp [gridTime, stepSize, div_eq_mul_inv]

lemma gridTime_one_monotone {N j k : ℕ} (h : j ≤ k) : gridTime 1 N j ≤ gridTime 1 N k :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (stepSize_nonneg zero_le_one N)

lemma gridTime_one_lt_succ' {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    gridTime 1 N j < gridTime 1 N (j + 1) := by
  have hτ : 0 < stepSize 1 N := div_pos one_pos (by exact_mod_cast hN)
  simp only [gridTime, Nat.cast_add, Nat.cast_one]
  nlinarith

lemma gridTime_one_nonneg (N j : ℕ) : 0 ≤ gridTime 1 N j :=
  mul_nonneg (Nat.cast_nonneg _) (stepSize_nonneg zero_le_one N)

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The Brownian motion `B_t` of a setting in dimension one. -/
def B (t : ℝ) : Ω → ℝ := (S.motion.W 0).W t

/-- The sign `sgn⁺(B_t - B_s)` of an increment. -/
def incSign (s t : ℝ) (ω : Ω) : ℝ := sgnPlus (S.B t ω - S.B s ω)

lemma measurable_B (t : ℝ) : Measurable (S.B t) := (S.motion.W 0).measurable_eval t

lemma measurable_incSign (s t : ℝ) : Measurable (S.incSign s t) :=
  measurable_sgnPlus.comp ((S.measurable_B t).sub (S.measurable_B s))

lemma measurable_incSign_filtration {s t : ℝ} (hst : s ≤ t) :
    Measurable[S.filtration t] (S.incSign s t) :=
  measurable_sgnPlus.comp (((S.isBrownianFiltration 0).measurable t).sub
    (((S.isBrownianFiltration 0).measurable s).mono (S.filtration.mono hst) le_rfl))

lemma abs_incSign (s t : ℝ) (ω : Ω) : |S.incSign s t ω| = 1 := abs_sgnPlus _

lemma incSign_sq (s t : ℝ) (ω : Ω) : S.incSign s t ω ^ 2 = 1 := sgnPlus_sq _

/-- The σ-algebra of the increment `B_t - B_s`. -/
abbrev incSigma (s t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => S.B t ω - S.B s ω) inferInstance

lemma incSigma_le (s t : ℝ) : S.incSigma s t ≤ ‹MeasurableSpace Ω› :=
  ((S.measurable_B t).sub (S.measurable_B s)).comap_le

lemma measurable_incSign_incSigma (s t : ℝ) : Measurable[S.incSigma s t] (S.incSign s t) :=
  measurable_sgnPlus.comp (comap_measurable _)

lemma indep_incSigma {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Indep (S.incSigma s t) (S.filtration s) P :=
  ((S.isBrownianFiltration 0).indep hs hst).symm

lemma map_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    P.map (fun ω => S.B t ω - S.B s ω) = gaussianReal 0 ⟨t - s, by linarith⟩ :=
  (S.motion.W 0).increment_gaussian hs hst

lemma var_ne_zero {s t : ℝ} (hst : s < t) : (⟨t - s, by linarith⟩ : ℝ≥0) ≠ 0 := by
  intro h
  rw [Subtype.ext_iff] at h
  change t - s = 0 at h
  linarith

/-- `𝔼 sgn⁺(B_t - B_s) = 0` for `0 ≤ s < t`. -/
lemma integral_incSign {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : ∫ ω, S.incSign s t ω ∂P = 0 := by
  have hm : Measurable fun ω => S.B t ω - S.B s ω := (S.measurable_B t).sub (S.measurable_B s)
  rw [show (∫ ω, S.incSign s t ω ∂P) = ∫ x, sgnPlus x ∂(P.map fun ω => S.B t ω - S.B s ω) from
    (integral_map hm.aemeasurable measurable_sgnPlus.aestronglyMeasurable).symm,
    S.map_increment hs hst]
  exact integral_sgnPlus_gaussianReal (var_ne_zero hst)

/-- `ℙ(B_t - B_s ≥ 0) = 1/2` for `0 ≤ s < t`. -/
lemma measure_increment_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    P ((fun ω => S.B t ω - S.B s ω) ⁻¹' Set.Ici 0) = 2⁻¹ := by
  have hm : Measurable fun ω => S.B t ω - S.B s ω := (S.measurable_B t).sub (S.measurable_B s)
  rw [← Measure.map_apply hm measurableSet_Ici, S.map_increment hs hst]
  exact gaussianReal_Ici_zero (var_ne_zero hst)

lemma integrable_incSign (s t : ℝ) : Integrable (S.incSign s t) P :=
  Integrable.of_bound (S.measurable_incSign s t).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, S.abs_incSign])

/-- For `0 ≤ u ≤ s < t`, `sgn⁺(B_t - B_s)` is almost surely equal to no function measurable for
`𝔽_u`: it is independent of `𝔽_s` and takes each of its two values with probability `1/2`. -/
theorem not_aeEq_incSign {s t u : ℝ} (hs : 0 ≤ s) (hst : s < t) (hu : u ≤ s) {F : Ω → ℝ}
    (hF : Measurable[S.filtration u] F) : ¬ S.incSign s t =ᵐ[P] F := by
  intro hae
  set A : Set Ω := (fun ω => S.B t ω - S.B s ω) ⁻¹' Set.Ici 0
  set C : Set Ω := {ω | 0 < F ω}
  have hA : MeasurableSet[S.incSigma s t] A := ⟨Set.Ici 0, measurableSet_Ici, rfl⟩
  have hC : MeasurableSet[S.filtration s] C :=
    S.filtration.mono hu _ (measurableSet_lt measurable_const hF)
  have hAC : A =ᵐ[P] C := hae.mono fun ω hω => by
    change (0 ≤ S.B t ω - S.B s ω) = (0 < F ω)
    rw [← hω]
    unfold incSign sgnPlus
    by_cases h : 0 ≤ S.B t ω - S.B s ω <;> simp [h]
  have hind := (Indep_iff _ _ _).1 (S.indep_incSigma hs hst) A C hA hC
  have hAm : P A = 2⁻¹ := S.measure_increment_nonneg hs hst
  have hinter : P (A ∩ C) = P A := by
    refine measure_congr ?_
    have := (ae_eq_refl A).inter hAC.symm
    simpa using this
  rw [hinter, ← measure_congr hAC, hAm] at hind
  have h := congrArg ENNReal.toReal hind
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at h
  norm_num at h

/-! ### The sign walk -/

/-- The walk `W_k = √τ_N ∑_{j<k} sgn⁺(B_{t_{j+1}} - B_{t_j})` on `π_N`, `T = 1`. -/
def signWalk (N : ℕ) (k : Fin (N + 1)) (ω : Ω) : Vec 1 :=
  EuclideanSpace.single 0 (Real.sqrt (stepSize 1 N) *
    ∑ j ∈ Finset.range k, S.incSign (gridTime 1 N j) (gridTime 1 N (j + 1)) ω)

lemma signWalk_eq_smul (N : ℕ) (k : Fin (N + 1)) (ω : Ω) :
    S.signWalk N k ω = (Real.sqrt (stepSize 1 N) *
      ∑ j ∈ Finset.range k, S.incSign (gridTime 1 N j) (gridTime 1 N (j + 1)) ω)
        • EuclideanSpace.single 0 1 :=
  single_zero_eq_smul _

lemma stronglyMeasurable_signWalk (N : ℕ) (k : Fin (N + 1)) :
    StronglyMeasurable[S.filtration (gridTime 1 N k)] (S.signWalk N k) := by
  rw [show S.signWalk N k = _ from funext (S.signWalk_eq_smul N k)]
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.smul_const (Measurable.const_mul ?_ _) _
  refine Finset.measurable_sum _ fun j hj => ?_
  have hjk : j + 1 ≤ (k : ℕ) := Finset.mem_range.1 hj
  exact (S.measurable_incSign_filtration (gridTime_one_monotone (Nat.le_succ j))).mono
    (S.filtration.mono (gridTime_one_monotone hjk)) le_rfl

lemma norm_signWalk_le (N : ℕ) (k : Fin (N + 1)) (ω : Ω) :
    ‖S.signWalk N k ω‖ ≤ Real.sqrt (stepSize 1 N) * k := by
  rw [signWalk, PiLp.norm_single, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  simp [Real.norm_eq_abs, S.abs_incSign]

lemma memLp_signWalk (N : ℕ) (k : Fin (N + 1)) (p : ℝ≥0∞) : MemLp (S.signWalk N k) p P :=
  MemLp.of_bound ((S.stronglyMeasurable_signWalk N k).mono
      (S.filtration.le _)).aestronglyMeasurable
    _ (Filter.Eventually.of_forall (S.norm_signWalk_le N k))

/-- The increment `ΔW_i` of the sign walk is `√τ_N sgn⁺(B_{t_{i+1}} - B_{t_i})`. -/
lemma increment_signWalk (N : ℕ) (i : Fin N) :
    increment (S.signWalk N) i = fun ω =>
      (Real.sqrt (stepSize 1 N) * S.incSign (gridTime 1 N i) (gridTime 1 N (i + 1)) ω)
        • EuclideanSpace.single 0 1 := by
  funext ω
  simp only [increment_apply, signWalk_eq_smul, Fin.val_succ, Fin.val_castSucc,
    Finset.sum_range_succ, ← sub_smul]
  congr 1
  ring

/-- The sign walk is a driving martingale on `π_N` for `𝔽`. -/
theorem isDrivingMartingale_signWalk {N : ℕ} (hN : 1 ≤ N) :
    IsDrivingMartingale P S.filtration 1 N (S.signWalk N) := by
  have hτ : 0 ≤ stepSize 1 N := stepSize_nonneg zero_le_one N
  have hmart : IsGridMartingale P S.filtration 1 N (S.signWalk N) := by
    refine ⟨S.stronglyMeasurable_signWalk N, fun k => (S.memLp_signWalk N k 1).integrable
      le_rfl, fun i => ?_⟩
    set s := gridTime 1 N (i : ℕ)
    set t := gridTime 1 N ((i : ℕ) + 1)
    have hs : 0 ≤ s := gridTime_one_nonneg N _
    have hst : s < t := gridTime_one_lt_succ' hN _
    set D : Ω → Vec 1 := fun ω =>
      (Real.sqrt (stepSize 1 N) * S.incSign s t ω) • EuclideanSpace.single 0 1
    have hsplit : S.signWalk N i.succ = S.signWalk N i.castSucc + D := by
      funext ω
      have := congrFun (S.increment_signWalk N i) ω
      simp only [increment_apply] at this
      simp only [Pi.add_apply, D, s, t, ← this, add_sub_cancel]
    have hDm : StronglyMeasurable[S.incSigma s t] D :=
      ((S.measurable_incSign_incSigma s t).const_mul _ |>.smul_const _).stronglyMeasurable
    have hDi : Integrable D P := ((S.integrable_incSign s t).const_mul _).smul_const _
    have hD0 : ∫ ω, D ω ∂P = 0 := by
      simp only [D]
      rw [integral_smul_const, integral_const_mul, S.integral_incSign hs hst]
      simp
    have hcD := condExp_indep_eq (S.incSigma_le s t) (S.filtration.le s) hDm
      (S.indep_incSigma hs hst)
    rw [hD0] at hcD
    rw [hsplit]
    have hW : P[S.signWalk N i.castSucc | S.filtration (gridTime 1 N i)] =
        S.signWalk N i.castSucc :=
      condExp_of_stronglyMeasurable (S.filtration.le _)
        (S.stronglyMeasurable_signWalk N i.castSucc)
        ((S.memLp_signWalk N _ 1).integrable le_rfl)
    filter_upwards [condExp_add ((S.memLp_signWalk N _ 1).integrable le_rfl) hDi
      (S.filtration (gridTime 1 N i)), hcD] with ω h1 h2
    rw [h1, Pi.add_apply, hW, h2, add_zero]
  refine ⟨fun k => ⟨S.stronglyMeasurable_signWalk N k, S.memLp_signWalk N k 2⟩, hmart,
    fun i => ?_⟩
  have hconst : (fun ω => Mat.outer (increment (S.signWalk N) i ω)
      (increment (S.signWalk N) i ω)) = fun _ => stepSize 1 N • Mat.identity 1 := by
    funext ω
    rw [S.increment_signWalk]
    ext ⟨a, b⟩
    fin_cases a; fin_cases b
    simp [Mat.outer_apply, Mat.identity]
    have h1 := S.incSign_sq (gridTime 1 N i) (gridTime 1 N (i + 1)) ω
    have h2 := Real.sq_sqrt hτ
    linear_combination (Real.sqrt (stepSize 1 N)) ^ 2 * h1 + h2
  rw [hconst, condExp_const (S.filtration.le _)]

/-! ### A field reading the current increment on the prime grids -/

open Classical in
/-- On a prime cell `(p, j)`, `w p j` times the sign of the increment of `B` over
`[j/p, (j+1)/p]`; `0` elsewhere. -/
def cellSign (w : ℕ → ℕ → ℝ) (ω : Ω) (q : ℕ × ℕ) : ℝ :=
  if IsPrimeCell q then w q.1 q.2 * S.incSign ((q.2 : ℝ) / q.1) (((q.2 : ℝ) + 1) / q.1) ω
  else 0

/-- The field `c(ω, t)`: at `t = j/p` (`p` prime, `0 < j < p`) the value `w p j ·
sgn⁺(B_{(j+1)/p} - B_{j/p})`, and `0` at every other time. -/
def primeSign (w : ℕ → ℕ → ℝ) (ω : Ω) (t : ℝ) : ℝ := S.cellSign w ω (primeCell t)

lemma measurable_cellSign (w : ℕ → ℕ → ℝ) (q : ℕ × ℕ) :
    Measurable fun ω => S.cellSign w ω q := by
  unfold cellSign
  split_ifs
  · exact (S.measurable_incSign _ _).const_mul _
  · exact measurable_const

/-- `S.primeSign w` is measurable jointly in `(ω, t)`. -/
theorem measurable_primeSign_uncurry (w : ℕ → ℕ → ℝ) :
    Measurable fun x : Ω × ℝ => S.primeSign w x.1 x.2 := by
  have h : Measurable fun x : Ω × (ℕ × ℕ) => S.cellSign w x.1 x.2 :=
    measurable_from_prod_countable_left fun q => S.measurable_cellSign w q
  exact h.comp (measurable_fst.prodMk (measurable_primeCell.comp measurable_snd))

lemma measurable_primeSign (w : ℕ → ℕ → ℝ) (t : ℝ) : Measurable fun ω => S.primeSign w ω t :=
  S.measurable_cellSign w _

lemma abs_primeSign_le {w : ℕ → ℕ → ℝ} (hw : ∀ p j, |w p j| ≤ 1) (ω : Ω) (t : ℝ) :
    |S.primeSign w ω t| ≤ 1 := by
  unfold primeSign cellSign
  split_ifs
  · rw [abs_mul, S.abs_incSign, mul_one]; exact hw _ _
  · simp

lemma primeSign_zero (w : ℕ → ℕ → ℝ) (ω : Ω) : S.primeSign w ω 0 = 0 := by
  unfold primeSign cellSign
  rw [primeCell_zero, if_neg not_isPrimeCell_zero]

lemma primeSign_gridTime (w : ℕ → ℕ → ℝ) {p j : ℕ} (h : IsPrimeCell (p, j)) (ω : Ω) :
    S.primeSign w ω (gridTime 1 p j) =
      w p j * S.incSign (gridTime 1 p j) (gridTime 1 p (j + 1)) ω := by
  unfold primeSign cellSign
  rw [gridTime_one_eq_div, primeCell_div h, if_pos h, gridTime_one_eq_div]
  push_cast
  rfl

/-- On the grid `π_p`, `p` prime, the field reads the increment of the sign walk:
`c(t_0) ΔW_0 = 0` and `c(t_i) ΔW_i = w p i · √τ_p` for `1 ≤ i < p`. -/
theorem primeSign_mul_increment_weight (w : ℕ → ℕ → ℝ) {p : ℕ} (hp : p.Prime) (i : Fin p)
    (ω : Ω) :
    S.primeSign w ω (gridTime 1 p i) * increment (S.signWalk p) i ω 0 =
      if (i : ℕ) = 0 then 0 else w p i * Real.sqrt (stepSize 1 p) := by
  rw [S.increment_signWalk]
  split_ifs with hi
  · rw [hi, show gridTime 1 p 0 = 0 by simp [gridTime], S.primeSign_zero, zero_mul]
  · rw [S.primeSign_gridTime _ ⟨hp, Nat.pos_of_ne_zero hi, i.isLt⟩]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one]
    have := S.incSign_sq (gridTime 1 p i) (gridTime 1 p (i + 1)) ω
    linear_combination w p i * Real.sqrt (stepSize 1 p) * this

/-- On the grid `π_p`, `p` prime, the field with weight `1` reads the increment of the sign
walk: `c(t_0) ΔW_0 = 0` and `c(t_i) ΔW_i = √τ_p` for `1 ≤ i < p`. -/
theorem primeSign_mul_increment {p : ℕ} (hp : p.Prime) (i : Fin p) (ω : Ω) :
    S.primeSign (fun _ _ => 1) ω (gridTime 1 p i) * increment (S.signWalk p) i ω 0 =
      if (i : ℕ) = 0 then 0 else Real.sqrt (stepSize 1 p) := by
  rw [S.primeSign_mul_increment_weight _ hp, one_mul]

end BrownianSetting

end MVFBSDE
