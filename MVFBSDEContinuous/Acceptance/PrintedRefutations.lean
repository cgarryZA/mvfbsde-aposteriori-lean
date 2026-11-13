/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2
import MVFBSDE.PaperSpec.Section3
import MVFBSDE.Acceptance.Section2
import MVFBSDE.Acceptance.Section2WellPosedness
import MVFBSDEContinuous.Examples.FutureBrownian
import MVFBSDEContinuous.Filtration.Blumenthal

/-!
# The printed statements without adaptedness, refuted on the Wiener space

Proposition 2.1, Corollary 2.2, Proposition 2.4, Theorems 2.5 and 3.2, Remark 3.1 and the
equivalence of the estimator and the error print (H.1) without adaptedness of the coefficients,
and each fixes the space, the filtration and the generator before its threshold `N₀`. Each is
refuted here on one setting of the paper's class that serves every `N`: the completed Wiener space
with the augmented Brownian filtration (`exists_complete_setting`; complete, right-continuous,
containing the null sets, equal to the completed natural filtration), with generators measurable
jointly in `(ω, t, θ, μ)` that satisfy all of (H.1) (`printed_refutations_setting`).

* `futureGrowth S`: `σ = -z + c(ω, t) x` with `c = S.primeSign 1`, the sign of the increment of
  `B` over the current step of every prime grid `π_p`. Driven by the sign walk, `σ ΔW_i =
  -z ΔW_i + √τ_p x` for `1 ≤ i < p`, so the deterministic solution `shiftTuple p` with initial
  value `1` grows like `(1 + √τ_p)^{i-1}`, while the zero tuple has estimator `1`: Theorem 3.2,
  Remark 3.1 and the equivalence fail (`error_reliable_discrete_exp_admissible`,
  `constant_dependence_admissible`, `estimator_equivalent_to_error_admissible`), and so do both
  printings of Proposition 2.1 at `λ₀ = 1` (`stab_exp_admissible`,
  `stab_exp_journal_admissible`).
* `futureDrift S`: `b = -y + sgn⁺(B_1 - B_{1/2}) x`, `σ = -z`, `f = x`, `g = x`, `T = 1`. For
  `N ≥ 2` and `λ ∈ (0, 1]` the system (2.3) has no solution for the zero sources, while at
  `λ = 0` it is uniquely solvable: Theorem 2.5 and both clauses of Proposition 2.4 fail
  (`wp_bwd_imp_admissible`, `moc_bwd_imp_admissible`, `moc_bwd_imp_dependence_admissible`).
* `futureCoupling S`: `b = -y`, `σ = -z + c(ω, t) y`, `f = x`, `g = x`, `c` the sign of the
  current increment on the prime grids weighted by `designW`. On `π_p`, `p ≥ 64`, the scheme
  (2.1) with initial value `0` has the zero solution and the deterministic `designTuple p`, with
  `X_p > 0`: Corollary 2.2 fails at `λ₀ = 1` (`uniqueness_bwd_imp_admissible`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- No real `C` bounds the squared error of the zero tuple against `shiftTuple p` for all large
primes `p`. -/
lemma not_errorSq_shiftTuple_le (P : Measure Ω) [IsProbabilityMeasure P] (C : ℝ) (N₀ : ℕ)
    (h : ∀ p : ℕ, p.Prime → N₀ ≤ p → errorSq P 1 p 0 (shiftTuple p) ≤ ENNReal.ofReal C) :
    False := by
  obtain ⟨p, hp₀, hp⟩ := Nat.exists_infinite_primes (N₀ + ⌈C⌉₊ + 3)
  have h1 := (errorSq_zero_shiftTuple_ge (P := P) hp.one_lt.le).trans (h p hp (by omega))
  rw [ENNReal.ofReal_le_ofReal_iff'] at h1
  have hC : C + 3 ≤ p := by
    have := Nat.le_ceil C
    have : ((N₀ + ⌈C⌉₊ + 3 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp₀
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  rcases h1 with h1 | h1 <;> linarith

end

namespace BrownianSetting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The generator with `b = 0`, `σ(ω, t, x, y, z, μ) = -z + c(ω, t) x`, `f = x`, `g = x`, where
`c = S.primeSign 1` reads the sign of the increment of `B` over the current step of every prime
grid. -/
abbrev futureGrowth : Generator Ω 1 1 1 := cGrowthGenerator (S.primeSign fun _ _ => 1)

lemma abs_primeSign_one_le (ω : Ω) (t : ℝ) : |S.primeSign (fun _ _ => 1) ω t| ≤ 1 :=
  S.abs_primeSign_le (fun _ _ => by simp) ω t

/-- `futureGrowth S` satisfies (H.1) with the initial value `1`, `G = I_1`, `α = 1`, `β₁ = 0`,
`β₂ = 3/4`, `L = 2`. -/
theorem futureGrowth_assumptionH1 :
    AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 :=
  cGrowthGenerator_assumptionH1 (S.measurable_primeSign _) S.abs_primeSign_one_le P _ 1

/-- On a prime grid `π_p`, `shiftTuple p` solves (2.1) for `futureGrowth S` with the sign walk
and the initial value `1`. -/
lemma shiftTuple_isSolution_futureGrowth {p : ℕ} (hp : p.Prime) :
    IsSolution P S.filtration 1 p unitInit S.futureGrowth (S.signWalk p) (shiftTuple p) :=
  shiftTuple_isSolution P S.filtration hp.one_lt.le (S.primeSign_mul_increment hp)


/-- The constant `sgn⁺(B_1 - B_{1/2})`, the sign of an increment after the first grid time of
every grid `π_N` with `N ≥ 2`. -/
abbrev lateSign : Ω → ℝ := S.incSign (1 / 2) 1

/-- The generator with `b = -y + sgn⁺(B_1 - B_{1/2}) x`, `σ = -z`, `f = x`, `g = x`. -/
abbrev futureDrift : Generator Ω 1 1 1 := signDriftGenerator S.lateSign

lemma futureDrift_assumptionH1 :
    AssumptionH1 P S.filtration 1 unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 :=
  signDriftGenerator_assumptionH1 (S.measurable_incSign _ _) (S.abs_incSign _ _) P _ 1
    (memL2At_const _)

omit [MeasurableSpace Ω] in
lemma measurable_coord_of_stronglyMeasurable'' {m : MeasurableSpace Ω}
    {U : Ω → Mat 1 1} (hU : StronglyMeasurable[m] U) (i : Fin 1 × Fin 1) :
    Measurable[m] fun ω => U ω i :=
  ((EuclideanSpace.proj i : Mat 1 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
    hU).measurable

omit [MeasurableSpace Ω] in
lemma measurable_coord_of_stronglyMeasurable' {m : MeasurableSpace Ω} {k : ℕ}
    {U : Ω → EuclideanSpace ℝ (Fin k)} (hU : StronglyMeasurable[m] U) (i : Fin k) :
    Measurable[m] fun ω => U ω i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
    hU).measurable

/-- For `N ≥ 2` and `λ ∈ (0, 1]`, the system (2.3) for `futureDrift S` with zero sources and the
initial value `1` has no solution in `𝒮_N`, for every driving martingale: the first forward step
would make `λ τ_N sgn⁺(B_1 - B_{1/2})` measurable for `𝔽_{t_1}`, `t_1 ≤ 1/2`. -/
theorem futureDrift_no_solvesLambda {N : ℕ} (hN : 2 ≤ N) {W : Fin (N + 1) → Ω → Vec 1}
    (hW : IsDrivingMartingale P S.filtration 1 N W) {lam : ℝ} (hlam : 0 < lam)
    (u : Tuple Ω 1 1 1 N) (hu : InSN P S.filtration 1 N W u) :
    ¬ SolvesLambda P 1 N 1 (1 / 2) (1 / 2) lam unitInit S.futureDrift 0 W u := by
  intro hs
  set i₀ : Fin N := ⟨0, by omega⟩
  have hc : i₀.castSucc = 0 := Fin.ext rfl
  have hs1 : (i₀.succ : ℕ) = 1 := rfl
  set t₁ := gridTime 1 N 1
  set τ := stepSize 1 N
  have hτ : 0 < τ := div_pos one_pos (by exact_mod_cast (show 0 < N by omega))
  have h0 : gridTime 1 N 0 ≤ t₁ := gridTime_one_monotone (Nat.zero_le 1)
  have ht₁ : t₁ ≤ 1 / 2 := by
    simp only [t₁]
    rw [gridTime_one_eq_div, Nat.cast_one, div_le_div_iff₀ (by exact_mod_cast (show 0 < N by omega))
      two_pos]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have m0 : ∀ {E : Type} [NormedAddCommGroup E] {U : Ω → E},
      StronglyMeasurable[S.filtration (gridTime 1 N 0)] U →
        StronglyMeasurable[S.filtration t₁] U := fun h => h.mono (S.filtration.mono h0)
  have hX1 : StronglyMeasurable[S.filtration t₁] (u.X i₀.succ) := by
    have := (hu.X i₀.succ).1; rwa [hs1] at this
  have hX0 : StronglyMeasurable[S.filtration t₁] (u.X i₀.castSucc) := by
    have := (hu.X i₀.castSucc).1; rw [hc] at this ⊢; rw [Fin.val_zero] at this
    exact m0 this
  have hY0 : StronglyMeasurable[S.filtration t₁] (u.Y i₀.castSucc) := by
    have := (hu.Y i₀.castSucc).1; rw [hc] at this ⊢; rw [Fin.val_zero] at this
    exact m0 this
  have hZ0 : StronglyMeasurable[S.filtration t₁] (u.Z i₀) := m0 (hu.Z i₀).1
  have hW1 : StronglyMeasurable[S.filtration t₁] (W i₀.succ) := by
    have := (hW.adaptedL2 i₀.succ).1; rwa [hs1] at this
  have hW0 : StronglyMeasurable[S.filtration t₁] (W i₀.castSucc) := by
    have := (hW.adaptedL2 i₀.castSucc).1; rw [hc] at this ⊢; rw [Fin.val_zero] at this
    exact m0 this
  have hMV : StronglyMeasurable[S.filtration t₁]
      (fun ω => Mat.mulVec (u.Z i₀ ω) (W i₀.succ ω - W i₀.castSucc ω)) :=
    Mat.mulVecL.continuous₂.comp_stronglyMeasurable (hZ0.prodMk (hW1.sub hW0))
  set κ : ℝ := (1 - lam) * (1 / 2) + lam
  set F : Ω → ℝ := fun ω => (u.X i₀.succ ω 0 - u.X i₀.castSucc ω 0
    + τ * κ * u.Y i₀.castSucc ω 0
    + κ * Mat.mulVec (u.Z i₀ ω) (W i₀.succ ω - W i₀.castSucc ω) 0) / (τ * lam)
  have hF : Measurable[S.filtration t₁] F :=
    ((((measurable_coord_of_stronglyMeasurable' hX1 0).sub
      (measurable_coord_of_stronglyMeasurable' hX0 0)).add
      (measurable_const.mul (measurable_coord_of_stronglyMeasurable' hY0 0))).add
      (measurable_const.mul (measurable_coord_of_stronglyMeasurable' hMV 0))).div_const _
  refine S.not_aeEq_incSign (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) ht₁ hF ?_
  filter_upwards [hs.forward i₀, hs.initial] with ω hfw hin
  have hx0 : u.X i₀.castSucc ω 0 = 1 := by rw [hc, hin]; simp [unitInit]
  have h := congrArg (fun v : Vec 1 => v 0) hfw
  simp only [increment_apply, signDriftGenerator, Tuple.Θ, Triple.x_mk,
    Triple.y_mk, Triple.z_mk, Matrix.transpose_one, toEuclideanLin_one_apply, Mat.leftMul_one,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    Sources.zero_φ, Sources.zero_ψ, Mat.mulVec_apply, Fin.sum_univ_one,
    add_zero] at h
  simp only [F, Mat.mulVec_apply, Fin.sum_univ_one, PiLp.sub_apply]
  rw [hx0] at h ⊢
  rw [eq_div_iff (mul_pos hτ hlam).ne']
  simp only [κ, τ]
  linear_combination (-1 : ℝ) * h

/-- The adapted generator `b = -y + x`, `σ = -z`, `f = x`, `g = x`, whose system (2.3) at
`λ = 0` is that of `futureDrift S`. -/
abbrev constDrift : Generator Ω 1 1 1 := signDriftGenerator fun _ => (1 : ℝ)

lemma constDrift_isAdapted (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    (constDrift (Ω := Ω)).IsAdapted 𝓕 T where
  b t _ _ _ := by
    simp only [signDriftGenerator, one_smul]
    exact (Triple.continuous_y.measurable.comp (@measurable_snd _ _ (𝓕 t) _)).neg.add
      (Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _))
  σ t _ _ _ := (Triple.continuous_z.measurable.comp (@measurable_snd _ _ (𝓕 t) _)).neg
  f t _ _ _ := Triple.continuous_x.measurable.comp (@measurable_snd _ _ (𝓕 t) _)
  g _ _ := @measurable_snd _ _ (𝓕 T) _

omit [IsProbabilityMeasure P] in
/-- At `λ = 0` the system (2.3) does not involve the generator. -/
lemma solvesLambda_zero_congr {T : ℝ} {N : ℕ} {G : Matrix (Fin 1) (Fin 1) ℝ} {β₁ β₂ : ℝ}
    {ξ₀ : Ω → Vec 1} {gen gen' : Generator Ω 1 1 1} {s : Sources Ω 1 1 1 N}
    {W : Fin (N + 1) → Ω → Vec 1} {u : Tuple Ω 1 1 1 N}
    (h : SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen s W u) :
    SolvesLambda P T N G β₁ β₂ 0 ξ₀ gen' s W u where
  forward i := (h.forward i).mono fun ω hω => by rw [hω]; simp
  backward i := (h.backward i).mono fun ω hω => by rw [hω]; simp
  initial := h.initial
  terminal := h.terminal.mono fun ω hω => by rw [hω]; simp

/-- For all large `N`, the system (2.3) for `futureDrift S` at `λ = 0` with the initial value
`1` is uniquely solvable in `𝒮_N` for all sources and every driving martingale: by Lemma 2.3 and
by Corollary 2.2 for the adapted `constDrift`, whose system at `λ = 0` is the same. -/
theorem futureDrift_uniquelySolvable_zero :
    ∃ N₁ : ℕ, ∀ N : ℕ, 1 ≤ N → N₁ ≤ N →
    ∀ W : Fin (N + 1) → Ω → Vec 1, IsDrivingMartingale P S.filtration 1 N W →
    ∀ s : Sources Ω 1 1 1 N, s.Admissible P S.filtration 1 N →
      (∃ u : Tuple Ω 1 1 1 N, InSN P S.filtration 1 N W u ∧
        SolvesLambda P 1 N 1 (1 / 2) (1 / 2) 0 unitInit S.futureDrift s W u) ∧
      ∀ u v : Tuple Ω 1 1 1 N,
        InSN P S.filtration 1 N W u →
          SolvesLambda P 1 N 1 (1 / 2) (1 / 2) 0 unitInit S.futureDrift s W u →
        InSN P S.filtration 1 N W v →
          SolvesLambda P 1 N 1 (1 / 2) (1 / 2) 0 unitInit S.futureDrift s W v → u.AEEq P v := by
  have H := signDriftGenerator_assumptionH1 (c := fun _ : Ω => (1 : ℝ)) measurable_const
    (fun _ => abs_one) P S.filtration 1 (memL2At_const (EuclideanSpace.single 0 1 : Vec 1))
  obtain ⟨N₁, -, huniq⟩ := Acceptance.uniqueness_bwd_imp_adapted 1 1 1 one_pos one_pos one_pos 1
    one_pos _ _ P inferInstance S.filtration constDrift 1 1 (1 / 2) (1 / 2) 2 H.measurable
    H.monotone H.lipschitz H.integrable.coeff (constDrift_isAdapted _ 1)
  refine ⟨N₁, fun N hN hN₁ W hW s hs => ⟨?_, fun u v hu hsu hv hsv => ?_⟩⟩
  · exact Acceptance.linear_existence 1 1 1 one_pos one_pos one_pos 1 one_pos _ _ P inferInstance
      S.filtration (1 / 2) (1 / 2) (by norm_num) (by norm_num) 1 monotonicityConstants_half.rank
      unitInit (memL2At_const _) N hN W hW s hs S.futureDrift
  · exact huniq N hN hN₁ W hW 0 ⟨le_rfl, zero_le_one⟩ s hs unitInit (memL2At_const _) u v hu
      (solvesLambda_zero_congr hsu) hv (solvesLambda_zero_congr hsv)

/-- Every `P`-null set lies in every `𝔽_t`. -/
lemma measurableSet_filtration_of_null_ref (t : ℝ) {A : Set Ω} (hA : MeasurableSet A)
    (h0 : P A = 0) : MeasurableSet[S.filtration t] A :=
  LevyStochCalc.Probability.measurableSet_aug_of_null hA h0

/-- The coefficients of `futureDrift S` are measurable jointly in `(ω, t, θ, μ)`. -/
theorem futureDrift_jointlyMeasurable :
    (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        S.futureDrift.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        S.futureDrift.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
        S.futureDrift.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => S.futureDrift.g p.1 p.2.1 p.2.2) := by
  have hθ : Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) => p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ⟨(Triple.continuous_y.measurable.comp hθ).neg.add
      (((S.measurable_incSign _ _).comp measurable_fst).smul
        (Triple.continuous_x.measurable.comp hθ)),
    (Triple.continuous_z.measurable.comp hθ).neg, Triple.continuous_x.measurable.comp hθ,
    measurable_fst.comp measurable_snd⟩

/-- The state `x = 1`, `y = 0`, `z = 0`. -/
def unitState : Triple 1 1 1 := Triple.mk (EuclideanSpace.single 0 1) 0 0

/-- The coefficients of `futureDrift S` are not adapted: `b(·, 0, x = 1, y = z = 0, δ₀)` is
`sgn⁺(B_1 - B_{1/2})`, which is measurable for `𝔽_0` up to no null set. -/
theorem not_futureDrift_isAdapted : ¬ S.futureDrift.IsAdapted S.filtration 1 := by
  intro h
  have hm := (h.b 0 ⟨le_rfl, zero_le_one⟩ (Measure.dirac 0) (dirac_zero_mem_P2)).comp
    (measurable_prodMk_right (m := S.filtration 0) (y := unitState))
  refine S.not_aeEq_incSign (s := 1 / 2) (t := 1) (u := 0) (by norm_num) (by norm_num)
    (by norm_num) (measurable_coord_of_stronglyMeasurable' hm.stronglyMeasurable 0)
    (ae_of_all _ fun ω => ?_)
  simp [unitState, Function.comp, signDriftGenerator, futureDrift, lateSign]

/-- The coefficients of `futureGrowth S` are not adapted: `σ(·, 1/2, x = 1, y = z = 0, δ₀)` is
`sgn⁺(B_1 - B_{1/2})`, which is measurable for `𝔽_{1/2}` up to no null set. -/
theorem not_futureGrowth_isAdapted : ¬ S.futureGrowth.IsAdapted S.filtration 1 := by
  intro h
  have hm := (h.σ (1 / 2) ⟨by norm_num, by norm_num⟩ (Measure.dirac 0) (dirac_zero_mem_P2)).comp
    (measurable_prodMk_right (m := S.filtration (1 / 2)) (y := unitState))
  have hcell : IsPrimeCell (2, 1) := ⟨Nat.prime_two, one_pos, one_lt_two⟩
  have ht : gridTime 1 2 1 = 1 / 2 := by simp [gridTime, stepSize]
  have ht2 : gridTime 1 2 (1 + 1) = 1 := by simp [gridTime, stepSize]
  refine S.not_aeEq_incSign (s := 1 / 2) (t := 1) (u := 1 / 2) (by norm_num) (by norm_num)
    le_rfl (measurable_coord_of_stronglyMeasurable'' hm.stronglyMeasurable (0, 0))
    (ae_of_all _ fun ω => ?_)
  have hc := S.primeSign_gridTime (fun _ _ => 1) hcell ω
  rw [ht, ht2, one_mul] at hc
  simp only [one_div] at hc
  simp [unitState, Function.comp, cGrowthGenerator, hc, Mat.identity]

/-- The generator with `b = -y`, `σ = -z + c(ω, t) y`, `f = x`, `g = x`, where
`c = S.primeSign designWeight` reads, at the grid time `t_i` of a prime grid `π_p` with
`p ≥ 64`, the sign of the increment of `B` over the current step, weighted by `designW p i`. -/
abbrev futureCoupling : Generator Ω 1 1 1 := couplingGenerator (S.primeSign designWeight)

/-- `futureCoupling S` satisfies (H.1) with the initial value `0`, `G = I_1`, `α = 1`,
`β₁ = β₂ = 1/2`, `L = 2`. -/
theorem futureCoupling_assumptionH1 :
    AssumptionH1 P S.filtration 1 0 S.futureCoupling 1 1 (1 / 2) (1 / 2) 2 :=
  couplingGenerator_assumptionH1 (S.measurable_primeSign _)
    (S.abs_primeSign_le abs_designWeight_le) P _ 1

/-- On a prime grid `π_p`, `p ≥ 64`, `designTuple p` solves (2.1) for `futureCoupling S` with the
sign walk and the initial value `0`. -/
lemma designTuple_solves_futureCoupling {p : ℕ} (hp : p.Prime) (h64 : 64 ≤ p) :
    SolvesScheme P 1 p 0 S.futureCoupling (S.signWalk p) (designTuple p) := by
  refine designTuple_solvesScheme P h64 fun i ω => ?_
  rw [S.primeSign_mul_increment_weight _ hp]
  split_ifs with hi
  · rfl
  · rw [designWeight, if_pos ⟨h64, Nat.pos_of_ne_zero hi, i.isLt⟩]

/-- The coefficients of `futureCoupling S` are not adapted: `σ(·, 1/67, y = 1, x = z = 0, δ₀)`
is a nonzero multiple of `sgn⁺(B_{2/67} - B_{1/67})`, which is measurable for `𝔽_{1/67}` up
to no null set. -/
theorem not_futureCoupling_isAdapted : ¬ S.futureCoupling.IsAdapted S.filtration 1 := by
  intro h
  have hp : Nat.Prime 67 := by decide
  have hcell : IsPrimeCell (67, 1) := ⟨hp, one_pos, by norm_num⟩
  set t := gridTime 1 67 1
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨gridTime_one_nonneg _ _, by simp [t, gridTime, stepSize]; norm_num⟩
  have hm := (h.σ t ht (Measure.dirac 0) dirac_zero_mem_P2).comp
    (measurable_prodMk_right (m := S.filtration t)
      (y := Triple.mk 0 (EuclideanSpace.single 0 1) 0))
  have hw : 0 < designW 67 1 := by
    have := (designY_bounds (N := 67) (by norm_num) le_rfl (by norm_num)).1
    have hk := (designκ_bounds (N := 67) (by norm_num)).1
    have hs : 0 < Real.sqrt (stepSize 1 67) := Real.sqrt_pos.2 (by simp [stepSize])
    exact div_pos (mul_pos hs (by linarith)) (by linarith)
  have hF := (measurable_coord_of_stronglyMeasurable'' hm.stronglyMeasurable (0, 0)).div_const
    (designW 67 1)
  refine S.not_aeEq_incSign (s := t) (t := gridTime 1 67 (1 + 1)) (u := t)
    (gridTime_one_nonneg _ _) (gridTime_one_lt_succ' (by norm_num) 1) le_rfl hF
    (ae_of_all _ fun ω => ?_)
  have hc := S.primeSign_gridTime designWeight hcell ω
  rw [designWeight, if_pos ⟨by norm_num, le_rfl, by norm_num⟩] at hc
  simp only [Function.comp, couplingGenerator, Triple.z_mk, Triple.y_mk, neg_zero, zero_add,
    PiLp.smul_apply, smul_eq_mul, Mat.identity, Fin.isValue]
  rw [hc]
  simp only [Mat.ofMatrix, PiLp.single_apply, if_true, mul_one, Matrix.one_apply_eq]
  field_simp
  rfl

end BrownianSetting

namespace Acceptance

/-- Theorem 3.2 as printed fails on the completed Wiener space with its augmented filtration.
The generator `futureGrowth S` (`σ = -z + c(ω, t) x`, `c` the sign of the increment of `B` over
the current step of every prime grid) satisfies (H.1); the zero tuple has estimator `1` for the
initial value `1`, and on every prime grid `π_p` its squared error against the solution
`shiftTuple p` (driven by the sign walk) is at least `p - 2`. The space, the filtration and the
generator are fixed before `C` and `N₀`. -/
theorem error_reliable_discrete_exp_admissible : ¬ PaperSpec.error_reliable_discrete_exp := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S.filtration unitInit
    S.futureGrowth 1 1 0 (3 / 4) 2 S.futureGrowth_assumptionH1
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have key := hall p hp.one_lt.le hp₀ (S.signWalk p) (S.isDrivingMartingale_signWalk hp.one_lt.le)
    0 (zero_inSN _ _ _ _ _) (shiftTuple p) (S.shiftTuple_isSolution_futureGrowth hp)
  rwa [estimator_zero_cGrowth, mul_one] at key

/-- Remark 3.1 (Remark 3.3 of the journal version) as printed fails on the completed Wiener
space: at `T = 1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`, `G = I_1`, whatever `C`, the generator
`futureGrowth S` of `error_reliable_discrete_exp_admissible` breaks the bound on the prime
grids. -/
theorem constant_dependence_admissible : ¬ PaperSpec.constant_dependence := by
  intro h
  obtain ⟨C, -, hall⟩ := h 1 one_pos 1 0 (3 / 4) 2 1 1 1
  have h1 := specNorm_one_eq (k := 1) one_pos
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, hN₀⟩ := hall 1 1 1 one_pos one_pos one_pos 1 h1 (fun _ => by simpa using h1)
    (fun _ => by simpa using h1) Ω P S.filtration unitInit S.futureGrowth
    S.futureGrowth_assumptionH1
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have key := hN₀ p hp.one_lt.le hp₀ (S.signWalk p) (S.isDrivingMartingale_signWalk hp.one_lt.le)
    0 (zero_inSN _ _ _ _ _) (shiftTuple p) (S.shiftTuple_isSolution_futureGrowth hp)
  rwa [estimator_zero_cGrowth, mul_one] at key

/-- The sentence that the estimator is equivalent to the squared error, as printed, fails on the
completed Wiener space: its upper bound fails for `futureGrowth S`, as in
`error_reliable_discrete_exp_admissible`. -/
theorem estimator_equivalent_to_error_admissible :
    ¬ PaperSpec.estimator_equivalent_to_error := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨C, -, N₀, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω P S.filtration unitInit
    S.futureGrowth 1 1 0 (3 / 4) 2 S.futureGrowth_assumptionH1
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have key := (hall p hp.one_lt.le hp₀ (S.signWalk p)
    (S.isDrivingMartingale_signWalk hp.one_lt.le) 0 (zero_inSN _ _ _ _ _) (shiftTuple p)
    (S.shiftTuple_isSolution_futureGrowth hp)).2
  rwa [estimator_zero_cGrowth, mul_one] at key

lemma meanSq_zero_sub_unitInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : meanSq P (fun ω => (0 : Ω → Vec 1) ω - unitInit ω) = 1 := by
  have := meanSq_smul_single (P := P) (-1)
  simp only [neg_one_sq, ENNReal.ofReal_one, neg_smul, one_smul] at this
  simpa [unitInit] using this

/-- Proposition 2.1 of arXiv v3 (Proposition 2.4 of the journal version), with the drift term of
its proof, as printed, fails on the completed Wiener space: at `λ₀ = 1`, with `futureGrowth S`
in both systems and zero sources, the zero tuple (initial value `0`) and `shiftTuple p` (initial
value `1`) have squared error at least `p - 2` on every prime grid, while the right side is
`C`. -/
theorem stab_exp_admissible : ¬ PaperSpec.stab_exp := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureGrowth_assumptionH1
  obtain ⟨N₀, -, C, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.futureGrowth 1 1 0 (3 / 4) 2 H.measurable H.monotone H.lipschitz
    H.integrable.coeff
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  have key := hall p hp1 hp₀ (S.signWalk p) (S.isDrivingMartingale_signWalk hp1) 1
    ⟨zero_le_one, le_rfl⟩ 0 0 0 (zero_inSN _ _ _ _ _) (Sources.zero_admissible _ _ _ _)
    (memL2At_const _)
    (solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (zero_solvesScheme_cGrowth P p _))
    (shiftTuple p) S.futureGrowth 0 unitInit (shiftTuple_inSN P _ p _) H.measurable
    H.integrable.coeff (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (solvesLambda_one_of_solvesScheme 1 0 (3 / 4)
      (S.shiftTuple_isSolution_futureGrowth hp).2)
  refine key.trans (le_of_eq ?_)
  rw [meanSq_zero_sub_unitInit]
  simp [meanSq]

/-- Proposition 2.4 of the journal version (Proposition 2.1 of arXiv v3), with the journal's
drift term, fails on the completed Wiener space by the instance of `stab_exp_admissible`, at
which the drift terms of both printings vanish. -/
theorem stab_exp_journal_admissible : ¬ PaperSpec.stab_exp_journal := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureGrowth_assumptionH1
  obtain ⟨N₀, -, C, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.futureGrowth 1 1 0 (3 / 4) 2 H.measurable H.monotone H.lipschitz
    H.integrable.coeff
  refine not_errorSq_shiftTuple_le P C N₀ fun p hp hp₀ => ?_
  have hp1 := hp.one_lt.le
  have key := hall p hp1 hp₀ (S.signWalk p) (S.isDrivingMartingale_signWalk hp1) 1
    ⟨zero_le_one, le_rfl⟩ 0 0 0 (zero_inSN _ _ _ _ _) (Sources.zero_admissible _ _ _ _)
    (memL2At_const _)
    (solvesLambda_one_of_solvesScheme 1 0 (3 / 4) (zero_solvesScheme_cGrowth P p _))
    (shiftTuple p) S.futureGrowth 0 unitInit (shiftTuple_inSN P _ p _) H.measurable
    H.integrable.coeff (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (solvesLambda_one_of_solvesScheme 1 0 (3 / 4)
      (S.shiftTuple_isSolution_futureGrowth hp).2)
  refine key.trans (le_of_eq ?_)
  rw [meanSq_zero_sub_unitInit]
  simp [meanSq]

/-- Theorem 2.5 of arXiv v3 (Theorem 2.8 of the journal version) as printed fails on the
completed Wiener space with its augmented filtration. The generator `futureDrift S`
(`b = -y + sgn⁺(B_1 - B_{1/2}) x`, `σ = -z`, `f = x`, `g = x`) satisfies (H.1) with the initial
value `1`, and for every `N ≥ 2` the scheme (2.1) driven by the Brownian grid has no solution in
`𝒮_N`. -/
theorem wp_bwd_imp_admissible : ¬ PaperSpec.wp_bwd_imp := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 S.futureDrift_assumptionH1
  have hW := S.isDrivingMartingale_gridW one_pos (max N₀ 2)
  obtain ⟨⟨u, hu⟩, -⟩ := hall (max N₀ 2) (by omega) (le_max_left _ _) _ hW
  exact S.futureDrift_no_solvesLambda (le_max_right _ _) hW one_pos u hu.1
    (solvesLambda_one_of_solvesScheme 1 (1 / 2) (1 / 2) hu.2)

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version) as printed fails on the
completed Wiener space. For `futureDrift S`, which satisfies (H.1), and every large `N` with the
Brownian grid, (2.3) is uniquely solvable at `λ₀ = 0` for all sources
(`futureDrift_uniquelySolvable_zero`), while at every `λ ∈ (0, 1]` it has no solution for the
zero sources (`futureDrift_no_solvesLambda`); so no `c₀ > 0` serves. -/
theorem moc_bwd_imp_admissible : ¬ PaperSpec.moc_bwd_imp := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 S.futureDrift_assumptionH1
  obtain ⟨N₁, hzero⟩ := S.futureDrift_uniquelySolvable_zero
  set N := max (max N₀ N₁) 2
  have hW := S.isDrivingMartingale_gridW one_pos N
  obtain ⟨c₀, hc₀, hcont⟩ := hall N (by omega) (by omega) _ hW 0 ⟨le_rfl, one_pos⟩
    (hzero N (by omega) (by omega) _ hW)
  obtain ⟨u, hu, hsol⟩ := (hcont c₀
    ⟨⟨by linarith [hc₀.1], (zero_add c₀).symm.le⟩, ⟨hc₀.1.le, hc₀.2.le⟩⟩ 0
    (Sources.zero_admissible _ _ _ _)).1
  exact S.futureDrift_no_solvesLambda (by omega) hW hc₀.1 u hu hsol

/-- Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), the clause on what
`c₀` depends on, as printed, fails on the completed Wiener space by the instance of
`moc_bwd_imp_admissible`. -/
theorem moc_bwd_imp_dependence_admissible : ¬ PaperSpec.moc_bwd_imp_dependence := by
  intro h
  obtain ⟨c₀, hc₀, hall⟩ := h 1 1 one_pos one_pos 1 one_pos 1 1 (1 / 2) (1 / 2) 2
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  obtain ⟨N₀, -, hall'⟩ := hall 1 one_pos Ω _ P inferInstance S.filtration unitInit S.futureDrift
    S.futureDrift_assumptionH1
  obtain ⟨N₁, hzero⟩ := S.futureDrift_uniquelySolvable_zero
  set N := max (max N₀ N₁) 2
  have hW := S.isDrivingMartingale_gridW one_pos N
  obtain ⟨u, hu, hsol⟩ := (hall' N (by omega) (by omega) _ hW 0 ⟨le_rfl, one_pos⟩
    (hzero N (by omega) (by omega) _ hW) c₀ ⟨⟨by linarith [hc₀.1], (zero_add c₀).symm.le⟩,
      ⟨hc₀.1.le, hc₀.2.le⟩⟩ 0 (Sources.zero_admissible _ _ _ _)).1
  exact S.futureDrift_no_solvesLambda (by omega) hW hc₀.1 u hu hsol

/-- The counterexamples of this file lie in the paper's class. The space is complete, every `𝔽_t`
contains the null sets and `𝔽` is right-continuous; the coefficients of `futureGrowth S`,
`futureDrift S` and `futureCoupling S` are measurable jointly in `(ω, t, θ, μ)`, satisfy all of
(H.1) with the initial value `1` and are not adapted; the sign walk is a driving martingale on
every grid, the Brownian grid too. One space, one filtration and one generator serve every `N`. -/
theorem printed_refutations_setting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      P.IsComplete ∧
      (∀ (t : ℝ) (A : Set Ω), MeasurableSet A → P A = 0 → MeasurableSet[S.filtration t] A) ∧
      S.filtration.IsRightContinuous ∧
      S.filtration = S.completedFiltration ∧
      (Measurable fun x : Ω × ℝ => S.primeSign (fun _ _ => 1) x.1 x.2) ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureGrowth.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureGrowth.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureGrowth.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => S.futureGrowth.g p.1 p.2.1 p.2.2)) ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureDrift.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureDrift.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureDrift.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) => S.futureDrift.g p.1 p.2.1 p.2.2)) ∧
      ((Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureCoupling.b p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureCoupling.σ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × ℝ × Triple 1 1 1 × Measure (Triple 1 1 1) =>
          S.futureCoupling.f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (Measurable fun p : Ω × Vec 1 × Measure (Vec 1) =>
          S.futureCoupling.g p.1 p.2.1 p.2.2)) ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureGrowth 1 1 0 (3 / 4) 2 ∧
      AssumptionH1 P S.filtration 1 unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 ∧
      AssumptionH1 P S.filtration 1 0 S.futureCoupling 1 1 (1 / 2) (1 / 2) 2 ∧
      ¬ S.futureGrowth.IsAdapted S.filtration 1 ∧
      ¬ S.futureDrift.IsAdapted S.filtration 1 ∧
      ¬ S.futureCoupling.IsAdapted S.filtration 1 ∧
      (∀ N : ℕ, 1 ≤ N → IsDrivingMartingale P S.filtration 1 N (S.signWalk N)) ∧
      (∀ N : ℕ, IsDrivingMartingale P S.filtration 1 N (S.gridW 1 N)) := by
  obtain ⟨Ω, _, P, _, S, hc⟩ := exists_complete_setting
  exact ⟨Ω, _, P, _, S, hc, fun t _ hA h0 => S.measurableSet_filtration_of_null_ref t hA h0,
    S.isRightContinuous_filtration, S.filtration_eq_completedFiltration,
    S.measurable_primeSign_uncurry _,
    cGrowthGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureDrift_jointlyMeasurable,
    couplingGenerator_jointlyMeasurable (S.measurable_primeSign_uncurry _),
    S.futureGrowth_assumptionH1, S.futureDrift_assumptionH1, S.futureCoupling_assumptionH1,
    S.not_futureGrowth_isAdapted, S.not_futureDrift_isAdapted, S.not_futureCoupling_isAdapted,
    fun _ hN => S.isDrivingMartingale_signWalk hN,
    fun N => S.isDrivingMartingale_gridW one_pos N⟩

/-- Corollary 2.2 of arXiv v3 (Corollary 2.5 of the journal version) as printed fails on the
completed Wiener space. The generator `futureCoupling S` (`b = -y`, `σ = -z + c(ω, t) y`,
`f = x`, `g = x`, `c` a weighted sign of the increment of `B` over the current step of every
prime grid) satisfies (H.1); on every prime grid `π_p` with `p ≥ 64`, driven by the sign walk,
the scheme (2.1), which is (2.3) at `λ₀ = 1` with zero sources, has with the initial value `0`
both the zero solution and `designTuple p`, whose `X_p` is positive. The space, the filtration
and the generator are fixed before `N₀`. -/
theorem uniqueness_bwd_imp_admissible : ¬ PaperSpec.uniqueness_bwd_imp := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have H := S.futureCoupling_assumptionH1
  obtain ⟨N₀, -, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos Ω _ P inferInstance
    S.filtration S.futureCoupling 1 1 (1 / 2) (1 / 2) 2 H.measurable H.monotone H.lipschitz
    H.integrable.coeff
  obtain ⟨p, hp₀, hp⟩ := Nat.exists_infinite_primes (N₀ + 64)
  have h64 : 64 ≤ p := by omega
  have key := hall p hp.one_lt.le (by omega) _ (S.isDrivingMartingale_signWalk hp.one_lt.le) 1
    ⟨zero_le_one, le_rfl⟩ 0 (Sources.zero_admissible _ _ _ _) 0 memL2At_zero 0 (designTuple p)
    (zero_inSN _ _ _ _ _)
    (solvesLambda_one_of_solvesScheme 1 _ _ (zero_solvesScheme_coupling P p _))
    (designTuple_inSN P _ p _)
    (solvesLambda_one_of_solvesScheme 1 _ _ (S.designTuple_solves_futureCoupling hp h64))
  obtain ⟨ω, hω⟩ := (key.1 (Fin.last p)).exists
  have h0 := congrArg (fun v : Vec 1 => v 0) hω
  simp [designTuple] at h0
  linarith [designX_last_pos h64]

end Acceptance

end MVFBSDE
