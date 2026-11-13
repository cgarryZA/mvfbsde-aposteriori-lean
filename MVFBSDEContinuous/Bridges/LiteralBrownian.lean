/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples.SignDriver
import Mathlib.Algebra.QuadraticDiscriminant
import MVFBSDE.Acceptance.Section2
import MVFBSDE.Examples.TwoCoin

/-!
# The literal solution space on the Brownian filtration

Definition 2.1 read literally asks of the orthogonal martingale `M` of a solution that it be a
step process on `[0, T]` and a martingale for the whole filtration (`Bridges.LiteralInSN`). On the
Brownian filtration, a step martingale cannot carry the residual `(ΔB_i)² - τ_N` of a Brownian
increment: `𝔼[(B_{t_{i+1}} - B_{t_i})² - τ_N | 𝔽_t] = (B_t - B_{t_i})² - (t - t_i)`, which is not
constant on the cell. So the literal reading makes Lemma 2.3 false for the Brownian driver.

* `condExp_sq_increment`: `𝔼[(B_u - B_s)² | 𝔽_t] = (B_t - B_s)² + (u - t)` for `0 ≤ s ≤ t < u`.
* `not_ae_quadratic`: an increment `D = B_t - B_s`, `s < t`, satisfies no quadratic relation
  `D² - z D = t - s` almost surely with `z` measurable for `𝔽_s`.
* `not_literal_linear_existence`: on every grid `π_N` (`T = 1`), for the source `η = (B_1 -
  B_{t_{N-1}})²` and all other sources zero, the initial value `0`, `G = I_1` and any `β₁, β₂`,
  no member of the literal `𝒮_N`, for any driver whose grid values are the Brownian ones, solves
  (2.3) at `λ = 0`, whatever the generator.
* `linear_existence_grid_not_literal`: with the Brownian driver on `[0, 1]`, (2.3) at `λ = 0`
  has a solution in the Lean `𝒮_N` (`Acceptance.linear_existence`) and none in the literal one.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MVFBSDE

namespace BrownianSetting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

lemma memLp_B_sub (s t : ℝ) : MemLp (fun ω => S.B t ω - S.B s ω) 2 P :=
  S.memLp_increment 0 s t

/-- `𝔼[B_u - B_s | 𝔽_t] = B_t - B_s` for `0 ≤ s ≤ t < u`. -/
lemma condExp_increment_of_le {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t < u) :
    P[fun ω => S.B u ω - S.B s ω | S.filtration t] =ᵐ[P] fun ω => S.B t ω - S.B s ω := by
  have ht : 0 ≤ t := hs.trans hst
  have hD : StronglyMeasurable[S.filtration t] fun ω => S.B t ω - S.B s ω :=
    (((S.isBrownianFiltration 0).measurable t).sub
      (((S.isBrownianFiltration 0).measurable s).mono (S.filtration.mono hst) le_rfl))
      |>.stronglyMeasurable
  have hsplit : (fun ω => S.B u ω - S.B s ω) =
      (fun ω => S.B t ω - S.B s ω) + fun ω => S.B u ω - S.B t ω := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hsplit]
  have hE := (S.isBrownianFiltration 0).condExp_increment_eq_zero ht htu
  filter_upwards [condExp_add ((S.memLp_B_sub s t).integrable one_le_two)
    ((S.memLp_B_sub t u).integrable one_le_two) (S.filtration t), hE] with ω h1 h2
  rw [h1, Pi.add_apply, condExp_of_stronglyMeasurable (S.filtration.le t) hD
    ((S.memLp_B_sub s t).integrable one_le_two)]
  change _ + P[fun ω => (S.motion.W 0).W u ω - (S.motion.W 0).W t ω | S.filtration t] ω = _
  rw [h2, add_zero]

/-- `𝔼[(B_u - B_s)² | 𝔽_t] = (B_t - B_s)² + (u - t)` for `0 ≤ s ≤ t < u`. -/
lemma condExp_sq_increment {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t < u) :
    P[fun ω => (S.B u ω - S.B s ω) ^ 2 | S.filtration t] =ᵐ[P]
      fun ω => (S.B t ω - S.B s ω) ^ 2 + (u - t) := by
  have ht : 0 ≤ t := hs.trans hst
  set D : Ω → ℝ := fun ω => S.B t ω - S.B s ω
  set E : Ω → ℝ := fun ω => S.B u ω - S.B t ω
  have hDm : StronglyMeasurable[S.filtration t] D :=
    (((S.isBrownianFiltration 0).measurable t).sub
      (((S.isBrownianFiltration 0).measurable s).mono (S.filtration.mono hst) le_rfl))
      |>.stronglyMeasurable
  have hD2 : MemLp D 2 P := S.memLp_B_sub s t
  have hE2 : MemLp E 2 P := S.memLp_B_sub t u
  have hsplit : (fun ω => (S.B u ω - S.B s ω) ^ 2) =
      (fun ω => D ω ^ 2) + ((fun ω => (2 : ℝ) * D ω) * E + fun ω => E ω * E ω) := by
    funext ω; simp only [Pi.add_apply, Pi.mul_apply, D, E]; ring
  have iDD : Integrable (fun ω => D ω ^ 2) P := hD2.integrable_sq
  have i2D : MemLp (fun ω => (2 : ℝ) * D ω) 2 P := hD2.const_mul 2
  have iDE : Integrable ((fun ω => (2 : ℝ) * D ω) * E) P := i2D.integrable_mul hE2
  have iEE : Integrable (fun ω => E ω * E ω) P := hE2.integrable_mul hE2
  have hE0 : P[E | S.filtration t] =ᵐ[P] fun _ => 0 :=
    (S.isBrownianFiltration 0).condExp_increment_eq_zero ht htu
  have hEE : P[fun ω => E ω * E ω | S.filtration t] =ᵐ[P] fun _ => u - t :=
    S.condExp_increment_sq 0 ht htu
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := S.filtration t) (μ := P)
    (hDm.const_mul 2) iDE (hE2.integrable one_le_two)
  rw [hsplit]
  filter_upwards [condExp_add iDD (iDE.add iEE) (S.filtration t),
    condExp_add iDE iEE (S.filtration t), hpull, hE0, hEE] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.mul_apply, h4, h5]
  have hDD : P[fun ω => D ω ^ 2 | S.filtration t] = fun ω => D ω ^ 2 :=
    condExp_of_stronglyMeasurable (S.filtration.le t) (hDm.pow 2) iDD
  rw [hDD]
  simp only [D]
  ring

/-- An increment `D = B_t - B_s`, `0 ≤ s < t`, satisfies no relation `D² - z D = t - s` almost
surely with `z` measurable for `𝔽_s`: given `z`, the relation leaves `D` two values, and `D` is
Gaussian and independent of `𝔽_s`. -/
theorem not_ae_quadratic {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {z : Ω → ℝ}
    (hz : Measurable[S.filtration s] z) :
    ¬ ∀ᵐ ω ∂P, (S.B t ω - S.B s ω) ^ 2 - z ω * (S.B t ω - S.B s ω) = t - s := by
  intro hae
  set D : Ω → ℝ := fun ω => S.B t ω - S.B s ω
  have hDm : Measurable D := (S.measurable_B t).sub (S.measurable_B s)
  have hzm : Measurable z := hz.mono (S.filtration.le s) le_rfl
  have hind : IndepFun z D P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (S.indep_incSigma hs hst).symm hz.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hzm.aemeasurable hDm.aemeasurable).1 hind
  rw [S.map_increment hs hst] at hmap
  set v : ℝ≥0 := ⟨t - s, by linarith⟩
  haveI := nullSingletonClass_gaussianReal (μ := 0) (var_ne_zero hst)
  set A : Set (ℝ × ℝ) := {q | q.2 ^ 2 - q.1 * q.2 = t - s}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun ((measurable_snd.pow_const 2).sub (measurable_fst.mul measurable_snd))
      measurable_const
  have hsec : ∀ y : ℝ, gaussianReal 0 v (Prod.mk y ⁻¹' A) = 0 := by
    intro y
    have hdisc : discrim (1 : ℝ) (-y) (-(t - s)) =
        Real.sqrt (y ^ 2 + 4 * (t - s)) * Real.sqrt (y ^ 2 + 4 * (t - s)) := by
      rw [Real.mul_self_sqrt (by nlinarith [sq_nonneg y]), discrim]; ring
    refine measure_mono_null (t := {(y + Real.sqrt (y ^ 2 + 4 * (t - s))) / 2,
      (y - Real.sqrt (y ^ 2 + 4 * (t - s))) / 2}) (fun x hx => ?_)
      ((Set.toFinite _).measure_zero _)
    have hx' : (1 : ℝ) * (x * x) + -y * x + -(t - s) = 0 := by
      simp only [Set.mem_preimage, A, Set.mem_setOf_eq] at hx
      linarith [hx, sq x]
    rcases (quadratic_eq_zero_iff one_ne_zero hdisc x).1 hx' with h | h
    · left; rw [h]; ring
    · right; rw [h, Set.mem_singleton_iff]; ring
  have hzero : P ((fun ω => (z ω, D ω)) ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (hzm.prodMk hDm) hA, hmap, Measure.prod_apply hA]
    simp [hsec]
  have hfull : P ((fun ω => (z ω, D ω)) ⁻¹' A) = 1 := by
    rw [← prob_compl_eq_zero_iff ((hzm.prodMk hDm) hA)]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
    simpa [A, D] using hω
  rw [hzero] at hfull
  exact zero_ne_one hfull

/-- `𝔼[c + (B_u - B_s)² - z (B_u - B_s) | 𝔽_t] = c + (B_t - B_s)² + (u - t) - z (B_t - B_s)` for
`0 ≤ s ≤ t < u` and `c, z ∈ L²(𝔽_s)`. -/
lemma condExp_residual {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htu : t < u) {c z : Ω → ℝ}
    (hc : StronglyMeasurable[S.filtration s] c) (hc2 : MemLp c 2 P)
    (hz : StronglyMeasurable[S.filtration s] z) (hz2 : MemLp z 2 P) :
    P[fun ω => c ω + (S.B u ω - S.B s ω) ^ 2 - z ω * (S.B u ω - S.B s ω) | S.filtration t]
      =ᵐ[P] fun ω => c ω + (S.B t ω - S.B s ω) ^ 2 + (u - t) - z ω * (S.B t ω - S.B s ω) := by
  have hct : StronglyMeasurable[S.filtration t] c := hc.mono (S.filtration.mono hst)
  have hzt : StronglyMeasurable[S.filtration t] z := hz.mono (S.filtration.mono hst)
  have hΔ := S.memLp_B_sub s u
  have i1 : Integrable c P := hc2.integrable one_le_two
  have i2 : Integrable (fun ω => (S.B u ω - S.B s ω) ^ 2) P := hΔ.integrable_sq
  have i3 : Integrable (z * fun ω => S.B u ω - S.B s ω) P := hz2.integrable_mul hΔ
  have hsplit : (fun ω => c ω + (S.B u ω - S.B s ω) ^ 2 - z ω * (S.B u ω - S.B s ω)) =
      (c + fun ω => (S.B u ω - S.B s ω) ^ 2) - z * fun ω => S.B u ω - S.B s ω := rfl
  rw [hsplit]
  filter_upwards [condExp_sub (i1.add i2) i3 (S.filtration t), condExp_add i1 i2 (S.filtration t),
    condExp_mul_of_stronglyMeasurable_left (m := S.filtration t) hzt i3
      (hΔ.integrable one_le_two), S.condExp_sq_increment hs hst htu,
    S.condExp_increment_of_le hs hst htu] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.mul_apply, h4, h5,
    condExp_of_stronglyMeasurable (S.filtration.le t) hct i1]
  ring

/-- The source `η = (B_{t_N} - B_{t_{N-1}})²` of (2.3), all other sources zero, on `π_N`,
`T = 1`. -/
def sqSource (N : ℕ) : Sources Ω 1 1 1 N :=
  ⟨0, 0, 0, fun ω => (S.B (gridTime 1 N N) ω - S.B (gridTime 1 N (N - 1)) ω) ^ 2 •
    EuclideanSpace.single 0 1⟩

lemma sqSource_admissible (N : ℕ) : (S.sqSource N).Admissible P S.filtration 1 N := by
  have hL2 : ∀ {E : Type} [NormedAddCommGroup E] {k : ℕ},
      GridAdaptedL2 P S.filtration 1 N (fun (_ : Fin k) (_ : Ω) => (0 : E)) :=
    fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩
  refine ⟨hL2, hL2, hL2, ?_⟩
  set t₁ := gridTime 1 N (N - 1)
  set t₂ := gridTime 1 N N
  have h0 : 0 ≤ t₁ := gridTime_one_nonneg N _
  have h12 : t₁ ≤ t₂ := gridTime_one_monotone (Nat.sub_le N 1)
  have h2 : t₂ ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [t₂, hN, gridTime]
    · exact (Bridges.gridTime_self (T := 1) hN).le
  set Δ : Ω → ℝ := fun ω => S.B t₂ ω - S.B t₁ ω
  have hΔm : Measurable[S.filtration 1] Δ :=
    (((S.isBrownianFiltration 0).measurable t₂).mono (S.filtration.mono h2) le_rfl).sub
      (((S.isBrownianFiltration 0).measurable t₁).mono (S.filtration.mono (h12.trans h2)) le_rfl)
  have hΔ4 : MemLp Δ ((4 : ℕ) : ℝ≥0∞) P := by
    rcases h12.lt_or_eq with hlt | heq
    · have hm : Measurable Δ := (S.measurable_B t₂).sub (S.measurable_B t₁)
      have := (memLp_map_measure_iff (μ := P) (p := ((4 : ℕ) : ℝ≥0∞)) (g := id)
        aestronglyMeasurable_id hm.aemeasurable).1
        (by rw [S.map_increment h0 hlt]; exact memLp_id_gaussianReal' _ (by simp))
      exact this
    · have : Δ = 0 := by funext ω; simp [Δ, heq]
      rw [this]; exact MemLp.zero'
  have hsq : MemLp (fun ω => Δ ω ^ 2) 2 P := by
    rw [memLp_two_iff_integrable_sq
      ((hΔm.mono (S.filtration.le 1) le_rfl).pow_const 2).aestronglyMeasurable]
    have := hΔ4.integrable_norm_pow'
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
  let L : ℝ →L[ℝ] Vec 1 :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  refine ⟨((hΔm.pow_const 2).smul_const _).stronglyMeasurable, ?_⟩
  have := L.comp_memLp' hsq
  convert this using 1
  funext ω
  simp [sqSource, L, Δ, t₁, t₂]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma coord_stronglyMeasurable {m : MeasurableSpace Ω} {k : ℕ} {U : Ω → EuclideanSpace ℝ (Fin k)}
    (hU : StronglyMeasurable[m] U) (j : Fin k) : StronglyMeasurable[m] fun ω => U ω j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hU

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma coord_stronglyMeasurable' {m : MeasurableSpace Ω} {U : Ω → Mat 1 1}
    (hU : StronglyMeasurable[m] U) (j : Fin 1 × Fin 1) : StronglyMeasurable[m] fun ω => U ω j :=
  (EuclideanSpace.proj j : Mat 1 1 →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hU

/-- **The literal reading makes Lemma 2.3 false on the Brownian filtration.** On the grid `π_N`
with `T = 1`, for every driver `W` on `[0, 1]` whose grid values are those of the Brownian motion
and every generator, no member of the literal solution space solves (2.3) at `λ = 0` with
`G = I_1`, any `β₁, β₂`, the initial value `0` and the sources `sqSource N`: the orthogonal
martingale would have to absorb `(ΔB_{N-1})² - τ_N`, which a step martingale for the Brownian
filtration cannot. -/
theorem not_literal_linear_existence {N : ℕ} (hN : 1 ≤ N) {W : ℝ → Ω → Vec 1}
    (hW : Bridges.gridValues 1 N W = S.gridW 1 N) (β₁ β₂ : ℝ) (gen : Generator Ω 1 1 1)
    {X : ℝ → Ω → Vec 1} {Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1} {M : ℝ → Ω → Vec 1}
    (h : Bridges.LiteralInSN P S.filtration 1 N W X Y Z M) :
    ¬ SolvesLambda P 1 N 1 β₁ β₂ 0 0 gen (S.sqSource N) (Bridges.gridValues 1 N W)
      (Bridges.literalTuple 1 N X Y Z M) := by
  intro hs
  rw [hW] at hs
  set i : Fin N := ⟨N - 1, by omega⟩
  set t₁ := gridTime 1 N (N - 1)
  set t₂ := gridTime 1 N N
  have hτ : t₂ - t₁ = stepSize 1 N := by
    simp only [t₁, t₂, gridTime, Nat.cast_sub hN]; ring
  have hτ0 : 0 < stepSize 1 N := div_pos one_pos (by exact_mod_cast hN)
  have h0 : 0 ≤ t₁ := gridTime_one_nonneg N _
  have h12 : t₁ < t₂ := by linarith
  have h2 : t₂ = 1 := Bridges.gridTime_self hN
  have hsucc : gridTime 1 N ((i.succ : Fin (N + 1)) : ℕ) = t₂ := by
    simp only [t₂, i, Fin.val_succ]; congr 2; omega
  have hcast : gridTime 1 N ((i.castSucc : Fin (N + 1)) : ℕ) = t₁ := rfl
  have hlast : gridTime 1 N ((Fin.last N : Fin (N + 1)) : ℕ) = t₂ := rfl
  have hi : gridTime 1 N (i : ℕ) = t₁ := rfl
  set x₁ : Ω → ℝ := fun ω => X t₁ ω 0
  set y₁ : Ω → ℝ := fun ω => Y t₁ ω 0
  set z : Ω → ℝ := fun ω => Z t₁ ω (0, 0)
  -- the grid equations give the increment of `M` on the last cell
  have hR : ∀ᵐ ω ∂P, M t₂ ω 0 - M t₁ ω 0 =
      (x₁ ω - y₁ ω - stepSize 1 N * β₁ * y₁ ω + stepSize 1 N * β₂ * x₁ ω)
        + (S.B t₂ ω - S.B t₁ ω) ^ 2 - (1 + β₁) * z ω * (S.B t₂ ω - S.B t₁ ω) := by
    filter_upwards [hs.forward i, hs.backward i, hs.terminal] with ω h1 h2 h3
    have e1 := congrArg (fun v : Vec 1 => v 0) h1
    have e2 := congrArg (fun v : Vec 1 => v 0) h2
    have e3 := congrArg (fun v : Vec 1 => v 0) h3
    simp only [increment_apply, Bridges.literalTuple, Bridges.gridValues, hsucc, hcast, hlast,
      hi, gridW, sqSource, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, Mat.mulVec_apply, Fin.sum_univ_one, sub_zero, zero_mul,
      add_zero, one_mul, Pi.zero_apply, W_apply, Matrix.transpose_one,
      Mat.leftMul_one, toEuclideanLin_one_apply, PiLp.single_apply, if_true, mul_one] at e1 e2 e3
    simp only [BrownianSetting.B, x₁, y₁, z] at e3 ⊢
    linear_combination e1 - e2 + e3
  have hmem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hX := h.X_L2 t₁ hmem
  have hY := h.Y_L2 t₁ hmem
  have hZ := h.Z_L2 t₁ hmem
  have hM₁ := h.M_L2 t₁ hmem
  let e : Vec 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  set c : Ω → ℝ := fun ω =>
    x₁ ω - y₁ ω - stepSize 1 N * β₁ * y₁ ω + stepSize 1 N * β₂ * x₁ ω
  have hxm := coord_stronglyMeasurable hX.1 0
  have hym := coord_stronglyMeasurable hY.1 0
  have hcm : StronglyMeasurable[S.filtration t₁] c :=
    ((hxm.sub hym).sub (hym.const_mul _)).add (hxm.const_mul _)
  have hx2 := e.comp_memLp' hX.2
  have hy2 := e.comp_memLp' hY.2
  have hc2 : MemLp c 2 P := ((hx2.sub hy2).sub (hy2.const_mul _)).add (hx2.const_mul _)
  set z' : Ω → ℝ := fun ω => (1 + β₁) * z ω
  have hzm : StronglyMeasurable[S.filtration t₁] z' :=
    (coord_stronglyMeasurable' hZ.1 (0, 0)).const_mul _
  have hz2 : MemLp z' 2 P :=
    ((EuclideanSpace.proj ((0 : Fin 1), (0 : Fin 1)) : Mat 1 1 →L[ℝ] ℝ).comp_memLp'
      hZ.2).const_mul _
  have hip : gridTime 1 N ((i : ℕ) + 1) = t₂ := by
    simp only [t₂, i]; congr 2; omega
  -- the literal martingale property on the last cell
  have hcell : ∀ t, t₁ ≤ t → t < t₂ → ∀ᵐ ω ∂P,
      c ω + (S.B t ω - S.B t₁ ω) ^ 2 + (t₂ - t) - z' ω * (S.B t ω - S.B t₁ ω) = 0 := by
    intro t ht1 ht2
    have ht0 : 0 ≤ t := h0.trans ht1
    have hM := h.martingale.condExp t t₂ ht0 ht2.le h2.le
    have hstep : M t = M t₁ := h.step_M i t ⟨ht1, by rw [hip]; exact ht2⟩
    have hint : Integrable (M t₂) P := h.martingale.integrable t₂ ⟨by linarith, h2.le⟩
    have hcoord := e.comp_condExp_comm (m := S.filtration t) hint
    have hm2 : P[fun ω => M t₂ ω 0 | S.filtration t] =ᵐ[P] fun ω => M t₁ ω 0 := by
      filter_upwards [hcoord, hM] with ω h1 h2'
      have h1' : P[fun ω => M t₂ ω 0 | S.filtration t] ω = P[M t₂ | S.filtration t] ω 0 := by
        simpa [Function.comp_def, e] using h1.symm
      rw [h1', h2', hstep]
    have hm1 : StronglyMeasurable[S.filtration t] fun ω => M t₁ ω 0 :=
      (coord_stronglyMeasurable hM₁.1 0).mono (S.filtration.mono ht1)
    have hm1i : Integrable (fun ω => M t₁ ω 0) P := (e.comp_memLp' hM₁.2).integrable one_le_two
    have hm2i : Integrable (fun ω => M t₂ ω 0) P := e.integrable_comp hint
    have hdiff : P[fun ω => M t₂ ω 0 - M t₁ ω 0 | S.filtration t] =ᵐ[P] fun _ => 0 := by
      have hsub := condExp_sub hm2i hm1i (S.filtration t)
      filter_upwards [hsub, hm2] with ω h1 h2'
      change P[(fun ω => M t₂ ω 0) - fun ω => M t₁ ω 0 | S.filtration t] ω = 0
      rw [h1, Pi.sub_apply, h2', condExp_of_stronglyMeasurable (S.filtration.le t) hm1 hm1i,
        sub_self]
    have hres := S.condExp_residual h0 ht1 ht2 hcm hc2 hzm hz2
    have hcong := condExp_congr_ae (m := S.filtration t) hR
    filter_upwards [hres, hcong, hdiff] with ω h1 h2' h3
    rw [← h1, ← h2', h3]
  have hA := hcell t₁ le_rfl h12
  have hB := hcell ((t₁ + t₂) / 2) (by linarith) (by linarith)
  refine S.not_ae_quadratic h0 (show t₁ < (t₁ + t₂) / 2 by linarith) hzm.measurable ?_
  filter_upwards [hA, hB] with ω ha hb
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero, sub_zero] at ha
  linarith

end BrownianSetting

namespace BrownianSetting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- **Lemma 2.3 holds on the grid space and fails on the literal one.** In the Brownian setting of
dimension one, on every grid `π_N` (`T = 1`), with the driver on `[0, 1]` whose grid values are the
Brownian ones (`S.continuousDriver 1 N (S.gridW 1 N)`), the sources `sqSource N`, the initial
value `0`, `G = I_1` and any `β₁, β₂ ≥ 0`: for every generator, (2.3) at `λ = 0` has a solution in
the Lean `𝒮_N` (`Acceptance.linear_existence`) and none in the literal `𝒮_N`. -/
theorem linear_existence_grid_not_literal {N : ℕ} (hN : 1 ≤ N) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) :
    Bridges.IsContinuousDriver P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N)) ∧
      Bridges.gridValues 1 N (S.continuousDriver 1 N (S.gridW 1 N)) = S.gridW 1 N ∧
      (S.sqSource N).Admissible P S.filtration 1 N ∧
      MemL2At P (S.filtration 0) (0 : Ω → Vec 1) ∧
      ∀ gen : Generator Ω 1 1 1,
        (∃ u : Tuple Ω 1 1 1 N, InSN P S.filtration 1 N (S.gridW 1 N) u ∧
          SolvesLambda P 1 N 1 β₁ β₂ 0 0 gen (S.sqSource N) (S.gridW 1 N) u) ∧
        ∀ (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1) (M : ℝ → Ω → Vec 1),
          Bridges.LiteralInSN P S.filtration 1 N (S.continuousDriver 1 N (S.gridW 1 N))
            X Y Z M →
          ¬ SolvesLambda P 1 N 1 β₁ β₂ 0 0 gen (S.sqSource N)
            (Bridges.gridValues 1 N (S.continuousDriver 1 N (S.gridW 1 N)))
            (Bridges.literalTuple 1 N X Y Z M) := by
  have hW := S.isDrivingMartingale_gridW one_pos N
  have hg := S.gridValues_continuousDriver one_pos hN (S.gridW 1 N)
  refine ⟨S.isContinuousDriver_continuousDriver one_pos hN hW, hg, S.sqSource_admissible N,
    memL2At_zero, fun gen =>
      ⟨?_, fun X Y Z M h => S.not_literal_linear_existence hN hg β₁ β₂ gen h⟩⟩
  exact Acceptance.linear_existence 1 1 1 one_pos one_pos one_pos 1 one_pos _ _ P inferInstance
    S.filtration β₁ β₂ hβ₁ hβ₂ 1 monotonicityConstants_half.rank 0 memL2At_zero N hN _ hW
    (S.sqSource N) (S.sqSource_admissible N) gen

end BrownianSetting

end MVFBSDE
