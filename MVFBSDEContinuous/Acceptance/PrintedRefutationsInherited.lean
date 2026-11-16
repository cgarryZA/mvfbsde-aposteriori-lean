/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section2Inherited
import MVFBSDE.Acceptance.Section2Stability
import MVFBSDEContinuous.Acceptance.PrintedRefutations

/-!
# Proposition 2.4 with the threshold of Proposition 2.1

`PaperSpec.moc_bwd_imp_inherited` reads the `N₀` of Proposition 2.4 as a threshold from which the
estimate of Proposition 2.1 holds (`PaperSpec.StabilityFrom`).

* `moc_bwd_imp_inherited_futureDrift`: the counterexample `futureDrift S` of
  `moc_bwd_imp_admissible` has no such threshold, so it does not bear on that reading. The
  reason is not its own lack of adaptedness: Proposition 2.1 compares with a solution for a
  second generator that is only measurable and satisfies (H.1)(3), and `pumpGenerator`, whose
  diffusion coefficient `-z + κ(x + √τ_N y)` reads the sign `κ` of the current increment of the
  sign walk, drives the deterministic `pumpTuple` (`X_i = (1 + √τ_N)^i`) at a cost that is small
  against its squared error (`signDrift_not_stabilityFrom`). The same holds for the adapted
  `constDrift` (`stabilityFrom_fails_adapted`).
* `moc_bwd_imp_inherited_adapted`: with adapted coefficients, every threshold of Proposition 2.1
  with adapted coefficients serves the continuation step; `moc_bwd_imp_inherited_adapted_hypotheses`
  is a witness of its hypotheses.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE

section Pump

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The generator in dimension one with `b = -y`, `σ(ω, t, x, y, z, μ) = -z + κ(ω, t)(x + a y)`,
`f = x`, `g = x`, for a random field `κ` and a number `a`. -/
def pumpGenerator (κ : Ω → ℝ → ℝ) (a : ℝ) : Generator Ω 1 1 1 where
  b _ _ θ _ := -θ.y
  σ ω t θ _ := -θ.z + (κ ω t * (θ.x 0 + a * θ.y 0)) • Mat.identity 1
  f _ _ θ _ := θ.x
  g _ x _ := x

variable {κ : Ω → ℝ → ℝ} {a : ℝ}

lemma pumpGenerator_isMeasurable (hκ : ∀ t, Measurable fun ω => κ ω t) (T : ℝ) :
    (pumpGenerator κ a).IsMeasurable (m0 := ‹_›) T where
  b _ _ _ _ := (Triple.continuous_y.measurable.comp measurable_snd).neg
  σ t _ _ _ := (Triple.continuous_z.measurable.comp measurable_snd).neg.add
    (Measurable.smul_const (((hκ t).comp measurable_fst).mul
      ((continuous_coord.measurable.comp (Triple.continuous_x.measurable.comp measurable_snd)).add
        ((continuous_coord.measurable.comp
          (Triple.continuous_y.measurable.comp measurable_snd)).const_mul a))) _)
  f _ _ _ _ := Triple.continuous_x.measurable.comp measurable_snd
  g _ _ := measurable_snd

lemma pumpGenerator_coeffIntegrability (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) :
    CoeffIntegrability P 𝓕 T (pumpGenerator κ a) where
  b := fun _ _ => by simpa [pumpGenerator] using memL2At_const (P := P) (0 : Vec 1)
  σ := fun _ _ => by simpa [pumpGenerator] using memL2At_const (P := P) (0 : Mat 1 1)
  f := fun _ _ => by simpa [pumpGenerator] using memL2At_const (P := P) (0 : Vec 1)
  g := memL2At_const _

/-- The deterministic 4-tuple with `s = √τ_N`, `r = 1 + s`, `T = 1`: `X_i = r^i`,
`Y_i = (1 + s) r^N - s r^i`, `Z = 0`, `M = 0`. -/
def pumpTuple (N : ℕ) : Tuple Ω 1 1 1 N where
  X i _ := (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ) • EuclideanSpace.single 0 1
  Y i _ := ((1 + Real.sqrt (stepSize 1 N)) * (1 + Real.sqrt (stepSize 1 N)) ^ N
      - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ))
      • EuclideanSpace.single 0 1
  Z _ _ := 0
  M _ _ := 0

lemma pumpTuple_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ ‹MeasurableSpace Ω›)
    (N : ℕ) (W : Fin (N + 1) → Ω → Vec 1) : InSN P 𝓕 1 N W (pumpTuple N) := by
  have h0 := zero_inSN (n := 1) (m := 1) (d := 1) P 𝓕 1 N W
  exact ⟨fun _ => memL2At_const _, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero,
    h0.martingale, h0.orthogonal⟩

/-- `pumpTuple N` solves (2.1) for `pumpGenerator κ √τ_N` with initial value `1` and any driving
process `W` with `κ(t_i) ΔW_i = √τ_N` for every `i < N`. -/
lemma pumpTuple_solvesScheme (P : Measure Ω) {N : ℕ} {W : Fin (N + 1) → Ω → Vec 1}
    (hκW : ∀ (i : Fin N) ω, κ ω (gridTime 1 N i) * increment W i ω 0 =
      Real.sqrt (stepSize 1 N)) :
    SolvesScheme P 1 N unitInit (pumpGenerator κ (Real.sqrt (stepSize 1 N))) W
      (pumpTuple N) where
  forward i := ae_of_all _ fun ω => by
    have h2 := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
    ext k; fin_cases k
    have h := hκW i ω
    simp only [increment_apply, PiLp.sub_apply] at h
    have hmv : ∀ (a : ℝ) (v : Vec 1), Mat.mulVec (a • Mat.identity 1) v 0 = a * v 0 := by
      intro a v; simp [Mat.mulVec_apply, Mat.identity]
    simp only [increment_apply, pumpGenerator, Tuple.Θ, pumpTuple, Triple.x_mk, Triple.y_mk,
      Triple.z_mk, neg_zero, zero_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one, Fin.zero_eta,
      Fin.isValue, hmv]
    rw [Fin.val_succ, Fin.val_castSucc]
    linear_combination (-((1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)
      + Real.sqrt (stepSize 1 N) * ((1 + Real.sqrt (stepSize 1 N))
        * (1 + Real.sqrt (stepSize 1 N)) ^ N
        - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)))) * h
      - ((1 + Real.sqrt (stepSize 1 N)) * (1 + Real.sqrt (stepSize 1 N)) ^ N
        - Real.sqrt (stepSize 1 N) * (1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)) * h2
  backward i := ae_of_all _ fun ω => by
    have h2 := Real.sq_sqrt (stepSize_nonneg zero_le_one N)
    ext k; fin_cases k
    simp only [increment_apply, pumpGenerator, Tuple.Θ, pumpTuple, Triple.x_mk,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      PiLp.single_apply, if_true, mul_one, Fin.zero_eta, Fin.isValue,
      Mat.mulVec_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_self]
    rw [Fin.val_succ, Fin.val_castSucc]
    linear_combination (-(1 + Real.sqrt (stepSize 1 N)) ^ (i : ℕ)) * h2
  initial := ae_of_all _ fun ω => by simp [pumpTuple, unitInit]
  terminal := ae_of_all _ fun ω => by
    ext k; fin_cases k
    simp only [pumpGenerator, pumpTuple, Fin.val_last, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The zero tuple solves (2.1) for `signDriftGenerator c` with initial value `0`. -/
lemma zero_solvesScheme_signDrift (P : Measure Ω) (c : Ω → ℝ) (N : ℕ)
    (W : Fin (N + 1) → Ω → Vec 1) : SolvesScheme P 1 N 0 (signDriftGenerator c) W 0 where
  forward _ := ae_of_all _ fun ω => by simp [signDriftGenerator]
  backward _ := ae_of_all _ fun ω => by simp [signDriftGenerator]
  initial := ae_of_all _ fun _ => rfl
  terminal := ae_of_all _ fun _ => rfl

omit [MeasurableSpace Ω] in
lemma meanSq_le_of_norm_le {E : Type*} [NormedAddCommGroup E] {_ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → E} {B : ℝ} (h : ∀ ω, ‖U ω‖ ≤ B) :
    meanSq P U ≤ ENNReal.ofReal (B ^ 2) := by
  unfold meanSq
  calc ∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P ≤ ∫⁻ _, ENNReal.ofReal (B ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [enorm_sq_eq_ofReal]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h ω) 2)
    _ = ENNReal.ofReal (B ^ 2) := by rw [lintegral_const, measure_univ, mul_one]

end Pump

/-- The real inequality behind `signDrift_not_stabilityFrom`: with `s = √τ_N`, `N s² = 1` and
`40 C s ≤ 1`, the data of `pumpTuple N` against the zero tuple, times `C`, stay below its squared
error `(1 + s)^{2N}`. -/
lemma pump_real_bound {N : ℕ} {s C : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hNs : (N : ℝ) * s ^ 2 = 1)
    (hC : 1 ≤ C) (hCs : 40 * C * s ≤ 1) :
    C * (1 + ∑ i ∈ Finset.range N, (((1 + s) ^ i) ^ 2 * s ^ 2
      + ((1 + s) ^ i + s * ((1 + s) * (1 + s) ^ N - s * (1 + s) ^ i)) ^ 2 * s ^ 2))
      < ((1 + s) ^ N) ^ 2 := by
  set r := 1 + s with hr
  set R := (r ^ N) ^ 2 with hR
  have hr1 : 1 ≤ r := by linarith
  have hRr : R = (r ^ 2) ^ N := by rw [hR, ← pow_mul, ← pow_mul, mul_comm]
  set S := ∑ i ∈ Finset.range N, (r ^ 2) ^ i with hS
  have hgeom : S * (r ^ 2 - 1) = R - 1 := by rw [hS, geom_sum_mul, hRr]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hr2 : 2 * s ≤ r ^ 2 - 1 := by rw [hr]; nlinarith
  have hsS : 2 * s * S ≤ R := by nlinarith
  have hpowle : ∀ i ∈ Finset.range N, r ^ i ≤ r ^ N := fun i hi =>
    pow_le_pow_right₀ hr1 (Finset.mem_range.1 hi).le
  have hterm : ∀ i ∈ Finset.range N, ((r ^ i) ^ 2 * s ^ 2
      + (r ^ i + s * (r * r ^ N - s * r ^ i)) ^ 2 * s ^ 2)
      ≤ s ^ 2 * (3 * (r ^ 2) ^ i) + 8 * s ^ 4 * R := by
    intro i hi
    have h1 := hpowle i hi
    have h0 : 0 ≤ r ^ i := by positivity
    have hB0 : 0 ≤ r ^ i + s * (r * r ^ N - s * r ^ i) := by
      have : 0 ≤ r * r ^ N - s * r ^ i := by nlinarith
      positivity
    have hB : r ^ i + s * (r * r ^ N - s * r ^ i) ≤ r ^ i + 2 * s * r ^ N := by
      have : s * (r * r ^ N - s * r ^ i) ≤ 2 * s * r ^ N := by
        have hrN : 0 ≤ r ^ N := by positivity
        have hsr : s * r ≤ 2 * s := by nlinarith
        have := mul_le_mul_of_nonneg_right hsr hrN
        nlinarith [mul_nonneg (sq_nonneg s) h0]
      linarith
    have hB2 : (r ^ i + s * (r * r ^ N - s * r ^ i)) ^ 2 ≤ 2 * (r ^ i) ^ 2 + 8 * s ^ 2 * R := by
      have := pow_le_pow_left₀ hB0 hB 2
      have : (r ^ i + 2 * s * r ^ N) ^ 2 ≤ 2 * (r ^ i) ^ 2 + 8 * s ^ 2 * R := by
        rw [hR]; nlinarith [sq_nonneg (r ^ i - 2 * s * r ^ N)]
      linarith
    have hpi : (r ^ i) ^ 2 = (r ^ 2) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hs2 : 0 ≤ s ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hB2 hs2]
  have hRHS : ∑ i ∈ Finset.range N, (s ^ 2 * (3 * (r ^ 2) ^ i) + 8 * s ^ 4 * R)
      = s ^ 2 * (3 * S) + N * (8 * s ^ 4 * R) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hS,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := (Finset.sum_le_sum hterm).trans_eq hRHS
  have hQ : 1 + ∑ i ∈ Finset.range N, ((r ^ i) ^ 2 * s ^ 2
      + (r ^ i + s * (r * r ^ N - s * r ^ i)) ^ 2 * s ^ 2) ≤ 1 + 10 * s * R := by
    have h8 : (N : ℝ) * (8 * s ^ 4 * R) = 8 * s ^ 2 * R := by
      rw [show (N : ℝ) * (8 * s ^ 4 * R) = (N * s ^ 2) * (8 * s ^ 2 * R) by ring, hNs, one_mul]
    have hR0 : 0 ≤ R := by positivity
    have h3 : s ^ 2 * (3 * S) ≤ 3 / 2 * s * R := by nlinarith
    have hss : s ^ 2 ≤ s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hss hR0]
  have hBern : 1 + (N : ℝ) * (2 * s) ≤ R := by
    rw [hRr]
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r ^ 2 - 1 by nlinarith) N
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [add_sub_cancel] at this
    nlinarith [mul_le_mul_of_nonneg_left hr2 hN0]
  have hNs' : (N : ℝ) * s = 1 / s := by field_simp; linarith
  have h40 : 40 * C ≤ (N : ℝ) * s := by
    rw [hNs', le_div_iff₀ hs]; linarith
  have hR0 : 0 ≤ R := by positivity
  have hCQ : C * (1 + 10 * s * R) ≤ C + R / 4 := by nlinarith
  calc _ ≤ C * (1 + 10 * s * R) := mul_le_mul_of_nonneg_left hQ (by linarith)
    _ ≤ C + R / 4 := hCQ
    _ < R := by nlinarith


namespace BrownianSetting

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (S : BrownianSetting P 1)

/-- The sign `sgn⁺(B_{t + τ_N} - B_t)` of the increment of `B` over the step of `π_N` that
starts at `t`. -/
def currentSign (N : ℕ) (ω : Ω) (t : ℝ) : ℝ := S.incSign t (t + stepSize 1 N) ω

lemma currentSign_mul_increment (N : ℕ) (i : Fin N) (ω : Ω) :
    S.currentSign N ω (gridTime 1 N i) * increment (S.signWalk N) i ω 0 =
      Real.sqrt (stepSize 1 N) := by
  have ht : gridTime 1 N i + stepSize 1 N = gridTime 1 N ((i : ℕ) + 1) := by
    simp only [gridTime]; push_cast; ring
  rw [S.increment_signWalk N i, currentSign, ht]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one]
  have := S.incSign_sq (gridTime 1 N i) (gridTime 1 N ((i : ℕ) + 1)) ω
  linear_combination Real.sqrt (stepSize 1 N) * this

/-- For every `c` with `|c| ≤ 1`, the generator `signDriftGenerator c` (`b = -y + c x`, `σ = -z`,
`f = x`, `g = x`) satisfies the estimate of Proposition 2.1 from no threshold, with no constant,
on the Wiener space: at `λ₀ = 1`, on `π_{K²}` with the sign walk, the zero tuple (initial value
`0`) and `pumpTuple` (initial value `1`, solving (2.1) for the measurable generator
`pumpGenerator`, whose diffusion coefficient reads the sign of the current increment) have
squared error `(1 + 1/K)^{2K²}`, while the data on the right side are at most
`1 + 10 (1 + 1/K)^{2K²} / K`. -/
theorem signDrift_not_stabilityFrom (c : Ω → ℝ) (hc : ∀ ω, |c ω| ≤ 1)
    (G : Matrix (Fin 1) (Fin 1) ℝ) (β₁ β₂ : ℝ) (N₀ : ℕ) (C : ℝ) :
    ¬ PaperSpec.StabilityFrom P S.filtration 1 (signDriftGenerator c) G β₁ β₂ N₀ C := by
  intro h
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  set K : ℕ := N₀ + ⌈40 * C'⌉₊ + 1 with hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hK40 : 40 * C' ≤ K := by
    have := Nat.le_ceil (40 * C')
    have : ((⌈40 * C'⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (show ⌈40 * C'⌉₊ ≤ K by omega)
    linarith
  set N : ℕ := K * K with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNN : N₀ ≤ N := le_trans (show N₀ ≤ K by omega) (Nat.le_mul_self K)
  set s := Real.sqrt (stepSize 1 N) with hsdef
  have hsK : s = 1 / K := by
    rw [hsdef, stepSize, hNdef, Nat.cast_mul,
      show (1 : ℝ) / (K * K) = (1 / K) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hs0 : 0 < s := by rw [hsK]; positivity
  have hs1 : s ≤ 1 := by rw [hsK, div_le_one (by linarith)]; exact hK1
  have hτ : stepSize 1 N = s ^ 2 := (Real.sq_sqrt (stepSize_nonneg zero_le_one N)).symm
  have hNs : (N : ℝ) * s ^ 2 = 1 := by
    rw [hsK, hNdef, Nat.cast_mul]; field_simp
  have hCs : 40 * C' * s ≤ 1 := by
    rw [hsK, mul_one_div, div_le_one (by linarith)]; exact hK40
  have hW := S.isDrivingMartingale_signWalk hN1
  have key := h N hN1 hNN (S.signWalk N) hW 1 ⟨zero_le_one, le_rfl⟩ 0 0 0
    (zero_inSN _ _ _ _ _) (Sources.zero_admissible _ _ _ _) (memL2At_const _)
    (solvesLambda_one_of_solvesScheme G β₁ β₂ (zero_solvesScheme_signDrift P c N _))
    (pumpTuple N) (pumpGenerator (S.currentSign N) s) 0 unitInit
    (pumpTuple_inSN P _ N _)
    (pumpGenerator_isMeasurable (fun t => S.measurable_incSign _ _) 1)
    (pumpGenerator_coeffIntegrability P _ 1) (Sources.zero_admissible _ _ _ _)
    (memL2At_const _)
    (solvesLambda_one_of_solvesScheme G β₁ β₂
      (pumpTuple_solvesScheme P (S.currentSign_mul_increment N)))
  have hlow : ENNReal.ofReal (((1 + s) ^ N) ^ 2) ≤ errorSq P 1 N 0 (pumpTuple N) := by
    have hX : meanSq P (fun ω => (0 : Tuple Ω 1 1 1 N).X (Fin.last N) ω
        - (pumpTuple N).X (Fin.last N) ω) = ENNReal.ofReal (((1 + s) ^ N) ^ 2) := by
      have := meanSq_smul_single (P := P) (-(1 + s) ^ N)
      rw [neg_sq] at this
      rw [← this]
      congr 1
      funext ω
      simp [pumpTuple, s, neg_smul]
    rw [← hX]
    unfold errorSq
    refine le_trans ?_ (le_self_add)
    refine le_trans ?_ (le_self_add)
    refine le_trans ?_ (le_iSup _ (Fin.last N))
    exact le_self_add
  set A : ℕ → ℝ := fun i => ((1 + s) ^ i) ^ 2 with hA
  set B : ℕ → ℝ := fun i => ((1 + s) ^ i + s * ((1 + s) * (1 + s) ^ N - s * (1 + s) ^ i)) ^ 2
    with hB
  have hQeq : ENNReal.ofReal (1 + ∑ i ∈ Finset.range N, (A i * s ^ 2 + B i * s ^ 2)) =
      ENNReal.ofReal 1 + 0 + ∑ i : Fin N, (0 * ENNReal.ofReal (stepSize 1 N)
        + ENNReal.ofReal (A i) * ENNReal.ofReal (stepSize 1 N)
        + ENNReal.ofReal (B i) * ENNReal.ofReal (stepSize 1 N)) := by
    have hA0 : ∀ i, 0 ≤ A i := fun i => sq_nonneg _
    have hB0 : ∀ i, 0 ≤ B i := fun i => sq_nonneg _
    rw [← Fin.sum_univ_eq_sum_range (fun i => A i * s ^ 2 + B i * s ^ 2),
      ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), add_zero, hτ]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [zero_mul, zero_add, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (hA0 _), ENNReal.ofReal_mul (hB0 _)]
  have hup := key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 1)) le_rfl)
  rw [← hC'] at hup
  have hfin := hlow.trans (hup.trans (mul_le_mul' le_rfl (le_of_le_of_eq ?_ hQeq.symm)))
  · rw [← ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by positivity))] at hfin
    exact absurd hfin (not_le.2 (pump_real_bound hs0 hs1 hNs hC1 hCs))
  gcongr with i
  · rw [ENNReal.ofReal_one]; exact (Acceptance.meanSq_zero_sub_unitInit (P := P)).le
  · exact le_of_eq (by simp [signDriftGenerator, pumpGenerator, meanSq])
  · exact le_of_eq (by simp [signDriftGenerator, pumpGenerator, meanSq])
  · refine meanSq_le_of_norm_le fun ω => ?_
    calc _ = |c ω| * |1 + s| ^ (i : ℕ) := by
          simp [signDriftGenerator, pumpGenerator, Tuple.Θ, pumpTuple, norm_smul, s]
      _ ≤ (1 + s) ^ (i : ℕ) := by
          rw [abs_of_pos (show (0 : ℝ) < 1 + s by linarith)]
          exact mul_le_of_le_one_left (by positivity) (hc ω)
  · refine meanSq_le_of_norm_le fun ω => ?_
    calc _ = |S.currentSign N ω (gridTime 1 N i)|
          * |(1 + s) ^ (i : ℕ) + s * ((1 + s) * (1 + s) ^ N - s * (1 + s) ^ (i : ℕ))|
          * ‖Mat.identity 1‖ := by
          simp [signDriftGenerator, pumpGenerator, Tuple.Θ, pumpTuple, norm_smul, s]
      _ = |(1 + s) ^ (i : ℕ) + s * ((1 + s) * (1 + s) ^ N - s * (1 + s) ^ (i : ℕ))| := by
          rw [currentSign, S.abs_incSign, norm_identity_one, one_mul, mul_one]
      _ ≤ _ := (abs_of_nonneg ?_).le
    have hle : (1 + s) ^ (i : ℕ) ≤ (1 + s) ^ N :=
      pow_le_pow_right₀ (by linarith) (Nat.le_of_lt i.isLt)
    have h0 : 0 ≤ (1 + s) * (1 + s) ^ N - s * (1 + s) ^ (i : ℕ) := by
      have hN0 : 0 ≤ (1 + s) ^ N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hle hs0.le]
    positivity

/-- The counterexample `futureDrift S` of Proposition 2.4 satisfies the estimate of
Proposition 2.1 from no threshold, with no constant: the hypothesis of `moc_bwd_imp_inherited`
fails at it. -/
theorem futureDrift_not_stabilityFrom (N₀ : ℕ) (C : ℝ) :
    ¬ PaperSpec.StabilityFrom P S.filtration 1 S.futureDrift 1 (1 / 2) (1 / 2) N₀ C :=
  S.signDrift_not_stabilityFrom _ (fun ω => (S.abs_incSign _ _ ω).le) 1 _ _ N₀ C

/-- The adapted generator `constDrift` (`b = -y + x`, `σ = -z`, `f = x`, `g = x`) satisfies the
estimate of Proposition 2.1 from no threshold, with no constant: the estimate fails through the
second generator alone. -/
theorem constDrift_not_stabilityFrom (N₀ : ℕ) (C : ℝ) :
    ¬ PaperSpec.StabilityFrom P S.filtration 1 (constDrift (Ω := Ω)) 1 (1 / 2) (1 / 2) N₀ C :=
  S.signDrift_not_stabilityFrom _ (fun _ => abs_one.le) 1 _ _ N₀ C

end BrownianSetting

namespace PaperSpec

variable {n m d : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ m0} {T : ℝ} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
  {β₁ β₂ : ℝ}

lemma StabilityFrom.mono {N₀ N₁ : ℕ} {C : ℝ} (h : StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C)
    (hN : N₀ ≤ N₁) : StabilityFrom P 𝓕 T gen G β₁ β₂ N₁ C :=
  fun N hN1 hNN => h N hN1 (hN.trans hNN)

lemma StabilityFromAdapted.mono {N₀ N₁ : ℕ} {C : ℝ}
    (h : StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C) (hN : N₀ ≤ N₁) :
    StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₁ C :=
  fun N hN1 hNN => h N hN1 (hN.trans hNN)

/-- The estimate of Proposition 2.1 against every second generator implies it against the
adapted ones. -/
lemma StabilityFrom.adapted {N₀ : ℕ} {C : ℝ} (h : StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C) :
    StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C :=
  fun N hN hNN W hW lam hlam u s ξ₀ hu hs hξ₀ hsu u' gen' s' ξ₀' hu' hm hci _ hs' hξ₀' hsu' =>
    h N hN hNN W hW lam hlam u s ξ₀ hu hs hξ₀ hsu u' gen' s' ξ₀' hu' hm hci hs' hξ₀' hsu'

end PaperSpec

namespace Acceptance

/-- The estimate of Proposition 2.1 with adapted coefficients from `N₀` with constant `C`, for
an adapted generator, is `SourceStable` at every `N ≥ N₀`, `λ ∈ [0, 1]` and initial value. -/
lemma sourceStable_of_stabilityFromAdapted {n m d : ℕ} {T : ℝ} {Ω : Type}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ m0}
    {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ} {N₀ : ℕ} {C : ℝ}
    (hmeas : gen.IsMeasurable (m0 := m0) T) (hci : CoeffIntegrability P 𝓕 T gen)
    (had : gen.IsAdapted 𝓕 T) (hst : PaperSpec.StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C)
    {N : ℕ} (hN : 1 ≤ N) (hNN : N₀ ≤ N) {W : Fin (N + 1) → Ω → Vec d}
    (hW : IsDrivingMartingale P 𝓕 T N W) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {ξ₀ : Ω → Vec n} (hξ₀ : MemL2At P (𝓕 0) ξ₀) :
    SourceStable P 𝓕 T N G β₁ β₂ lam ξ₀ gen W C := by
  intro u s hu hs hsu u' s' hu' hs' hsu'
  refine (hst N hN hNN W hW lam hlam u s ξ₀ hu hs hξ₀ hsu u' gen s' ξ₀ hu' hmeas hci had hs' hξ₀
    hsu').trans_eq ?_
  congr 1
  simp [sourceGap, meanSq]

/-- **Proposition 2.4 with adapted coefficients and the threshold of Proposition 2.1**: every
threshold from which the estimate of Proposition 2.1 with adapted coefficients holds serves the
continuation step. -/
theorem moc_bwd_imp_inherited_adapted : PaperSpec.moc_bwd_imp_inherited_adapted := by
  intro n m d hn hm hd T hT Ω m0 P hP 𝓕 ξ₀ gen G α β₁ β₂ L hH had N₀ hN₀ C hC hst N hN hNN W hW
    lam₀ hlam₀ hwp
  have hK := contConstant_nonneg hT.le G β₁ β₂ L
  refine ⟨contLength C (contConstant T G β₁ β₂ L), contLength_mem_Ioo hC.le hK,
    fun lam hlam => ?_⟩
  have hstab := sourceStable_of_stabilityFromAdapted hH.measurable hH.integrable.coeff had hst hN
    hNN hW ⟨hlam₀.1, hlam₀.2.le⟩ hH.integrable.init
  have hstep := uniquelySolvable_add hT hN had hH.lipschitz hH.integrable.coeff hC.le
    (mul_sq_contLength_le hC.le hK (sub_nonneg.2 hlam.1.1) (by linarith [hlam.1.2])) hstab hwp
  rwa [add_sub_cancel] at hstep

/-- The hypotheses of `moc_bwd_imp_inherited_adapted` hold together on the coin space with
`T = 1`: the linear generator is adapted and satisfies (H.1) with the initial value `coinInit`,
`G = I_1`, `α = β₁ = β₂ = L = 1`; the estimate of Proposition 2.1 with adapted coefficients holds
from some `N₀` with some `C > 0`, and for every `N ≥ N₀` the coin walk is a driving martingale and
(2.3) is uniquely solvable for all admissible sources at every `λ₀ ∈ [0, 1)`. -/
theorem moc_bwd_imp_inherited_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧
        PaperSpec.StabilityFromAdapted coinMeasure coinFiltration 1 (linearGenerator CoinSpace 1)
          1 1 1 N₀ C ∧
        ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
        IsDrivingMartingale coinMeasure coinFiltration 1 N (coinWalk 1 N) ∧
        ∀ lam₀ ∈ Set.Ico (0 : ℝ) 1,
          UniquelySolvable coinMeasure coinFiltration 1 N 1 1 1 lam₀ coinInit
            (linearGenerator CoinSpace 1) (coinWalk 1 N) := by
  have hH := coin_assumptionH1
  have had : (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 :=
    linearGenerator_isAdapted coinFiltration 1
  obtain ⟨N₀, hN₀, C, hC, hst⟩ := (PaperSpec.stab_exp_adapted_iff.1 stab_exp_adapted) 1 1 1
    one_pos one_pos one_pos 1 one_pos CoinSpace _ coinMeasure inferInstance coinFiltration
    (linearGenerator CoinSpace 1) 1 1 1 1 1 hH.measurable hH.monotone hH.lipschitz
    hH.integrable.coeff had
  obtain ⟨N₁, hN₁, h⟩ := coin_uniquelySolvable
  refine ⟨inferInstance, hH, had, max N₀ N₁, le_max_of_le_left hN₀, C, hC,
    hst.mono (le_max_left _ _), fun N hNN => ⟨hN₀.trans ((le_max_left _ _).trans hNN),
      isDrivingMartingale_coinWalk one_pos (hN₀.trans ((le_max_left _ _).trans hNN)),
      fun lam₀ hlam₀ => h N ((le_max_right _ _).trans hNN) lam₀ ⟨hlam₀.1, hlam₀.2.le⟩⟩⟩

/-- Proposition 2.1 as printed, its estimate taken against every measurable second generator
satisfying (H.1)(3), fails on the completed Wiener space for a generator that is adapted and
satisfies (H.1): `constDrift`, with the initial value `1`, `G = I_1`, `α = 1`,
`β₁ = β₂ = 1/2`, `L = 2`, satisfies the estimate from no threshold with no constant. -/
theorem stabilityFrom_fails_adapted :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit (BrownianSetting.constDrift (Ω := Ω))
        1 1 (1 / 2) (1 / 2) 2 ∧
      (BrownianSetting.constDrift (Ω := Ω)).IsAdapted S.filtration 1 ∧
      ∀ (N₀ : ℕ) (C : ℝ), ¬ PaperSpec.StabilityFrom P S.filtration 1
        (BrownianSetting.constDrift (Ω := Ω)) 1 (1 / 2) (1 / 2) N₀ C := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  exact ⟨Ω, _, P, inferInstance, S,
    signDriftGenerator_assumptionH1 (c := fun _ : Ω => (1 : ℝ)) measurable_const
      (fun _ => abs_one) P S.filtration 1 (memL2At_const _),
    BrownianSetting.constDrift_isAdapted _ 1, S.constDrift_not_stabilityFrom⟩

/-- The counterexample of `moc_bwd_imp_admissible` does not refute `moc_bwd_imp_inherited`: on
the completed Wiener space, `futureDrift S` satisfies (H.1), is not adapted, and satisfies the
estimate of Proposition 2.1 from no threshold with no constant, so the hypothesis of
`moc_bwd_imp_inherited` fails at it. -/
theorem moc_bwd_imp_inherited_futureDrift :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : BrownianSetting P 1),
      AssumptionH1 P S.filtration 1 unitInit S.futureDrift 1 1 (1 / 2) (1 / 2) 2 ∧
      ¬ S.futureDrift.IsAdapted S.filtration 1 ∧
      ∀ (N₀ : ℕ) (C : ℝ),
        ¬ PaperSpec.StabilityFrom P S.filtration 1 S.futureDrift 1 (1 / 2) (1 / 2) N₀ C := by
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  exact ⟨Ω, _, P, inferInstance, S, S.futureDrift_assumptionH1, S.not_futureDrift_isAdapted,
    S.futureDrift_not_stabilityFrom⟩

end Acceptance

end MVFBSDE
