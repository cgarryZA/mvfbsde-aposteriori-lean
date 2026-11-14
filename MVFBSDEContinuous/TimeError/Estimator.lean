/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.GridTuple

/-!
# The estimator of the grid values of the continuous solution

For a solution `(X, Y, Z)` of (1.1) under (H.1), (H.2) and adapted coefficients, with finite path
regularity `R_π`, the estimator (3.1) of the tuple `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` of `𝒮_N` driven by
the Brownian grid values is at most `K (ω̄(τ_N)² + R_π)`, with `K` depending only on `T`, `L` and
`d`. Its initial and terminal terms vanish; its forward and backward residuals are an Itô integral
against its Euler sum plus a time integral against its Euler sum.

* `timeErrorConst T L d` is `K`.
* `estimator_gridTuple_le_of` is the bound for any factor `c` of the matrix Itô bound, with
  `timeErrorConst T L c`; `estimator_gridTuple_le` is the case `c = d`.
* `estimator_gridTuple_le_of_lipschitz` is the same bound from (H.1)(2) and (H.1)(3) alone: the
  monotonicity (H.1)(1) is not used.
-/

noncomputable section

open MeasureTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

lemma measurable_itoIntegral (S : BrownianSetting P d) {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) (t : ℝ) : Measurable (S.itoIntegral hH t) := by
  have h : ∀ a : Fin k, Measurable fun ω => ∑ l, stochasticIntegralBrownian (S.motion.W l)
      S.filtration (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) t ω :=
    fun a => Finset.measurable_sum _ fun l _ =>
      ((stochasticIntegralBrownian_stronglyAdapted _ _ _ _ _ _ _ t).mono
        (S.filtration.le t)).measurable
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ h)

lemma itoIntegral_zero_ae (S : BrownianSetting P d) {T : ℝ} {k : ℕ} {H : ℝ → Ω → Mat k d}
    (hH : IsItoIntegrand P S.filtration T H) : S.itoIntegral hH 0 =ᵐ[P] 0 := by
  have h : ∀ a l, stochasticIntegralBrownian (S.motion.W l) S.filtration
      (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) 0
      =ᵐ[P] 0 := fun a l =>
    stochasticIntegralBrownian_ae_zero_of_nonpos _ _ _ _ _ _ _ le_rfl
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (h a)] with ω hω
  have he : ∀ a, S.itoIntegral hH 0 ω a = ∑ l, stochasticIntegralBrownian (S.motion.W l)
      S.filtration (S.isBrownianFiltration l) (fun ω s => extendByZero T H s ω (a, l))
      (hH.measurable_entry a l) (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) 0 ω :=
    fun a => rfl
  ext a
  rw [he]
  simp [hω a]

lemma setIntegral_Icc_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (t : ℝ) : ∫ s in Set.Icc t t, f s = 0 := by
  simp [Set.Icc_self]

lemma setIntegral_Icc_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {T : ℝ} (hf : IntegrableOn f (Set.Icc 0 T)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ∫ s in Set.Icc 0 T, f s = (∫ s in Set.Icc 0 t, f s) + ∫ s in Set.Icc t T, f s := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le ht.2, ← intervalIntegral.integral_of_le (ht.1.trans ht.2)]
  refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hf.mono_set (Set.Icc_subset_Icc le_rfl ht.2)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    exact hf.mono_set (Set.Icc_subset_Icc ht.1 le_rfl)

/-- A coefficient of an adapted generator, Lipschitz with constant `L` and square integrable at
`(0, δ₀)`, evaluated at the grid triple of a tuple of `𝒮_N`, lies in `L²(𝓕_{t_j})`. -/
lemma memL2At_coeff {𝓕 : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {N : ℕ}
    {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u) {L : ℝ}
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F)
    (hφ : ∀ t ∈ Set.Icc 0 T, ∀ μ ∈ P2 (Triple n m d),
      Measurable[(𝓕 t).prod inferInstance] fun p : Ω × Triple n m d => φ p.1 t p.2 μ)
    (hL : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t))
    (h0 : ∀ t ∈ Set.Icc 0 T, MemL2At P (𝓕 t) fun ω => φ ω t 0 (Measure.dirac 0)) (j : Fin N) :
    MemL2At P (𝓕 (gridTime T N j)) fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) := by
  have htj : gridTime T N j ∈ Set.Icc 0 T :=
    ⟨gridTime_nonneg hT.le N j, gridTime_le_T hT (by omega)⟩
  have hsm : StronglyMeasurable[𝓕 (gridTime T N j)]
      fun ω => φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)) :=
    (measurable_comp_prodMk (φ := fun ω θ => φ ω (gridTime T N j) θ (law P (u.Θ j)))
      (hφ _ htj _ (law_mem_P2 (hu.memLp_Θ j))) (hu.stronglyMeasurable_Θ j).measurable
      ).stronglyMeasurable
  exact ⟨hsm, memLp_of_isLipschitzW2 (hL.mono fun ω h => h _ htj) (h0 _ htj).2 (hu.memLp_Θ j)
    (hsm.mono (𝓕.le _)).aestronglyMeasurable⟩

/-- The constant `K = (2d + 4T)(2T + 8L²(T + 1)) + 2d + 1` of the bound of the estimator. -/
def timeErrorConst (T L : ℝ) (d : ℕ) : ℝ :=
  (2 * d + 4 * T) * (2 * T + 8 * L ^ 2 * (T + 1)) + 2 * d + 1

lemma timeErrorConst_pos {T : ℝ} (hT : 0 < T) (L : ℝ) (d : ℕ) : 0 < timeErrorConst T L d := by
  unfold timeErrorConst; positivity

/-- The arithmetic of the constant `K`. -/
lemma final_arith {T : ℝ} (hT : 0 ≤ T) (L : ℝ) (d : ℕ) (r Rs Rz : ℝ≥0∞) :
    (2 * ((d : ℝ≥0∞) * (2 * r ^ 2 * ENNReal.ofReal T + 2 * ENNReal.ofReal (4 * L ^ 2)
        * (ENNReal.ofReal T * Rs + Rz)))
      + 2 * (ENNReal.ofReal T * (2 * r ^ 2 * ENNReal.ofReal T + 2 * ENNReal.ofReal (4 * L ^ 2)
        * (ENNReal.ofReal T * Rs + Rz))))
      + (2 * ((d : ℝ≥0∞) * Rz) + 2 * (ENNReal.ofReal T * (2 * r ^ 2 * ENNReal.ofReal T
        + 2 * ENNReal.ofReal (4 * L ^ 2) * (ENNReal.ofReal T * Rs + Rz))))
      ≤ ENNReal.ofReal (timeErrorConst T L d) * (r ^ 2 + (Rs + Rz)) := by
  set Q := r ^ 2 + (Rs + Rz) with hQ
  set B := 2 * r ^ 2 * ENNReal.ofReal T + 2 * ENNReal.ofReal (4 * L ^ 2)
        * (ENNReal.ofReal T * Rs + Rz) with hB
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have ed : (d : ℝ≥0∞) = ENNReal.ofReal d := by simp
  have hk : B ≤ ENNReal.ofReal (2 * T + 8 * L ^ 2 * (T + 1)) * Q := by
    have h1 : 2 * r ^ 2 * ENNReal.ofReal T ≤ ENNReal.ofReal (2 * T) * Q := by
      calc 2 * r ^ 2 * ENNReal.ofReal T = ENNReal.ofReal (2 * T) * r ^ 2 := by
            rw [ENNReal.ofReal_mul (by norm_num), ← e2]; ring
        _ ≤ _ := by gcongr; exact le_self_add
    have h2 : 2 * ENNReal.ofReal (4 * L ^ 2) * (ENNReal.ofReal T * Rs + Rz)
        ≤ ENNReal.ofReal (8 * L ^ 2 * (T + 1)) * Q := by
      have h3 : ENNReal.ofReal T * Rs + Rz ≤ ENNReal.ofReal (T + 1) * (Rs + Rz) := by
        rw [mul_add]
        refine add_le_add (by gcongr; linarith) ?_
        calc Rz = 1 * Rz := (one_mul _).symm
          _ ≤ _ := by
            gcongr
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      calc 2 * ENNReal.ofReal (4 * L ^ 2) * (ENNReal.ofReal T * Rs + Rz)
          ≤ 2 * ENNReal.ofReal (4 * L ^ 2) * (ENNReal.ofReal (T + 1) * (Rs + Rz)) := by gcongr
        _ = ENNReal.ofReal (8 * L ^ 2 * (T + 1)) * (Rs + Rz) := by
          rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
        _ ≤ _ := by gcongr; exact le_add_self
    calc B ≤ ENNReal.ofReal (2 * T) * Q + ENNReal.ofReal (8 * L ^ 2 * (T + 1)) * Q :=
          add_le_add h1 h2
      _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hRz : Rz ≤ Q := le_trans le_add_self le_add_self
  calc _ = ENNReal.ofReal (2 * d + 4 * T) * B + ENNReal.ofReal (2 * d) * Rz := by
        rw [show (2 * (d : ℝ) + 4 * T) = 2 * d + 2 * T + 2 * T by ring,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ← e2, ← ed]
        ring
    _ ≤ ENNReal.ofReal (2 * d + 4 * T) * (ENNReal.ofReal (2 * T + 8 * L ^ 2 * (T + 1)) * Q)
          + ENNReal.ofReal (2 * d) * Q := by gcongr
    _ = ENNReal.ofReal ((2 * d + 4 * T) * (2 * T + 8 * L ^ 2 * (T + 1)) + 2 * d) * Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        gcongr
        unfold timeErrorConst
        linarith

/-- **The estimator of the grid values, for a given factor of the Itô bound, from (H.1)(2) and
(H.1)(3).** Under the Lipschitz condition with constant `L` and the integrability of (H.1),
adapted coefficients and (H.2) with modulus `ρ`, for a solution `(X, Y, Z)` of (1.1) with
`R_π < ∞` and `N ≥ 1`, if the matrix Itô integral differs from its Euler sum by at most `cI`
times the `L²` distance of the integrands, then the estimator of `(X_{t_i}, Y_{t_i}, Z̄_i, 0)`
driven by the Brownian grid values is at most `K (ρ(τ_N)² + R_π)` with
`K = timeErrorConst T L cI`. -/
theorem estimator_gridTuple_le_of_lipschitz (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {L : ℝ}
    (hLip : LipschitzH1 P T gen L) (hInt : IntegrabilityH1 P S.filtration T ξ₀ gen)
    (had : gen.IsAdapted S.filtration T) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z)
    (hR : pathRegularity P S.filtration T N X Y Z < ∞) (cI : ℕ)
    (hItoC : ∀ {k : ℕ} {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H)
      (V : Fin N → Ω → Mat k d),
      (∀ j : Fin N, StronglyMeasurable[S.filtration (gridTime T N j)] (V j)) →
      (∀ j, MemLp (V j) 2 P) → ∀ i : Fin N,
      meanSq P (fun ω => S.itoIntegral hH (gridTime T N (i + 1)) ω - S.itoIntegral hH 0 ω
        - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω))
      ≤ (cI : ℝ≥0∞) * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
          ‖H s ω - V j ω‖ₑ ^ 2 ∂volume ∂P) :
    estimator P T N ξ₀ gen (S.gridW T N) (gridTuple P S.filtration T N X Y Z)
      ≤ ENNReal.ofReal (timeErrorConst T L cI)
        * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z) := by
  classical
  set 𝓕 := S.filtration with h𝓕
  set u := gridTuple P 𝓕 T N X Y Z with hu_def
  obtain ⟨hX2, hY2, hu⟩ := inSN_gridTuple hT hN hsol.X_mem hsol.Y_mem hsol.Z_mem hR
    (S.gridW T N)
  have hL : 0 ≤ L := hLip.nonneg
  set τ := stepSize T N with hτ_def
  set r := ρ (ENNReal.ofReal τ) with hr
  set c := ENNReal.ofReal (4 * L ^ 2) with hc
  set Rs := regSup P T N X Y with hRs
  set Rz := ∑ j, regZ P 𝓕 T N Z j with hRz
  set Bmaj := 2 * r ^ 2 * ENNReal.ofReal T + 2 * c * (ENNReal.ofReal T * Rs + Rz) with hBmaj
  set B : Fin N → Ω → ℝ≥0∞ := fun j => coeffMajorant P
    (Set.Icc (gridTime T N j) (gridTime T N (j + 1))) r c (tripleExt T X Y Z) (u.Θ j) with hB
  have hBsum : ∑ j, ∫⁻ ω, B j ω ∂P ≤ Bmaj :=
    sum_lintegral_coeffMajorant_le hT hN hsol.X_mem hsol.Y_mem hsol.Z_mem r c
  have hΘm := measurable_tripleExt hsol.X_mem.measurable hsol.Y_mem.measurable
    hsol.Z_mem.measurable
  have hθm : ∀ j, Measurable (u.Θ j) := fun j =>
    ((hu.stronglyMeasurable_Θ j).mono (𝓕.le _)).measurable
  have hBm : ∀ j, Measurable (B j) := fun j => measurable_coeffMajorant _ _ _ hΘm (hθm j)
  have hθP2 : ∀ j, law P (u.Θ j) ∈ P2 (Triple n m d) := fun j => law_mem_P2 (hu.memLp_Θ j)
  have hΘP2 : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      law P (tripleProcess X Y Z s) ∈ P2 (Triple n m d) :=
    (ae_memLp_tripleProcess hX2 hY2 hsol.Z_mem).mono fun s hs => law_mem_P2 hs
  have htj : ∀ j : Fin N, gridTime T N j ∈ Set.Icc 0 T := fun j =>
    ⟨gridTime_nonneg hT.le N j, gridTime_le_T hT (by omega)⟩
  have hcellτ : ∀ j : Fin N, ∀ s ∈ Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
      |s - gridTime T N j| ≤ τ := by
    intro j s hs
    rw [abs_of_nonneg (by linarith [hs.1])]
    have := gridTime_succ_sub' T N j
    linarith [hs.2]
  -- the coefficient bound, for each coefficient
  have hcoeff : ∀ {F : Type} [NormedAddCommGroup F]
      (φ : Ω → ℝ → Triple n m d → Measure (Triple n m d) → F),
      (∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
        ∀ μ ∈ P2 (Triple n m d), ‖φ ω t θ μ - φ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
        ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (φ ω t)) →
      ∀ j : Fin N, ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖φ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
          - φ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))‖ₑ ^ 2 ≤ B j ω := by
    intro F _ φ hg j
    exact ae_lintegral_coeff_le hL hρ.monotone hg measurableSet_Icc (cell_subset hT j) (htj j)
      (hcellτ j) (tripleProcess X Y Z) (tripleExt T X Y Z) hΘm
      (fun s hs ω => tripleProcess_eq_tripleExt X Y Z (cell_subset hT j hs) ω)
      (ae_restrict_of_ae_restrict_of_subset (cell_subset hT j) hΘP2) (u.Θ j) (hθm j) (hθP2 j)
  have hgb : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.b ω t θ μ - gen.b ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).1, fun t ht => (hl.1 t ht).1⟩
  have hgσ : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.σ ω t θ μ - gen.σ ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.1, fun t ht => (hl.1 t ht).2.1⟩
  have hgf : ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ θ : Triple n m d,
      ∀ μ ∈ P2 (Triple n m d), ‖gen.f ω t θ μ - gen.f ω s θ μ‖ₑ ≤ ρ (ENNReal.ofReal |t - s|)) ∧
      ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) := by
    filter_upwards [hρ.ae, hLip.ae] with ω h2 hl
    exact ⟨fun t ht s hs θ μ hμ => (h2 t ht s hs θ μ hμ).2.2, fun t ht => (hl.1 t ht).2.2⟩
  have hLσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hLip.ae.mono fun ω h t ht => (h.1 t ht).2.1
  have hLb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hLip.ae.mono fun ω h t ht => (h.1 t ht).1
  have hLf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hLip.ae.mono fun ω h t ht => (h.1 t ht).2.2
  -- the Itô part of a residual
  have hito : ∀ {k : ℕ} {H : ℝ → Ω → Mat k d} (hHi : IsItoIntegrand P 𝓕 T H)
      (V : Fin N → Ω → Mat k d), (∀ j : Fin N, MemL2At P (𝓕 (gridTime T N j)) (V j)) →
      (∀ j : Fin N, ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖H s ω - V j ω‖ₑ ^ 2 ≤ B j ω) → ∀ i : Fin N,
      meanSq P (fun ω => S.itoIntegral hHi (gridTime T N (i + 1)) ω - S.itoIntegral hHi 0 ω
        - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω))
        ≤ (cI : ℝ≥0∞) * Bmaj := by
    intro k H hHi V hV hHV i
    refine (hItoC hHi V (fun j => (hV j).1) (fun j => (hV j).2)
      i).trans ?_
    exact mul_le_mul_right ((Finset.sum_le_sum fun j _ => lintegral_mono_ae (hHV j)).trans
      hBsum) _
  -- the time-integral part of a residual
  have hdrift : ∀ {k : ℕ} (g : Ω → ℝ → Vec k) (v : Fin N → Ω → Vec k),
      (∀ᵐ ω ∂P, IntegrableOn (g ω) (Set.Icc 0 T)) →
      (∀ j : Fin N, ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        ‖g ω s - v j ω‖ₑ ^ 2 ≤ B j ω) → ∀ i : Fin N,
      meanSq P (fun ω => (∫ s in Set.Icc 0 (gridTime T N (i + 1)), g ω s)
        - ∑ j ∈ Finset.Iic i, τ • v j ω) ≤ ENNReal.ofReal T * Bmaj := by
    intro k g v hg hgv i
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal T * ∑ j, B j ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hg, ae_all_iff.2 hgv] with ω h1 h2
          exact (sq_integral_sub_euler_le hT hN h1 (fun j => v j ω) i).trans
            (mul_le_mul_right (Finset.sum_le_sum fun j _ => h2 j) _)
      _ = ENNReal.ofReal T * ∑ j, ∫⁻ ω, B j ω ∂P := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hBm j),
            lintegral_finsetSum _ fun j _ => hBm j]
      _ ≤ _ := mul_le_mul_right hBsum _
  have hWm : ∀ j : Fin N, Measurable (increment (S.gridW T N) j) := fun j =>
    (S.measurable_W _).sub (S.measurable_W _)
  have hmv : ∀ {k : ℕ} {V : Ω → Mat k d} {w : Ω → Vec d}, Measurable V → Measurable w →
      Measurable fun ω => Mat.mulVec (V ω) (w ω) := fun hV hw =>
    Mat.mulVecL.continuous₂.measurable.comp (hV.prodMk hw)
  have h0 : gridTime T N ((0 : Fin (N + 1)) : ℕ) = 0 := by simp [gridTime]
  have hT0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  -- the forward residual
  have hfwd : ∀ i : Fin N, meanSq P (fun ω => u.X i.succ ω - u.X 0 ω - ∑ j ∈ Finset.Iic i,
      (stepSize T N • gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
        + Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)))
          (increment (S.gridW T N) j ω)))
      ≤ 2 * ((cI : ℝ≥0∞) * Bmaj) + 2 * (ENNReal.ofReal T * Bmaj) := by
    intro i
    set t' := gridTime T N ((i : ℕ) + 1) with ht'_def
    have ht' : t' ∈ Set.Icc 0 T := ⟨gridTime_nonneg hT.le N _, gridTime_le_T hT (by omega)⟩
    have hVσ := memL2At_coeff hT hu gen.σ had.σ hLσ hInt.coeff.σ
    have heq : (fun ω => u.X i.succ ω - u.X 0 ω - ∑ j ∈ Finset.Iic i,
        (stepSize T N • gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
          + Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)))
            (increment (S.gridW T N) j ω)))
        =ᵐ[P] fun ω => (S.itoIntegral hsol.σ_mem t' ω - S.itoIntegral hsol.σ_mem 0 ω
          - ∑ j ∈ Finset.Iic i, Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω)
            (law P (u.Θ j))) (increment (S.gridW T N) j ω))
          + ((∫ s in Set.Icc 0 t', gen.b ω s (tripleProcess X Y Z s ω)
              (law P (tripleProcess X Y Z s)))
            - ∑ j ∈ Finset.Iic i, stepSize T N • gen.b ω (gridTime T N j) (u.Θ j ω)
              (law P (u.Θ j))) := by
      filter_upwards [hsol.forward t' ht', hsol.forward 0 hT0, itoIntegral_zero_ae S hsol.σ_mem]
        with ω h1 h2 h3
      have hX0 : u.X 0 ω = X 0 ω := by
        change X (gridTime T N ((0 : Fin (N + 1)) : ℕ)) ω = X 0 ω
        rw [h0]
      have hXi : u.X i.succ ω = X t' ω := rfl
      rw [hXi, hX0, h1, h2, h3, setIntegral_Icc_self, Finset.sum_add_distrib]
      simp only [Pi.zero_apply, add_zero]
      abel
    rw [meanSq_congr_ae heq]
    have hItoM : AEStronglyMeasurable (fun ω => S.itoIntegral hsol.σ_mem t' ω
        - S.itoIntegral hsol.σ_mem 0 ω - ∑ j ∈ Finset.Iic i, Mat.mulVec
          (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))) (increment (S.gridW T N) j ω))
        P :=
      (((measurable_itoIntegral S hsol.σ_mem t').sub (measurable_itoIntegral S hsol.σ_mem 0)).sub
        (Finset.measurable_sum _ fun j _ => hmv (((hVσ j).1.mono (𝓕.le _)).measurable)
          (hWm j))).aestronglyMeasurable
    refine (meanSq_add_le hItoM).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_right (hito hsol.σ_mem _ hVσ (hcoeff gen.σ hgσ) i) _
    · exact mul_le_mul_right (hdrift (fun ω s => gen.b ω s (tripleProcess X Y Z s ω)
        (law P (tripleProcess X Y Z s))) (fun j ω => gen.b ω (gridTime T N j) (u.Θ j ω)
          (law P (u.Θ j))) hsol.b_integrable (hcoeff gen.b hgb) i) _
  -- the backward residual
  have hbwd : ∀ i : Fin N, meanSq P (fun ω => u.Y i.succ ω - u.Y 0 ω + ∑ j ∈ Finset.Iic i,
      (stepSize T N • gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
        - Mat.mulVec (u.Z j ω) (increment (S.gridW T N) j ω)) - u.M i.succ ω)
      ≤ 2 * ((cI : ℝ≥0∞) * Rz) + 2 * (ENNReal.ofReal T * Bmaj) := by
    intro i
    set t' := gridTime T N ((i : ℕ) + 1) with ht'_def
    have ht' : t' ∈ Set.Icc 0 T := ⟨gridTime_nonneg hT.le N _, gridTime_le_T hT (by omega)⟩
    have heq : (fun ω => u.Y i.succ ω - u.Y 0 ω + ∑ j ∈ Finset.Iic i,
        (stepSize T N • gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
          - Mat.mulVec (u.Z j ω) (increment (S.gridW T N) j ω)) - u.M i.succ ω)
        =ᵐ[P] fun ω => (S.itoIntegral hsol.Z_mem t' ω - S.itoIntegral hsol.Z_mem 0 ω
          - ∑ j ∈ Finset.Iic i, Mat.mulVec (zBar P 𝓕 T N Z j ω) (increment (S.gridW T N) j ω))
          + -((∫ s in Set.Icc 0 t', gen.f ω s (tripleProcess X Y Z s ω)
              (law P (tripleProcess X Y Z s)))
            - ∑ j ∈ Finset.Iic i, stepSize T N • gen.f ω (gridTime T N j) (u.Θ j ω)
              (law P (u.Θ j))) := by
      filter_upwards [hsol.backward t' ht', hsol.backward 0 hT0,
        itoIntegral_zero_ae S hsol.Z_mem, hsol.f_integrable] with ω h1 h2 h3 h4
      have hY0 : u.Y 0 ω = Y 0 ω := by
        change Y (gridTime T N ((0 : Fin (N + 1)) : ℕ)) ω = Y 0 ω
        rw [h0]
      have hYi : u.Y i.succ ω = Y t' ω := rfl
      have hM : u.M i.succ ω = 0 := rfl
      have hZ : ∀ j, u.Z j ω = zBar P 𝓕 T N Z j ω := fun j => rfl
      rw [hYi, hY0, hM, h1, h2, h3, setIntegral_Icc_split h4 ht', Finset.sum_sub_distrib]
      simp only [hZ, Pi.zero_apply, sub_zero]
      abel
    rw [meanSq_congr_ae heq]
    have hZb := memL2At_zBar hT hsol.Z_mem (N := N)
    have hItoM : AEStronglyMeasurable (fun ω => S.itoIntegral hsol.Z_mem t' ω
        - S.itoIntegral hsol.Z_mem 0 ω - ∑ j ∈ Finset.Iic i, Mat.mulVec (zBar P 𝓕 T N Z j ω)
          (increment (S.gridW T N) j ω)) P :=
      (((measurable_itoIntegral S hsol.Z_mem t').sub (measurable_itoIntegral S hsol.Z_mem 0)).sub
        (Finset.measurable_sum _ fun j _ => hmv (((hZb j).1.mono (𝓕.le _)).measurable)
          (hWm j))).aestronglyMeasurable
    refine (meanSq_add_le hItoM).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_right (hItoC hsol.Z_mem _
        (fun j => (hZb j).1) (fun j => (hZb j).2) i) _
    · have hneg : ∀ (D : Ω → Vec m), meanSq P (fun ω => -D ω) = meanSq P D := fun D => by
        simp [meanSq]
      rw [hneg (fun ω => (∫ s in Set.Icc 0 t', gen.f ω s (tripleProcess X Y Z s ω)
          (law P (tripleProcess X Y Z s))) - ∑ j ∈ Finset.Iic i, stepSize T N
            • gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)))]
      exact mul_le_mul_right (hdrift (fun ω s => gen.f ω s (tripleProcess X Y Z s ω)
        (law P (tripleProcess X Y Z s))) (fun j ω => gen.f ω (gridTime T N j) (u.Θ j ω)
          (law P (u.Θ j))) hsol.f_integrable (hcoeff gen.f hgf) i) _
  -- the initial and terminal terms
  have hzero : ∀ {k : ℕ} {U : Ω → Vec k}, U =ᵐ[P] 0 → meanSq P U = 0 := fun hU => by
    rw [meanSq_congr_ae hU]; simp [meanSq]
  have hA0 : meanSq P (fun ω => u.X 0 ω - ξ₀ ω) = 0 := by
    refine hzero ?_
    filter_upwards [hsol.forward 0 hT0, itoIntegral_zero_ae S hsol.σ_mem] with ω h1 h2
    have hX0 : u.X 0 ω = X 0 ω := by
      change X (gridTime T N ((0 : Fin (N + 1)) : ℕ)) ω = X 0 ω
      rw [h0]
    rw [Pi.zero_apply, hX0, h1, h2, setIntegral_Icc_self]
    simp
  have hXT : u.X (Fin.last N) = X T := by
    change X (gridTime T N (Fin.last N : ℕ)) = X T
    rw [gridTime_last hN]
  have hYT : u.Y (Fin.last N) = Y T := by
    change Y (gridTime T N (Fin.last N : ℕ)) = Y T
    rw [gridTime_last hN]
  have hAT : meanSq P (fun ω => u.Y (Fin.last N) ω
      - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N)))) = 0 := by
    refine hzero ?_
    filter_upwards [hsol.backward T ⟨hT.le, le_rfl⟩] with ω h1
    rw [Pi.zero_apply, hXT, hYT, h1, setIntegral_Icc_self]
    simp
  have hPR : pathRegularity P 𝓕 T N X Y Z = Rs + Rz := pathRegularity_eq P 𝓕 T N X Y Z
  calc estimator P T N ξ₀ gen (S.gridW T N) u
      ≤ 0 + 0 + (2 * ((cI : ℝ≥0∞) * Bmaj) + 2 * (ENNReal.ofReal T * Bmaj))
        + (2 * ((cI : ℝ≥0∞) * Rz) + 2 * (ENNReal.ofReal T * Bmaj)) := by
        unfold estimator
        rw [hA0, hAT]
        exact add_le_add (add_le_add le_rfl (iSup_le hfwd)) (iSup_le hbwd)
    _ ≤ _ := by
        rw [zero_add, zero_add, hPR]
        exact final_arith hT.le L cI r Rs Rz


/-- **The estimator of the grid values, for a given factor of the Itô bound.** Under (H.1) with
constants `G, α, β₁, β₂, L`, adapted coefficients and (H.2) with modulus `ρ`, for a solution
`(X, Y, Z)` of (1.1) with `R_π < ∞` and `N ≥ 1`, if the matrix Itô integral differs from its
Euler sum by at most `cI` times the `L²` distance of the integrands, then the estimator of
`(X_{t_i}, Y_{t_i}, Z̄_i, 0)` driven by the Brownian grid values is at most
`K (ρ(τ_N)² + R_π)` with `K = timeErrorConst T L cI`. -/
theorem estimator_gridTuple_le_of (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted S.filtration T) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z)
    (hR : pathRegularity P S.filtration T N X Y Z < ∞) (cI : ℕ)
    (hItoC : ∀ {k : ℕ} {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H)
      (V : Fin N → Ω → Mat k d),
      (∀ j : Fin N, StronglyMeasurable[S.filtration (gridTime T N j)] (V j)) →
      (∀ j, MemLp (V j) 2 P) → ∀ i : Fin N,
      meanSq P (fun ω => S.itoIntegral hH (gridTime T N (i + 1)) ω - S.itoIntegral hH 0 ω
        - ∑ j ∈ Finset.Iic i, Mat.mulVec (V j ω) (increment (S.gridW T N) j ω))
      ≤ (cI : ℝ≥0∞) * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
          ‖H s ω - V j ω‖ₑ ^ 2 ∂volume ∂P) :
    estimator P T N ξ₀ gen (S.gridW T N) (gridTuple P S.filtration T N X Y Z)
      ≤ ENNReal.ofReal (timeErrorConst T L cI)
        * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z) :=
  estimator_gridTuple_le_of_lipschitz S hT hN hH.lipschitz hH.integrable had hρ hsol hR cI hItoC

/-- **The estimator of the grid values.** Under (H.1) with constants `G, α, β₁, β₂, L`, adapted
coefficients and (H.2) with modulus `ρ`, for a solution `(X, Y, Z)` of (1.1) with `R_π < ∞` and
`N ≥ 1`, the estimator of `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` driven by the Brownian grid values is at
most `K (ρ(τ_N)² + R_π)`. -/
theorem estimator_gridTuple_le (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {G : Matrix (Fin m) (Fin n) ℝ}
    {α β₁ β₂ L : ℝ} (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted S.filtration T) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z)
    (hR : pathRegularity P S.filtration T N X Y Z < ∞) :
    estimator P T N ξ₀ gen (S.gridW T N) (gridTuple P S.filtration T N X Y Z)
      ≤ ENNReal.ofReal (timeErrorConst T L d)
        * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z) :=
  estimator_gridTuple_le_of S hT hN hH had hρ hsol hR d fun hH V hV hV2 i =>
    meanSq_ito_sub_euler_le S hT hN hH V hV hV2 i

end MVFBSDE.ItoStep
