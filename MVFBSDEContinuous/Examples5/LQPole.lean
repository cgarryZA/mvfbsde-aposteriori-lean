/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQGeneralControl
import MVFBSDEContinuous.Examples5.CuckerSmaleY1

/-!
# (5.1) has no solution where `η` has a pole

Write `r = √(c_x/c_α)` and `a = c_α r`. If `a cosh(rT) + c_g sinh(rT) ≤ 0`, the denominator of
`η` of (5.2) vanishes at some `t* ∈ [0, T)` and nowhere on `(t*, T]`, and `η_t² ≥ κ/(t - t*)²`
there (`lqEta_pole`), so `∫_{(t*, T]} η² = ∞` (`lintegral_lqEta_sq_eq_top`). For a solution of
(5.1), `Z = σ η` almost everywhere on `[t₁, T] × Ω` for every `t₁ > t*` (`lq_Z_eq_of_den_Icc`,
the identification of `lq_Z_of_den` on a subinterval), hence for almost every `ω` almost
everywhere on `(t*, T]` (`lq_Z_eq_of_den_Ioc`, over a sequence `t₁ ↓ t*`); with `σ > 0` this
contradicts `Z ∈ ℳ²` (`lq_not_solves_of_pole`).

* `ItoStep.lintegral_sq_itoIntegral_sub`: the Itô isometry for an increment.
* `ItoStep.ae_eq_of_increment_bound_Icc`: `ItoStep.ae_eq_of_increment_bound` on `[t₁, T]`, from
  increment bounds on `[t₀, T]`, `t₀ < t₁`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A real random variable of `L²` has a finite second moment. -/
lemma lintegral_sq_ne_top_of_memLp {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≠ ⊤ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    hf.2
  simpa [enorm_eq_nnnorm] using h.ne

/-- A coordinate of the Itô integral is square integrable. -/
lemma memLp_itoIntegral_apply {d k : ℕ} (S : BrownianSetting P d) {T : ℝ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k) (r : ℝ) :
    MemLp (fun ω => S.itoIntegral hH r ω a) 2 P := by
  let I : Fin d → Ω → ℝ := fun l =>
    stochasticIntegralBrownian (S.motion.W l) S.filtration (S.isBrownianFiltration l)
      (fun ω s => extendByZero T H s ω (a, l)) (hH.measurable_entry a l)
      (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) r
  have hI : ∀ ω, S.itoIntegral hH r ω a = ∑ l, I l ω := fun ω => rfl
  simp only [hI]
  exact memLp_finsetSum _ fun l _ => stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _

/-- The Itô isometry from `0`, over `(0, t]`. -/
lemma lintegral_sq_itoIntegral_Ioc {d k : ℕ} (S : BrownianSetting P d) {T : ℝ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫⁻ ω, (‖S.itoIntegral hH t ω a‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Ioc (0 : ℝ) t,
          (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ᵐ ω ∂P, (‖S.itoIntegral hH 0 ω a‖₊ : ℝ≥0∞) ^ 2 = 0 := by
      filter_upwards [itoIntegral_zero_ae S hH] with ω hω
      simp [hω]
    rw [lintegral_congr_ae this]
    simp
  · rw [S.lintegral_sq_itoIntegral_apply hH a hpos]
    refine Finset.sum_congr rfl fun l _ => lintegral_congr fun ω => ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **The Itô isometry for an increment.** For `0 ≤ t ≤ u`,
`𝔼|(∫_t^u H dW)_a|² = ∑_l 𝔼 ∫_{(t, u]} |H^{al}|²`. -/
theorem lintegral_sq_itoIntegral_sub {d k : ℕ} (S : BrownianSetting P d) {T : ℝ}
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k) {t u : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) :
    ∫⁻ ω, (‖S.itoIntegral hH u ω a - S.itoIntegral hH t ω a‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Ioc t u,
          (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
  classical
  let I : Fin d → ℝ → Ω → ℝ := fun l u =>
    stochasticIntegralBrownian (S.motion.W l) S.filtration (S.isBrownianFiltration l)
      (fun ω s => extendByZero T H s ω (a, l)) (hH.measurable_entry a l)
      (hH.progressive_entry a l) (hH.lintegral_entry_lt_top a l) u
  have hI : ∀ r ω, S.itoIntegral hH r ω a = ∑ l, I l r ω := fun r ω => rfl
  have hMmem : ∀ r, MemLp (fun ω => S.itoIntegral hH r ω a) 2 P := fun r => by
    simp only [hI]
    exact memLp_finsetSum _ fun l _ => stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _
  have hMm : StronglyMeasurable[S.filtration t] (fun ω => S.itoIntegral hH t ω a) := by
    simp only [hI]
    exact Finset.stronglyMeasurable_fun_sum _ fun l _ =>
      stochasticIntegralBrownian_stronglyAdapted _ _ _ _ _ _ _ t
  have horth : ∫ ω, S.itoIntegral hH t ω a
      * (S.itoIntegral hH u ω a - S.itoIntegral hH t ω a) ∂P = 0 := by
    have e : (fun ω => S.itoIntegral hH t ω a
        * (S.itoIntegral hH u ω a - S.itoIntegral hH t ω a))
        = fun ω => ∑ l, S.itoIntegral hH t ω a * (I l u ω - I l t ω) := by
      funext ω
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hI, ← hI]
    rw [e, integral_finsetSum]
    · refine Finset.sum_eq_zero fun l _ => ?_
      exact LevyStochCalc.Brownian.Ito.integral_mul_increment_eq_zero (S.motion.W l)
        (S.isBrownianFiltration l) _ (hH.measurable_entry a l) (hH.progressive_entry a l)
        (hH.lintegral_entry_lt_top a l) (hMmem t) hMm.aestronglyMeasurable htu
    · intro l _
      exact (hMmem t).integrable_mul ((stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _).sub
        (stochasticIntegralBrownian_memLp _ _ _ _ _ _ _ _))
  have hsum := lintegral_sq_sum_of_orthogonal (P := P)
    ![fun ω => S.itoIntegral hH t ω a,
      fun ω => S.itoIntegral hH u ω a - S.itoIntegral hH t ω a]
    (fun i => by
      fin_cases i
      · exact hMmem t
      · exact (hMmem u).sub (hMmem t))
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact horth
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Matrix.cons_val_zero]
        rw [← horth]; congr 1; funext ω; ring
      · exact absurd rfl hij)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_sub_cancel] at hsum
  have hmeas : ∀ l : Fin d, Measurable fun p : Ω × ℝ =>
      (‖extendByZero T H p.2 p.1 (a, l)‖₊ : ℝ≥0∞) ^ 2 := fun l =>
    ((EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp
      hH.measurable).nnnorm.coe_nnreal_ennreal.pow_const 2
  have hsplit : ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Ioc (0 : ℝ) u,
        (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
      = ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Ioc (0 : ℝ) t,
          (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
        + ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Ioc t u,
          (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← lintegral_add_left ((hmeas l).lintegral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) t)))]
    refine lintegral_congr fun ω => ?_
    rw [← Ioc_union_Ioc_eq_Ioc ht htu, lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun v hv hv' => (not_lt.2 hv.2) hv'.1)]
  rw [lintegral_sq_itoIntegral_Ioc S hH a (ht.trans htu), lintegral_sq_itoIntegral_Ioc S hH a ht,
    hsplit] at hsum
  have hfin : ∑ l : Fin d, ∫⁻ ω, ∫⁻ s in Ioc (0 : ℝ) t,
      (‖extendByZero T H s ω (a, l)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P ≠ ⊤ := by
    rw [← lintegral_sq_itoIntegral_Ioc S hH a ht]
    exact lintegral_sq_ne_top_of_memLp (hMmem t)
  exact ((ENNReal.add_right_inj hfin).1 hsum).symm

set_option maxHeartbeats 1000000 in
-- The proof elaborates one long chain of lower-integral estimates.
/-- **Identifying the control on a subinterval.** If `c` is continuous on `[t₀, T]` and the
increments of row `a` of `∫ H dW` satisfy
`𝔼|M_u - M_t - ∑_l c_l(u) (W^l_u - W^l_t)|² ≤ K (u - t) (G_u - G_t) + K (u - t)²` for
`t₀ ≤ t ≤ u ≤ T`, with `G` monotone on `[t₀, T]`, then `H^{a l} = c_l`
`dt ⊗ dP`-almost everywhere on `[t₁, T] × Ω`, for every `t₁ ∈ (t₀, T]`. -/
theorem ae_eq_of_increment_bound_Icc {d k : ℕ} (S : BrownianSetting P d) {T : ℝ} (hT : 0 < T)
    {H : ℝ → Ω → Mat k d} (hH : IsItoIntegrand P S.filtration T H) (a : Fin k)
    {c : ℝ → Fin d → ℝ} (hcm : Measurable c) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁ : t₁ ≤ T) (hc : ContinuousOn c (Icc t₀ T)) {K : ℝ} (hK : 0 ≤ K) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Icc t₀ T))
    (hR : ∀ t u, t₀ ≤ t → t ≤ u → u ≤ T → ∫⁻ ω, (‖S.itoIntegral hH u ω a
        - S.itoIntegral hH t ω a - ∑ l : Fin d, c u l * ((S.motion.W l).W u ω
          - (S.motion.W l).W t ω)‖₊ : ℝ≥0∞) ^ 2 ∂P
      ≤ ENNReal.ofReal (K * (u - t) * (G u - G t) + K * (u - t) ^ 2)) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc t₁ T))), ∀ l, H p.2 p.1 (a, l) = c p.2 l := by
  classical
  set F : Ω × ℝ → ℝ≥0∞ := fun p => ∑ l : Fin d,
    (‖extendByZero T H p.2 p.1 (a, l) - c p.2 l‖₊ : ℝ≥0∞) ^ 2 with hFdef
  have hHe : ∀ l, Measurable fun p : Ω × ℝ => extendByZero T H p.2 p.1 (a, l) := fun l =>
    (EuclideanSpace.proj (a, l) : Mat k d →L[ℝ] ℝ).continuous.measurable.comp hH.measurable
  have hce : ∀ l, Measurable fun p : Ω × ℝ => c p.2 l := fun l =>
    (measurable_pi_apply l).comp (hcm.comp measurable_snd)
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun l _ =>
    ((hHe l).sub (hce l)).nnnorm.coe_nnreal_ennreal.pow_const 2
  have ht₀T : t₀ ≤ T := ht₀₁.le.trans ht₁
  have hGT : G t₀ ≤ G T := hG ⟨le_rfl, ht₀T⟩ ⟨ht₀T, le_rfl⟩ ht₀T
  set G' : ℝ → ℝ := fun r => G (max r t₀) with hG'
  have hG'm : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ T → G' r₁ ≤ G' r₂ := fun r₁ r₂ h h2 =>
    hG ⟨le_max_right _ _, max_le (h.trans h2) ht₀T⟩ ⟨le_max_right _ _, max_le h2 ht₀T⟩
      (max_le_max h le_rfl)
  -- the bound for each grid
  have hbound : ∀ (N : ℕ), 1 ≤ N → stepSize T N ≤ t₁ - t₀ → ∀ η : ℝ, 0 ≤ η →
      (∀ j : Fin N, t₀ ≤ gridTime T N j →
        ∀ s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1)), ∀ l,
          |c (gridTime T N (j + 1)) l - c s l| ≤ η) →
      ∫⁻ p, F p ∂(P.prod (volume.restrict (Icc t₁ T)))
        ≤ 2 * ENNReal.ofReal (K * stepSize T N * (G T - G t₀) + K * T * stepSize T N)
          + 2 * ENNReal.ofReal (d * η ^ 2 * T) := by
    intro N hN hNδ η hη hcη
    set δ := stepSize T N with hδdef
    have hδ : 0 < δ := stepSize_pos' hT hN
    have hNδ' : (N : ℝ) * δ = T := by simp only [δ, stepSize]; field_simp
    have hNT : gridTime T N N = T := by simp only [gridTime, stepSize]; field_simp
    have hj1T : ∀ j : Fin N, gridTime T N ((j : ℕ) + 1) ≤ T := fun j => by
      have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
      rwa [hNT] at this
    set late : Finset (Fin N) := Finset.univ.filter fun j => t₀ ≤ gridTime T N j with hlate
    set early : Finset (Fin N) :=
      (Finset.univ : Finset (Fin N)).filter (fun j : Fin N => ¬ t₀ ≤ gridTime T N j)
    set v : Fin N → Fin d → ℝ := fun j =>
      if t₀ ≤ gridTime T N j then c (gridTime T N (j + 1)) else 0 with hvdef
    have hcell_sub : ∀ j : Fin N, Ioc (gridTime T N j) (gridTime T N (j + 1)) ⊆ Icc 0 T :=
      fun j s hs => ⟨(gridTime_nonneg hT.le N j).trans hs.1.le, hs.2.trans (hj1T j)⟩
    -- the late cells cover `[t₁, T]`
    have hcover : ∀ ω, ∫⁻ s in Icc t₁ T, F (ω, s)
        ≤ ∑ j ∈ late, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)), F (ω, s) := by
      intro ω
      rw [← lintegral_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2
        fun x hi hj => hij (cell_eq_of_mem hT hi hj)) (fun j _ => measurableSet_Ioc)]
      refine lintegral_mono_set fun s hs => ?_
      have hs0 : s ∈ Ioc 0 T := ⟨lt_of_le_of_lt ht₀ (ht₀₁.trans_le hs.1), hs.2⟩
      obtain ⟨j, hj⟩ := mem_cell_of_mem_Ioc hT hN hs0
      refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
      have := gridTime_succ_sub' T N j
      linarith [hj.2, hs.1]
    -- the pointwise split on a late cell
    have hsplit : ∀ j ∈ late, ∀ ω, ∀ s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1)),
        F (ω, s) ≤ 2 * ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
          + 2 * ENNReal.ofReal (d * η ^ 2) := by
      intro j hj ω s hs
      have hjl : t₀ ≤ gridTime T N j := (Finset.mem_filter.1 hj).2
      have hv : v j = c (gridTime T N (j + 1)) := by simp only [v, if_pos hjl]
      have h1 : ∀ l, (‖extendByZero T H s ω (a, l) - c s l‖₊ : ℝ≥0∞) ^ 2
          ≤ 2 * (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
            + 2 * ENNReal.ofReal (η ^ 2) := by
        intro l
        have := sq_nnnorm_sub_le_two_mul (extendByZero T H s ω (a, l) - v j l) (c s l - v j l)
        rw [show extendByZero T H s ω (a, l) - v j l - (c s l - v j l)
          = extendByZero T H s ω (a, l) - c s l by ring] at this
        refine this.trans ?_
        rw [mul_add]
        gcongr
        rw [sq_nnnorm_eq_ofReal_sq]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hcη j hjl s hs l
        rw [abs_sub_comm, ← hv] at this
        nlinarith [abs_nonneg (c s l - v j l), sq_abs (c s l - v j l)]
      calc F (ω, s) ≤ ∑ l : Fin d, (2 * (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
            + 2 * ENNReal.ofReal (η ^ 2)) := Finset.sum_le_sum fun l _ => h1 l
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
            ring
    have hA : ∀ j : Fin N, Measurable fun p : Ω × ℝ => ∑ l : Fin d,
        (‖extendByZero T H p.2 p.1 (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2 := fun j =>
      Finset.measurable_fun_sum _ fun l _ =>
        ((hHe l).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2
    set A : Fin N → ℝ≥0∞ := fun j => ∫⁻ ω, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
      ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P with hAdef
    set B : Fin N → ℝ≥0∞ := fun j => ∫⁻ ω, (‖S.itoIntegral hH (gridTime T N (j + 1)) ω a
        - S.itoIntegral hH (gridTime T N j) ω a
        - ∑ l : Fin d, v j l * ((S.motion.W l).W (gridTime T N (j + 1)) ω
          - (S.motion.W l).W (gridTime T N j) ω)‖₊ : ℝ≥0∞) ^ 2 ∂P with hBdef
    -- the Euler bound, summed over all cells
    have hAB : ∑ j, A j ≤ ∑ j, B j := by
      have h1 := row_sub_euler_sq_ge S hT hN hH a v
      rw [row_sub_euler_sq_eq S hT hN hH a v] at h1
      refine le_trans (le_of_eq ?_) h1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← lintegral_finsetSum _ fun l _ => ?_]
      · refine lintegral_congr fun ω => ?_
        rw [lintegral_finsetSum]
        intro l _
        exact (((hHe l).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2).comp
          measurable_prodMk_left
      · exact (((hHe l).sub measurable_const).nnnorm.coe_nnreal_ennreal.pow_const 2
          ).lintegral_prod_right'
    -- on the early cells, both sides are the Itô isometry
    have hearly : ∀ j ∉ late, A j = B j := by
      intro j hj
      have hjl : ¬ t₀ ≤ gridTime T N j := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hv : v j = 0 := by simp only [v, if_neg hjl]
      simp only [A, B, hv, Pi.zero_apply, sub_zero, zero_mul, Finset.sum_const_zero]
      rw [lintegral_sq_itoIntegral_sub S hH a (gridTime_nonneg hT.le N j)
        (gridTime_lt_succ hT hN j).le]
      rw [← lintegral_finsetSum _ fun l _ => ?_]
      · refine lintegral_congr fun ω => ?_
        rw [lintegral_finsetSum]
        intro l _
        exact (((hHe l)).nnnorm.coe_nnreal_ennreal.pow_const 2).comp measurable_prodMk_left
      · exact ((hHe l).nnnorm.coe_nnreal_ennreal.pow_const 2).lintegral_prod_right'
    have hearly_fin : ∑ j ∈ early, A j ≠ ⊤ := by
      refine ENNReal.sum_ne_top.2 fun j hj => ?_
      have hj' : j ∉ late := fun h => (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 h).2
      rw [hearly j hj']
      have hjl : ¬ t₀ ≤ gridTime T N j := (Finset.mem_filter.1 hj).2
      have hv : v j = 0 := by simp only [v, if_neg hjl]
      simp only [B, hv, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      exact lintegral_sq_ne_top_of_memLp ((memLp_itoIntegral_apply S hH a _).sub
        (memLp_itoIntegral_apply S hH a _))
    have hlateAB : ∑ j ∈ late, A j ≤ ∑ j ∈ late, B j := by
      have e1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j : Fin N => t₀ ≤ gridTime T N j) A
      have e2 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j : Fin N => t₀ ≤ gridTime T N j) B
      have e3 : ∑ j ∈ early, B j
          = ∑ j ∈ early, A j :=
        Finset.sum_congr rfl fun j hj => (hearly j fun h =>
          (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 h).2).symm
      rw [← e1, ← e2, e3] at hAB
      exact ENNReal.le_of_add_le_add_right hearly_fin hAB
    -- the late cells, from the increment bound
    have hlateB : ∑ j ∈ late, B j
        ≤ ENNReal.ofReal (K * δ * (G T - G t₀) + K * T * δ) := by
      calc ∑ j ∈ late, B j
          ≤ ∑ j ∈ late, ENNReal.ofReal (K * δ * (G' (gridTime T N (j + 1))
              - G' (gridTime T N j)) + K * δ ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjl : t₀ ≤ gridTime T N j := (Finset.mem_filter.1 hj).2
            have hv : v j = c (gridTime T N (j + 1)) := by simp only [v, if_pos hjl]
            have hj1 : t₀ ≤ gridTime T N ((j : ℕ) + 1) :=
              hjl.trans (gridTime_lt_succ hT hN j).le
            have h := hR (gridTime T N j) (gridTime T N (j + 1)) hjl
              (gridTime_lt_succ hT hN j).le (hj1T j)
            rw [gridTime_succ_sub'] at h
            simp only [B, hv]
            simp only [G', max_eq_left hjl, max_eq_left hj1]
            exact h
        _ ≤ ∑ j : Fin N, ENNReal.ofReal (K * δ * (G' (gridTime T N (j + 1))
              - G' (gridTime T N j)) + K * δ ^ 2) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ENNReal.ofReal (∑ j : Fin N, (K * δ * (G' (gridTime T N (j + 1))
              - G' (gridTime T N j)) + K * δ ^ 2)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            have := hG'm _ _ (gridTime_lt_succ hT hN j).le (hj1T j)
            have : 0 ≤ G' (gridTime T N (j + 1)) - G' (gridTime T N j) := by linarith
            positivity
        _ = _ := by
            congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_grid_telescope hN,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [G', max_eq_left ht₀T, max_eq_right ht₀]
            rw [← hNδ']
            ring
    calc ∫⁻ p, F p ∂(P.prod (volume.restrict (Icc t₁ T)))
        = ∫⁻ ω, ∫⁻ s in Icc t₁ T, F (ω, s) ∂volume ∂P := lintegral_prod _ hFm.aemeasurable
      _ ≤ ∫⁻ ω, (∑ j ∈ late, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)), F (ω, s))
          ∂P := lintegral_mono fun ω => hcover ω
      _ ≤ ∫⁻ ω, (∑ j ∈ late, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
            (2 * ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
              + 2 * ENNReal.ofReal (d * η ^ 2))) ∂P := by
          refine lintegral_mono fun ω => Finset.sum_le_sum fun j hj => ?_
          exact setLIntegral_mono' measurableSet_Ioc fun s hs => hsplit j hj ω s hs
      _ = ∑ j ∈ late, (2 * A j + 2 * ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ) := by
          rw [lintegral_finsetSum _ fun j _ => ?_]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hin : ∀ ω, ∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)),
                (2 * ∑ l : Fin d, (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2
                  + 2 * ENNReal.ofReal (d * η ^ 2))
                = 2 * (∫⁻ s in Ioc (gridTime T N j) (gridTime T N (j + 1)), ∑ l : Fin d,
                    (‖extendByZero T H s ω (a, l) - v j l‖₊ : ℝ≥0∞) ^ 2)
                  + 2 * ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ := by
              intro ω
              rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
                setLIntegral_const, Real.volume_Ioc, gridTime_succ_sub']
            rw [lintegral_congr hin, lintegral_add_right _ measurable_const,
              lintegral_const_mul _ ((hA j).lintegral_prod_right'), lintegral_const,
              measure_univ, mul_one]
          · exact (((hA j).const_mul 2).add measurable_const).lintegral_prod_right'
              (ν := volume.restrict (Ioc (gridTime T N j) (gridTime T N (j + 1))))
      _ = 2 * ∑ j ∈ late, A j
            + ∑ j ∈ late, 2 * ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * ENNReal.ofReal (K * δ * (G T - G t₀) + K * T * δ)
            + ∑ j : Fin N, 2 * ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ := by
          gcongr ?_ + ?_
          · gcongr; exact hlateAB.trans hlateB
          · exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := by
          congr 1
          have e : ENNReal.ofReal (d * η ^ 2 * T)
              = N * (ENNReal.ofReal (d * η ^ 2) * ENNReal.ofReal δ) := by
            rw [← hNδ', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
          rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the integral of `F` vanishes
  have hQ : ∫⁻ p, F p ∂(P.prod (volume.restrict (Icc t₁ T))) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
    rw [zero_add]
    have hε' : (0 : ℝ) < ε := hε
    set B : ℝ := 2 * K * (G T - G t₀ + T) with hB
    have hB0 : 0 ≤ B := by have := hT.le; have : 0 ≤ G T - G t₀ := by linarith
                           positivity
    set η : ℝ := Real.sqrt (ε / (4 * (d + 1) * T)) with hη
    have hη0 : 0 < η := Real.sqrt_pos.2 (by positivity)
    have hη2 : 2 * (d * η ^ 2 * T) ≤ ε / 2 := by
      rw [hη, Real.sq_sqrt (by positivity)]
      have : (d : ℝ) * (ε / (4 * (d + 1) * T)) * T ≤ ε / 4 := by
        rw [show (d : ℝ) * (ε / (4 * (d + 1) * T)) * T = d / (d + 1) * (ε / 4) by
          field_simp]
        have : (d : ℝ) / (d + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      linarith
    obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη0
    have hgap : 0 < t₁ - t₀ := sub_pos.2 ht₀₁
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ₀ + T / (t₁ - t₀) + 2 * T * B / ε + 1)
    have hpos1 : 0 ≤ T / δ₀ := by positivity
    have hpos2 : 0 ≤ T / (t₁ - t₀) := by positivity
    have hpos3 : 0 ≤ 2 * T * B / ε := by positivity
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := by linarith
      exact_mod_cast this.le
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hδ : stepSize T N < δ₀ := by
      simp only [stepSize]
      rw [div_lt_iff₀ hNpos]
      have : T / δ₀ < N := by linarith
      rwa [div_lt_iff₀ hδ₀, mul_comm] at this
    have hδgap : stepSize T N ≤ t₁ - t₀ := by
      simp only [stepSize]
      rw [div_le_iff₀ hNpos]
      have : T / (t₁ - t₀) < N := by linarith
      rw [div_lt_iff₀ hgap, mul_comm] at this
      exact this.le
    have hδB : 2 * (K * stepSize T N * (G T - G t₀) + K * T * stepSize T N) ≤ ε / 2 := by
      have e : 2 * (K * stepSize T N * (G T - G t₀) + K * T * stepSize T N)
          = B * T / N := by simp only [hB, stepSize]; ring
      rw [e, div_le_iff₀ hNpos]
      have : 2 * T * B / ε < N := by linarith
      rw [div_lt_iff₀ hε'] at this
      nlinarith
    have hNT : gridTime T N N = T := by simp only [gridTime, stepSize]; field_simp
    have hcells : ∀ j : Fin N, t₀ ≤ gridTime T N j →
        ∀ s ∈ Ioc (gridTime T N j) (gridTime T N (j + 1)), ∀ l,
          |c (gridTime T N (j + 1)) l - c s l| ≤ η := by
      intro j hj s hs l
      have hj1 : gridTime T N ((j : ℕ) + 1) ≤ T := by
        have := gridTime_mono hT.le N (show (j : ℕ) + 1 ≤ N by omega)
        rwa [hNT] at this
      have hsI : s ∈ Icc t₀ T := ⟨hj.trans hs.1.le, hs.2.trans hj1⟩
      have htI : gridTime T N ((j : ℕ) + 1) ∈ Icc t₀ T := ⟨hj.trans (by linarith [hs.1, hs.2]), hj1⟩
      have hdist : dist (gridTime T N ((j : ℕ) + 1)) s < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2])]
        have := gridTime_succ_sub' T N j
        linarith [hs.1]
      have h := hunif _ htI _ hsI hdist
      have := dist_le_pi_dist (c (gridTime T N ((j : ℕ) + 1))) (c s) l
      rw [Real.dist_eq] at this
      linarith
    refine (hbound N hN1 hδgap η hη0.le hcells).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by
        have := stepSize_nonneg hT.le N
        have : 0 ≤ G T - G t₀ := by linarith
        positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have hF0 := (lintegral_eq_zero_iff hFm).1 hQ
  have hmem : ∀ᵐ p ∂(P.prod (volume.restrict (Icc t₁ T))), p.2 ∈ Icc t₁ T := by
    rw [ae_iff]
    have : {p : Ω × ℝ | ¬ p.2 ∈ Icc t₁ T} = univ ×ˢ (Icc t₁ T)ᶜ := by ext p; simp
    rw [this, Measure.prod_prod]
    simp
  filter_upwards [hF0, hmem] with p hp hpI l
  have hpI' : p.2 ∈ Icc 0 T := ⟨ht₀.trans (ht₀₁.le.trans hpI.1), hpI.2⟩
  have h1 := (Finset.sum_eq_zero_iff.1 hp) l (Finset.mem_univ _)
  simp only [extendByZero, Set.indicator_of_mem hpI', pow_eq_zero_iff, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_eq_zero, nnnorm_eq_zero,
    sub_eq_zero] at h1
  exact h1

end MVFBSDE.ItoStep

namespace MVFBSDE

section Pole

variable {cα cx cg T : ℝ}

/-- Where `a cosh(rT) + c_g sinh(rT) ≤ 0` (`r = √(c_x/c_α)`, `a = c_α r`), the denominator of
`η` vanishes at some `t* ∈ [0, T)`, and for some `κ > 0` it does not vanish on `(t*, T]`, where
`η_t² ≥ κ/(t - t*)²`. -/
theorem lqEta_pole (hcα : 0 < cα) (hcx : 0 < cx) (hT : 0 < T)
    (hc : ¬ 0 < cα * √(cx / cα) * cosh (√(cx / cα) * T) + cg * sinh (√(cx / cα) * T)) :
    ∃ t' ∈ Ico 0 T, ∃ κ > 0, ∀ t ∈ Ioc t' T,
      lqEtaDen cα cx cg T t ≠ 0 ∧ κ / (t - t') ^ 2 ≤ lqEta cα cx cg T t ^ 2 := by
  have hD0 : lqEtaDen cα cx cg T 0 ≤ 0 := by
    rw [lqEtaDen_eq, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hc)
  have hcont : ContinuousOn (lqEtaDen cα cx cg T) (Icc 0 T) := by
    unfold lqEtaDen; fun_prop
  set r := √(cx / cα) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hcx hcα)
  set a := cα * r with ha_def
  have ha : 0 < a := mul_pos hcα hr
  set E : ℝ → ℝ := fun t => exp (2 * r * (T - t)) with hE
  have hD : ∀ t, lqEtaDen cα cx cg T t = a - cg + (a + cg) * E t := fun t => rfl
  have hDT : lqEtaDen cα cx cg T T = 2 * a := by rw [hD]; simp [hE]; ring
  have hE0 : 1 < E 0 := by
    simp only [hE]; exact one_lt_exp_iff.2 (by nlinarith)
  have hneg : a + cg < 0 := by
    by_contra hge
    push Not at hge
    have : lqEtaDen cα cx cg T 0 = 2 * a + (a + cg) * (E 0 - 1) := by rw [hD]; ring
    nlinarith
  obtain ⟨t', ht', h0⟩ := intermediate_value_Icc hT.le hcont ⟨hD0, by rw [hDT]; linarith⟩
  have ht'T : t' < T := lt_of_le_of_ne ht'.2 fun h => by rw [h, hDT] at h0; linarith
  set Λ := -(a + cg) * E t' * (2 * r) with hΛ
  have hΛ0 : 0 < Λ := by
    have : 0 < E t' := exp_pos _
    have : 0 < -(a + cg) := by linarith
    positivity
  refine ⟨t', ⟨ht'.1, ht'T⟩, (a * (2 * a) / Λ) ^ 2, by positivity, fun t ht => ?_⟩
  have hdt : 0 < t - t' := sub_pos.2 ht.1
  have hEt : E t = E t' * exp (-(2 * r * (t - t'))) := by
    simp only [hE, ← exp_add]; ring_nf
  have hexp1 : exp (-(2 * r * (t - t'))) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hexp2 := add_one_le_exp (-(2 * r * (t - t')))
  have hEt'pos : 0 < E t' := exp_pos _
  have hDt : lqEtaDen cα cx cg T t = -(a + cg) * (E t' - E t) := by
    have : lqEtaDen cα cx cg T t' = 0 := h0
    rw [hD] at this ⊢; linarith
  have hDpos : 0 < lqEtaDen cα cx cg T t := by
    rw [hDt, hEt]
    have : 0 < E t' - E t' * exp (-(2 * r * (t - t'))) := by nlinarith
    have : 0 < -(a + cg) := by linarith
    positivity
  have hDle : lqEtaDen cα cx cg T t ≤ Λ * (t - t') := by
    rw [hDt, hEt, hΛ]
    have : 0 < -(a + cg) := by linarith
    have : E t' - E t' * exp (-(2 * r * (t - t'))) ≤ E t' * (2 * r * (t - t')) := by nlinarith
    nlinarith
  set Nu := a - cg - (a + cg) * E t with hNu
  have hNu2 : 2 * a ≤ Nu := by
    have : 0 < E t := exp_pos _
    nlinarith
  have hη : lqEta cα cx cg T t = -a * (Nu / lqEtaDen cα cx cg T t) := by
    simp only [lqEta, hD, hNu, ← hr_def, ← ha_def, hE]; ring
  refine ⟨hDpos.ne', ?_⟩
  have h1 : a * (2 * a) / (Λ * (t - t')) ≤ a * Nu / lqEtaDen cα cx cg T t :=
    div_le_div₀ (by nlinarith) (mul_le_mul_of_nonneg_left hNu2 ha.le) hDpos hDle
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  calc (a * (2 * a) / Λ) ^ 2 / (t - t') ^ 2 = (a * (2 * a) / (Λ * (t - t'))) ^ 2 := by
        field_simp
    _ ≤ (a * Nu / lqEtaDen cα cx cg T t) ^ 2 := h2
    _ = _ := by rw [hη]; ring

/-- At a pole `t'` with `η_t² ≥ κ/(t - t')²` on `(t', T]`, `∫_{(t', T]} η² = ∞`. -/
theorem lintegral_lqEta_sq_eq_top {t' : ℝ} (ht' : t' < T) {κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ t ∈ Ioc t' T, κ / (t - t') ^ 2 ≤ lqEta cα cx cg T t ^ 2) :
    ∫⁻ t in Ioc t' T, ENNReal.ofReal (lqEta cα cx cg T t ^ 2) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun x => ?_
  have hTt : 0 < T - t' := sub_pos.2 ht'
  set ε := min ((T - t') / 2) (κ / (4 * ((x : ℝ) + 1))) with hε
  have hx0 : (0 : ℝ) ≤ x := x.2
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hε1 : ε ≤ (T - t') / 2 := min_le_left _ _
  have hε2 : ε ≤ κ / (4 * ((x : ℝ) + 1)) := min_le_right _ _
  have hsub : Icc (t' + ε) (t' + 2 * ε) ⊆ Ioc t' T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpt : ∀ t ∈ Icc (t' + ε) (t' + 2 * ε), κ / (4 * ε ^ 2) ≤ lqEta cα cx cg T t ^ 2 := by
    intro t ht
    have hsq : (t - t') ^ 2 ≤ 4 * ε ^ 2 := by
      have h1 : t - t' ≤ 2 * ε := by linarith [ht.2]
      have h2 : 0 ≤ t - t' := by linarith [ht.1]
      nlinarith
    have hpos : 0 < (t - t') ^ 2 := by have : 0 < t - t' := by linarith [ht.1]
                                       positivity
    exact (div_le_div_of_nonneg_left hκ.le hpos hsq).trans (hb t (hsub ht))
  have hval : (x : ℝ) ≤ κ / (4 * ε ^ 2) * ε := by
    have e : κ / (4 * ε ^ 2) * ε = κ / (4 * ε) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : 4 * ((x : ℝ) + 1) * ε ≤ κ := by
      rw [le_div_iff₀ (by positivity)] at hε2; linarith
    nlinarith
  calc (x : ℝ≥0∞) = ENNReal.ofReal x := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (κ / (4 * ε ^ 2)) * ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hval
    _ = ∫⁻ t in Icc (t' + ε) (t' + 2 * ε), ENNReal.ofReal (κ / (4 * ε ^ 2)) := by
        rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
    _ ≤ ∫⁻ t in Icc (t' + ε) (t' + 2 * ε), ENNReal.ofReal (lqEta cα cx cg T t ^ 2) :=
        setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hpt t ht)
    _ ≤ _ := lintegral_mono_set hsub

end Pole

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : BrownianSetting P 1} {x0 T cα s cx h cg : ℝ}
  {X Y : ℝ → Ω → Vec 1} {Z : ℝ → Ω → Mat 1 1}

/-- If `η` has no pole on `[t₀, T]`, `0 ≤ t₀ < t₁ ≤ T`, every solution of (5.1) has `Z = σ η`,
`dt ⊗ dP`-almost everywhere on `[t₁, T] × Ω`. -/
theorem lq_Z_eq_of_den_Icc
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₁ : t₁ ≤ T) (hη : ∀ r ∈ Icc t₀ T, lqEtaDen cα cx cg T r ≠ 0) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Icc t₁ T))), Z p.2 p.1 (0, 0) = s * lqEta cα cx cg T p.2 := by
  obtain ⟨K, hK, G, hG, hR⟩ := lq_increment_bound hsol hT hcα hcx ht₀ hη
  have hcm : Measurable fun r (_ : Fin 1) => s * lqEta cα cx cg T r :=
    measurable_pi_lambda _ fun _ => measurable_lqEta.const_mul s
  have hcc : ContinuousOn (fun r (_ : Fin 1) => s * lqEta cα cx cg T r) (Icc t₀ T) :=
    continuousOn_pi.2 fun _ => (continuousOn_lqEta_of_den hcα hcx hη).const_smul s
  filter_upwards [ItoStep.ae_eq_of_increment_bound_Icc S hT hsol.Z_mem 0 hcm ht₀ ht₀₁ ht₁ hcc hK
    (hG.mono (Icc_subset_Icc ht₀ le_rfl)) hR] with p hp
  exact hp 0

/-- If `η` has no pole on `(t', T]`, `0 ≤ t' < T`, every solution of (5.1) has, for almost every
`ω`, `Z_r(ω) = σ η_r` for almost every `r ∈ (t', T]`: `lq_Z_eq_of_den_Icc` on the intervals
`[t' + (T - t')/(n + 2), T]`, whose union is `(t', T]`. -/
theorem lq_Z_eq_of_den_Ioc
    (hsol : SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z)
    (hT : 0 < T) (hcα : 0 < cα) (hcx : 0 < cx) {t' : ℝ} (ht' : 0 ≤ t') (ht'T : t' < T)
    (hη : ∀ r ∈ Ioc t' T, lqEtaDen cα cx cg T r ≠ 0) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Ioc t' T)), Z r ω (0, 0) = s * lqEta cα cx cg T r := by
  set tn : ℕ → ℝ := fun n => t' + (T - t') / (n + 2) with htn
  have hTt : 0 < T - t' := sub_pos.2 ht'T
  have hpos : ∀ n : ℕ, 0 < (T - t') / (n + 2) := fun n => by positivity
  have hle : ∀ n : ℕ, (T - t') / (n + 2) ≤ (T - t') / 2 := fun n =>
    div_le_div_of_nonneg_left hTt.le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᵐ r ∂(volume.restrict (Icc (tn n) T)),
      Z r ω (0, 0) = s * lqEta cα cx cg T r := fun n =>
    Measure.ae_ae_of_ae_prod (lq_Z_eq_of_den_Icc hsol hT hcα hcx
      (t₀ := t' + (T - t') / (2 * (n + 2))) (by have := hpos n; positivity)
      (by simp only [tn]; have := hpos n
          have : (T - t') / (2 * (n + 2)) = (T - t') / (n + 2) / 2 := by field_simp
          linarith)
      (by simp only [tn]; linarith [hle n])
      fun r hr => hη r ⟨lt_of_lt_of_le (by
        have : 0 < (T - t') / (2 * (n + 2)) := by positivity
        linarith : t' < t' + (T - t') / (2 * (n + 2))) hr.1, hr.2⟩)
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  have hU : Ioc t' T = ⋃ n : ℕ, Icc (tn n) T := by
    ext r
    simp only [mem_Ioc, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((T - t') / (r - t'))
      refine ⟨n, ?_, h2⟩
      have hr : 0 < r - t' := sub_pos.2 h1
      have : (T - t') / (n + 2) ≤ r - t' := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hr] at hn
        nlinarith
      simp only [tn]; linarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨by simp only [tn] at h1; linarith [hpos n], h2⟩
  rw [hU, ae_restrict_iUnion_iff]
  exact hω

/-- Where `a cosh(rT) + c_g sinh(rT) ≤ 0` (`r = √(c_x/c_α)`, `a = c_α r`), so that `η` has a
pole in `[0, T)`, (5.1) has no solution: `Z = σ η` past the pole (`lq_Z_eq_of_den_Ioc`), and
`∫ η² = ∞` there (`lintegral_lqEta_sq_eq_top`), against `Z ∈ ℳ²`. -/
theorem lq_not_solves_of_pole (hT : 0 < T) (hcα : 0 < cα) (hs : 0 < s) (hcx : 0 < cx)
    (hc : ¬ 0 < cα * √(cx / cα) * cosh (√(cx / cα) * T) + cg * sinh (√(cx / cα) * T)) :
    ¬ SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z := by
  intro hsol
  obtain ⟨t', ht', κ, hκ, hpole⟩ := lqEta_pole hcα hcx hT hc
  have hZ := lq_Z_eq_of_den_Ioc hsol hT hcα hcx ht'.1 ht'.2 fun r hr => (hpole r hr).1
  have htop := lintegral_lqEta_sq_eq_top ht'.2 hκ fun t ht => (hpole t ht).2
  have hfin := hsol.Z_mem.sq_integrable
  have hlower : ∀ᵐ ω ∂P, ⊤ ≤ ∫⁻ r in Icc 0 T, ‖Z r ω‖ₑ ^ 2 := by
    filter_upwards [hZ] with ω hω
    have h1 : ∀ᵐ r ∂(volume.restrict (Ioc t' T)),
        ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (lqEta cα cx cg T r ^ 2) ≤ ‖Z r ω‖ₑ ^ 2 := by
      filter_upwards [hω] with r hr
      have hent : ‖Z r ω (0, 0)‖ ≤ ‖Z r ω‖ := PiLp.norm_apply_le _ _
      rw [Real.norm_eq_abs, hr] at hent
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hent 2
    calc ⊤ = ENNReal.ofReal (s ^ 2)
          * ∫⁻ r in Ioc t' T, ENNReal.ofReal (lqEta cα cx cg T r ^ 2) := by
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      _ = ∫⁻ r in Ioc t' T, ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (lqEta cα cx cg T r ^ 2) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ r in Ioc t' T, ‖Z r ω‖ₑ ^ 2 := lintegral_mono_ae h1
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht'.1 le_rfl))
  have := lintegral_mono_ae hlower
  rw [lintegral_const, measure_univ, mul_one] at this
  exact absurd (lt_of_le_of_lt this hfin) (lt_irrefl _)

end MVFBSDE
