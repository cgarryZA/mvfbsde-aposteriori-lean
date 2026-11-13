/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.LemmaA3.Bound

/-!
# The discrete form of Lemma A.3: the estimate

`discrete_bound`: for `û ∈ 𝒮_N` with `X̂_0 = ξ₀` a.s. and a solution `u` of (2.1), with adapted
coefficients and `δ = û - u`, the left side of Lemma A.3 is at most
`∑_{i<N} 𝔼[ε₁(|δY_i|² + |δZ_i|²) + ε₂|δX_i|²] τ_N + C auxEstimator(û)
+ C τ_N^{1/2} ∑_{i<N} 𝔼|δΘ_i|² τ_N` with `C = discConst T L G α β₁ β₂ ε₁ ε₂`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.LemmaA3

open Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T : ℝ}
  {W : Fin (N + 1) → Ω → Vec d} {gen : Generator Ω n m d} {ξ₀ : Ω → Vec n}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ}

omit [IsProbabilityMeasure P] in
/-- `min{ε₁, ε₂} 𝔼|δΘ_i|² ≤ 𝔼[ε₁(|δY_i|² + |δZ_i|²) + ε₂|δX_i|²]`, summed. -/
lemma kappa_sum_le (û u : Tuple Ω n m d N) {ε₁ ε₂ : ℝ} (τ : ℝ≥0∞) :
    ENNReal.ofReal (min ε₁ ε₂) * ∑ i : Fin N, dsq P û u i * τ
      ≤ ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal ε₁ * (‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
          + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2)
        + ENNReal.ofReal ε₂ * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
          ∂P) * τ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  unfold dsq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have h1 : ENNReal.ofReal (min ε₁ ε₂) ≤ ENNReal.ofReal ε₁ :=
    ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have h2 : ENNReal.ofReal (min ε₁ ε₂) ≤ ENNReal.ofReal ε₂ :=
    ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc _ = ENNReal.ofReal (min ε₁ ε₂) * (‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
          + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2)
        + ENNReal.ofReal (min ε₁ ε₂) * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2 := by ring
    _ ≤ _ := by gcongr

omit [IsProbabilityMeasure P] in
/-- `τ_N 𝔼|δY_0|² ≤ ∑_{i<N} 𝔼|δΘ_i|² τ_N`. -/
lemma Y0_le (hN : 1 ≤ N) (û u : Tuple Ω n m d N) (τ : ℝ≥0∞) :
    τ * meanSq P (fun ω => û.Y 0 ω - u.Y 0 ω) ≤ ∑ i : Fin N, dsq P û u i * τ := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => dsq P û u i * τ)
    (fun _ _ => zero_le) (Finset.mem_univ 0))
  rw [mul_comm]
  refine mul_le_mul_left ?_ _
  unfold dsq meanSq
  refine lintegral_mono fun ω => ?_
  simp only [Fin.castSucc_zero]
  exact le_add_self.trans le_self_add

/-- **The discrete form of Lemma A.3.** -/
theorem discrete_bound (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (hN : 1 ≤ N) (hW : IsDrivingMartingale P 𝓕 T N W)
    {û u : Tuple Ω n m d N} (hû : InSN P 𝓕 T N W û) (hu : IsSolution P 𝓕 T N ξ₀ gen W u)
    (hξ : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) = 0) {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) :
    ENNReal.ofReal α * meanSq P (fun ω => Matrix.toEuclideanLin G
        (û.X (Fin.last N) ω - u.X (Fin.last N) ω))
      + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂ * ‖Matrix.toEuclideanLin G
            (û.X i.castSucc ω - u.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (û.Y i.castSucc ω - u.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (û.Z i ω - u.Z i ω)‖ₑ ^ 2) ∂P)
          * ENNReal.ofReal (stepSize T N)
    ≤ ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal ε₁ * (‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
          + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2)
        + ENNReal.ofReal ε₂ * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
          ∂P) * ENNReal.ofReal (stepSize T N)
      + discConst T L G α β₁ β₂ ε₁ ε₂ * auxEstimator P T N ξ₀ gen W û
      + discConst T L G α β₁ β₂ ε₁ ε₂ * ENNReal.ofReal (Real.sqrt (stepSize T N))
        * ∑ i : Fin N, dsq P û u i * ENNReal.ofReal (stepSize T N) := by
  set v := û.auxiliary P T N gen W with hvdef
  set E := auxEstimator P T N ξ₀ gen W û with hEdef
  set τ := stepSize T N with hτdef
  set Sd := ∑ i : Fin N, dsq P û u i * ENNReal.ofReal τ with hSd
  set Eps := ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal ε₁ * (‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
          + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2)
        + ENNReal.ofReal ε₂ * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
          ∂P) * ENNReal.ofReal τ with hEps
  set D := discConst T L G α β₁ β₂ ε₁ ε₂ with hD
  set η := etaA G α ε₁ ε₂ with hηdef
  set e := epsA T L G α β₁ ε₁ ε₂ with hedef
  set μ := muA α with hμdef
  set κ := min ε₁ ε₂ with hκdef
  set c := ENNReal.ofReal (η * gg G) with hc
  set K2 := ENNReal.ofReal (2 * (β₁ + β₂) * gg G) with hK2
  set CA := ENNReal.ofReal (aprioriConstant G β₁ β₂ L) with hCA
  set cG := 9 + 2 * ENNReal.ofReal (4 * L ^ 2) + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2)
    with hcG
  set estC := estConst T L G β₁ β₂ η e with hestC
  set Y0 := meanSq P (fun ω => û.Y 0 ω - u.Y 0 ω) with hY0def
  set a := meanSq P (fun ω => Matrix.toEuclideanLin G
        (u.X (Fin.last N) ω - v.X (Fin.last N) ω)) with hadef
  have hcst := hH.monotone.constants
  have hα := hcst.alpha_nonneg
  have hβ₁ := hcst.beta₁_nonneg
  have hβ₂ := hcst.beta₂_nonneg
  have hgg := gg_pos G
  have hκ : 0 < κ := lt_min h₁ h₂
  have hη : 0 < η := etaA_pos hα h₁ h₂ G
  have hμ : 2 ≤ μ := muA_nonneg hα
  have hτ : 0 < τ := div_pos hT (by exact_mod_cast hN)
  have hKeps := kappa_sum_le (P := P) û u (ε₁ := ε₁) (ε₂ := ε₂) (ENNReal.ofReal τ)
  have hY := Y0_le (P := P) hN û u (ENNReal.ofReal τ)
  have hL := lhs_le hT hH had hN hW u hû
  have hv : InSN P 𝓕 T N W v := auxiliary_inSN hT hN had hH.lipschitz hH.integrable.coeff hW hû
  -- the parts of `D`
  have hD1 : ENNReal.ofReal μ * estC + ENNReal.ofReal α * 2 * ENNReal.ofReal (gg G)
      + K2 * 2 * ENNReal.ofReal T ≤ D := le_self_add.trans (le_self_add.trans le_self_add)
  have hD2 : 2 * estC + 2 * ENNReal.ofReal η * (4 * ENNReal.ofReal T + cG)
      + K2 * 2 * ENNReal.ofReal T ≤ D := le_add_self.trans (le_self_add.trans le_self_add)
  have hD3 : ENNReal.ofReal μ * CA * (2 * ENNReal.ofReal (Real.sqrt T)) ≤ D :=
    le_add_self.trans le_self_add
  have hD4 : ENNReal.ofReal ((β₁ + β₂) * gg G) ≤ D := le_add_self
  have hD0 : D ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by
    have : 0 < β₁ + β₂ := hcst.beta₁_add_beta₂_pos
    positivity)) hD4)
  -- an infinite estimator
  by_cases hEtop : E = ⊤
  · rw [hEtop, ENNReal.mul_top hD0]
    simp
  have hEfin : E < ⊤ := lt_top_iff_ne_top.2 hEtop
  have ha : a ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (meanSq_le_of_enorm (enorm_Gx_sq_le G) _) ?_)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (meanSq_lt_top_of_memLp ((hu.1.X _).2.sub (hv.X _).2))
  rcases hα.lt_or_eq with hαpos | hα0
  · -- `α > 0`: absorption
    have hm : 0 < min 1 α := lt_min one_pos hαpos
    have he : e = min (min 1 α / 2) η := by rw [hedef, epsA, if_pos hαpos]
    have he0 : 0 < e := by rw [he]; exact lt_min (by positivity) hη
    have heη : e ≤ η := by rw [he]; exact min_le_right _ _
    have hA := apriori_est hT hH had hN hW hû hu hξ hη he0 heη
    set R := c * (ENNReal.ofReal τ * Y0) + 2 * c * Sd + estC * E
      + CA * (2 * ENNReal.ofReal (Real.sqrt T)) * ENNReal.ofReal (Real.sqrt τ) * Sd with hR
    have hA' : ENNReal.ofReal (min 1 α) * a + ∑ i : Fin N, (∫⁻ ω, ENNReal.ofReal β₂
          * ‖Matrix.toEuclideanLin G (u.X i.castSucc ω - v.X i.castSucc ω)‖ₑ ^ 2
          + ENNReal.ofReal β₁ * (‖Matrix.toEuclideanLin G.transpose
            (u.Y i.castSucc ω - v.Y i.castSucc ω)‖ₑ ^ 2
            + ‖Mat.leftMul G.transpose (u.Z i ω - v.Z i ω)‖ₑ ^ 2) ∂P) * ENNReal.ofReal τ
        ≤ ENNReal.ofReal e * a + R := hA.trans_eq (by rw [hR]; ring)
    obtain ⟨haR, hSR⟩ := absorb hm (by rw [he]; exact min_le_left _ _) ha hA'
    have hμeq : ENNReal.ofReal α * 2 * ENNReal.ofReal (2 / min 1 α) + 2 = ENNReal.ofReal μ := by
      rw [hμdef, muA, ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_ofNat,
        mul_comm (ENNReal.ofReal α) 2, mul_assoc, ← ENNReal.ofReal_mul hα,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      ring
    have hcR : ENNReal.ofReal μ * (c * (ENNReal.ofReal τ * Y0) + 2 * c * Sd)
        ≤ ENNReal.ofReal κ * Sd := by
      calc _ ≤ ENNReal.ofReal μ * (c * Sd + 2 * c * Sd) := by gcongr
        _ = ENNReal.ofReal (3 * μ * (η * gg G)) * Sd := by
            rw [ENNReal.ofReal_mul (p := 3 * μ) (by linarith), ← hc,
              ENNReal.ofReal_mul (p := 3) (by norm_num), ENNReal.ofReal_ofNat]
            ring
        _ ≤ _ := by
            gcongr
            rw [hηdef, etaA, ← hκdef, ← hμdef]
            field_simp
            nlinarith
    calc _ ≤ _ := hL
      _ ≤ ENNReal.ofReal α * (2 * (ENNReal.ofReal (gg G) * E)
            + 2 * (ENNReal.ofReal (2 / min 1 α) * R))
            + (2 * R + K2 * (2 * E) * ENNReal.ofReal T) := by
          gcongr
      _ = (ENNReal.ofReal α * 2 * ENNReal.ofReal (2 / min 1 α) + 2) * R
            + (ENNReal.ofReal α * 2 * ENNReal.ofReal (gg G) + K2 * 2 * ENNReal.ofReal T) * E := by
          ring
      _ = ENNReal.ofReal μ * (c * (ENNReal.ofReal τ * Y0) + 2 * c * Sd)
            + (ENNReal.ofReal μ * estC + ENNReal.ofReal α * 2 * ENNReal.ofReal (gg G)
              + K2 * 2 * ENNReal.ofReal T) * E
            + ENNReal.ofReal μ * CA * (2 * ENNReal.ofReal (Real.sqrt T))
              * ENNReal.ofReal (Real.sqrt τ) * Sd := by
          rw [hμeq, hR]; ring
      _ ≤ Eps + D * E + D * ENNReal.ofReal (Real.sqrt τ) * Sd := by
          gcongr
          exact hcR.trans hKeps
  · -- `α = 0`
    subst hα0
    have hμ2 : μ = 2 := by rw [hμdef, muA_zero]
    have hm0 : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
    simp only [ENNReal.ofReal_zero, zero_mul, zero_add] at hL ⊢
    by_cases hτ1 : τ ≤ 1
    · set KF := Stab.fwdConst T β₁ G L with hKF
      have hKF1 : 1 ≤ KF := one_le_fwdConst hT β₁ L G
      have he : e = η / (gg G * KF) := by rw [hedef, epsA, if_neg (lt_irrefl 0)]
      have hgK : 1 ≤ gg G * KF := one_le_mul_of_one_le_of_one_le (one_le_gg G) hKF1
      have he0 : 0 < e := by rw [he]; positivity
      have heη : e ≤ η := by rw [he]; exact div_le_self hη.le hgK
      have hegK : e * (gg G * KF) = η := by rw [he]; field_simp
      have hA := apriori_est hT hH had hN hW hû hu hξ hη he0 heη
      rw [hm0, ENNReal.ofReal_zero, zero_mul, zero_add] at hA
      have hF := fwd_est hT hH had hN hW hû hu hξ hτ1 hEfin
      set Q := 2 * Sd + (4 * ENNReal.ofReal T + cG) * E with hQ
      have hea : ENNReal.ofReal e * a ≤ ENNReal.ofReal η * Q := by
        calc _ ≤ ENNReal.ofReal e * (ENNReal.ofReal (gg G) * (ENNReal.ofReal KF * Q)) := by
              gcongr
              exact (meanSq_le_of_enorm (enorm_Gx_sq_le G) _).trans (by gcongr)
          _ = ENNReal.ofReal (e * (gg G * KF)) * Q := by
              rw [ENNReal.ofReal_mul he0.le, ENNReal.ofReal_mul hgg.le]; ring
          _ = _ := by rw [hegK]
      have hcoef : 2 * c * (ENNReal.ofReal τ * Y0) + 4 * c * Sd + 4 * ENNReal.ofReal η * Sd
          ≤ ENNReal.ofReal κ * Sd := by
        calc _ ≤ 2 * c * Sd + 4 * c * Sd + 4 * ENNReal.ofReal η * Sd := by gcongr
          _ = ENNReal.ofReal (6 * (η * gg G) + 4 * η) * Sd := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (p := 6) (by norm_num),
                ENNReal.ofReal_mul (p := 4) (by norm_num),
                ← hc, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
              ring
          _ ≤ _ := by
              gcongr
              have hηe : η = κ / (20 * gg G) := by
                rw [hηdef, etaA, ← hκdef, ← hμdef, hμ2]; ring
              have h1 : η * gg G = κ / 20 := by rw [hηe]; field_simp
              have h2 : η ≤ κ / 20 := by
                rw [hηe]
                exact div_le_div_of_nonneg_left hκ.le (by norm_num) (by nlinarith [one_le_gg G])
              nlinarith
      calc _ ≤ _ := hL
        _ ≤ 2 * (ENNReal.ofReal η * Q + (c * (ENNReal.ofReal τ * Y0) + 2 * c * Sd + estC * E
              + CA * (2 * ENNReal.ofReal (Real.sqrt T)) * ENNReal.ofReal (Real.sqrt τ) * Sd))
            + K2 * (2 * E) * ENNReal.ofReal T := by
            gcongr
            refine hA.trans ?_
            calc _ = ENNReal.ofReal e * a + (c * (ENNReal.ofReal τ * Y0) + 2 * c * Sd + estC * E
                  + CA * (2 * ENNReal.ofReal (Real.sqrt T)) * ENNReal.ofReal (Real.sqrt τ)
                    * Sd) := by
                  ring
              _ ≤ _ := by gcongr
        _ = (2 * c * (ENNReal.ofReal τ * Y0) + 4 * c * Sd + 4 * ENNReal.ofReal η * Sd)
            + (2 * estC + 2 * ENNReal.ofReal η * (4 * ENNReal.ofReal T + cG)
              + K2 * 2 * ENNReal.ofReal T) * E
            + ENNReal.ofReal μ * CA * (2 * ENNReal.ofReal (Real.sqrt T))
              * ENNReal.ofReal (Real.sqrt τ) * Sd := by
            rw [hQ, hμ2, ENNReal.ofReal_ofNat]; ring
        _ ≤ Eps + D * E + D * ENNReal.ofReal (Real.sqrt τ) * Sd := by
            gcongr
            exact hcoef.trans hKeps
    · -- `τ_N > 1`
      have hsq : 1 ≤ Real.sqrt τ := by
        rw [Real.one_le_sqrt]; linarith
      set K := ENNReal.ofReal ((β₁ + β₂) * gg G) with hK
      have hk1 : ENNReal.ofReal β₂ * ENNReal.ofReal (gg G) ≤ K := by
        rw [← ENNReal.ofReal_mul hβ₂]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
      have hk2 : ENNReal.ofReal β₁ * ENNReal.ofReal (gg G) ≤ K := by
        rw [← ENNReal.ofReal_mul hβ₁]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
      calc _ ≤ ∑ i : Fin N, (K * dsq P û u i) * ENNReal.ofReal τ := by
            gcongr with i
            unfold dsq
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun ω => ?_
            calc _ ≤ ENNReal.ofReal β₂ * (ENNReal.ofReal (gg G)
                    * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2)
                  + ENNReal.ofReal β₁ * (ENNReal.ofReal (gg G)
                    * ‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
                    + ENNReal.ofReal (gg G) * ‖û.Z i ω - u.Z i ω‖ₑ ^ 2) := by
                  gcongr
                  · exact enorm_Gx_sq_le G _
                  · exact enorm_Gty_sq_le G _
                  · exact enorm_Gtz_sq_le G _
              _ = (ENNReal.ofReal β₂ * ENNReal.ofReal (gg G))
                    * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
                  + (ENNReal.ofReal β₁ * ENNReal.ofReal (gg G))
                    * (‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
                      + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2) := by ring
              _ ≤ K * ‖û.X i.castSucc ω - u.X i.castSucc ω‖ₑ ^ 2
                  + K * (‖û.Y i.castSucc ω - u.Y i.castSucc ω‖ₑ ^ 2
                      + ‖û.Z i ω - u.Z i ω‖ₑ ^ 2) := by gcongr
              _ = _ := by ring
        _ = K * Sd := by
            rw [hSd, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ D * ENNReal.ofReal (Real.sqrt τ) * Sd := by
            gcongr
            calc K = K * 1 := (mul_one _).symm
              _ ≤ D * ENNReal.ofReal (Real.sqrt τ) := by
                  gcongr
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hsq
        _ ≤ _ := le_add_self

end MVFBSDE.LemmaA3
