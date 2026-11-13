/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.LemmaA3.Discrete

/-!
# The forward estimate for a solution of the scheme and the auxiliary processes

The forward estimate of the proof of Proposition 2.1 (`Stab.Setting.forward_bound`), for a
solution `u` of (2.1) and the auxiliary processes `ū` of a tuple `û`, with the right side
written with `dsq û u` and the estimator: for `τ_N ≤ 1`,
`𝔼|X_N - X̄_N|² ≤ K_F (2 ∑_i dsq_i τ_N + (4T + c_G) auxEstimator)`.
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

/-- **The forward estimate against the estimator.** -/
theorem fwd_est (hT : 0 < T) (hH : AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L)
    (had : gen.IsAdapted 𝓕 T) (hN : 1 ≤ N) (hW : IsDrivingMartingale P 𝓕 T N W)
    {û u : Tuple Ω n m d N} (hû : InSN P 𝓕 T N W û) (hu : IsSolution P 𝓕 T N ξ₀ gen W u)
    (hξ : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) = 0) (hτ1 : stepSize T N ≤ 1)
    (hE : auxEstimator P T N ξ₀ gen W û < ⊤) :
    meanSq P (fun ω => u.X (Fin.last N) ω - (û.auxiliary P T N gen W).X (Fin.last N) ω)
      ≤ ENNReal.ofReal (Stab.fwdConst T β₁ G L)
        * (2 * ∑ i : Fin N, dsq P û u i * ENNReal.ofReal (stepSize T N)
          + (4 * ENNReal.ofReal T + (9 + 2 * ENNReal.ofReal (4 * L ^ 2)
            + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2)))
            * auxEstimator P T N ξ₀ gen W û) := by
  set v := û.auxiliary P T N gen W with hvdef
  set E := auxEstimator P T N ξ₀ gen W û with hEdef
  set τ := stepSize T N with hτdef
  set cG := 9 + 2 * ENNReal.ofReal (4 * L ^ 2) + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2)
    with hcG
  have hτ : 0 < τ := div_pos hT (by exact_mod_cast hN)
  obtain ⟨hdX, hdY, hgap⟩ := aux_bounds (ξ₀ := ξ₀) hT hN had hH.lipschitz hH.integrable.coeff hW hû
  have hv : InSN P 𝓕 T N W v := auxiliary_inSN hT hN had hH.lipschitz hH.integrable.coeff hW hû
  have hX0 : MemL2At P (𝓕 0) (û.X 0) := by simpa [gridTime] using hû.X 0
  have hgapfin : auxGap P T N ξ₀ gen W û < ⊤ :=
    hgap.trans_lt (ENNReal.mul_lt_top (by simp [ENNReal.add_lt_top, ENNReal.mul_lt_top]) hE)
  -- the data terms
  have ht : ∀ i : Fin N, gridTime T N i ∈ Set.Icc 0 T := fun i =>
    gridTime_mem_Icc hT.le hN i.2.le
  have hL : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hH.lipschitz.ae.mono fun _ h => h.1 t ht
  have Db := fun i => Stab.coef_diff hT.le hN gen.b had.b
    (fun j => (hL _ (ht j)).mono fun _ h => h.1) hv hû i
  have Dσ := fun i => Stab.coef_diff hT.le hN gen.σ had.σ
    (fun j => (hL _ (ht j)).mono fun _ h => h.2.1) hv hû i
  have Df := fun i => Stab.coef_diff hT.le hN gen.f had.f
    (fun j => (hL _ (ht j)).mono fun _ h => h.2.2) hv hû i
  have eb : ∀ i : Fin N, Stab.db P T N 1 gen zeroGen 0 (auxSources P T N gen W û) v i
      = dbA P T N gen W û i := fun i => by
    funext ω; simp [Stab.db, dbA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have eσ : ∀ i : Fin N, Stab.dσ P T N 1 gen zeroGen 0 (auxSources P T N gen W û) v i
      = dσA P T N gen W û i := fun i => by
    funext ω; simp [Stab.dσ, dσA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have ef : ∀ i : Fin N, Stab.df P T N 1 gen zeroGen 0 (auxSources P T N gen W û) v i
      = dfA P T N gen W û i := fun i => by
    funext ω; simp [Stab.df, dfA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have eg : Stab.dg P N 1 gen zeroGen 0 (auxSources P T N gen W û) v = dgA P T N gen W û := by
    funext ω; simp [Stab.dg, dgA, zeroGen, auxSources, hvdef, sub_eq_add_neg]
  have hgm : AEStronglyMeasurable (dgA P T N gen W û) P := by
    set XN := v.X (Fin.last N)
    have hXN := (hv.X (Fin.last N)).2
    have hTN : gridTime T N (Fin.last N : ℕ) ≤ T := (gridTime_mem_Icc hT.le hN le_rfl).2
    have h1 : Measurable[𝓕 T] fun ω => gen.g ω (XN ω) (law P XN) :=
      measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P XN))
        (had.g _ (law_mem_P2 hXN)) ((hv.X _).1.mono (𝓕.mono hTN)).measurable
    exact ((h1.mono (𝓕.le T) le_rfl).aestronglyMeasurable).sub (hv.Y _).2.1
  have hDG : meanSq P (dgA P T N gen W û) < ⊤ := by
    refine lt_of_le_of_lt ?_ hgapfin
    unfold auxGap
    exact le_add_right le_add_self
  have S : Stab.Setting P 𝓕 T N G α β₁ β₂ L 1 gen zeroGen 0 (auxSources P T N gen W û) ξ₀
      (û.X 0) W u v :=
    { T_pos := hT, H1 := hH, adapted := had, adapted' := zeroGen_isAdapted 𝓕 T, N_pos := hN,
      lam_mem := ⟨zero_le_one, le_rfl⟩, src := zero_sources_admissible P 𝓕 T N,
      src' := auxSources_admissible hT hN had hH.lipschitz hH.integrable.coeff hW hû,
      init := hH.integrable.init, init' := hX0, drv := hW, u_mem := hu.1,
      u_sol := solvesLambda_one G β₁ β₂ hu.2, v_mem := hv,
      v_sol := auxiliary_solvesLambda G β₁ β₂ û,
      db_L2 := fun i => by rw [eb]; exact (Db i).1.2,
      dσ_L2 := fun i => by rw [eσ]; exact (Dσ i).1.2,
      df_L2 := fun i => by rw [ef]; exact (Df i).1.2,
      dg_L2 := by rw [eg]; exact memLp_of_meanSq_lt_top hgm hDG }
  have hfb := S.forward_bound hτ1 (Fin.last N)
  simp only [eb, eσ] at hfb
  have nn : ∀ {F : Type _} [NormedAddCommGroup F] (U : Ω → F), 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P :=
    fun U => integral_nonneg fun _ => by positivity
  have hξr : ∫ ω, ‖ξ₀ ω - û.X 0 ω‖ ^ 2 ∂P = 0 := by
    rw [meanSq_eq_ofReal_integral (X := fun ω => ξ₀ ω - û.X 0 ω) (hH.integrable.init.2.sub hX0.2),
      ENNReal.ofReal_eq_zero] at hξ
    exact le_antisymm hξ (nn _)
  rw [hξr, zero_add] at hfb
  have hKF := Stab.fwdConst_pos T β₁ G L
  rw [meanSq_eq_ofReal_integral (X := fun ω => u.X (Fin.last N) ω - v.X (Fin.last N) ω)
    ((hu.1.X _).2.sub (hv.X _).2)]
  refine (ENNReal.ofReal_le_ofReal hfb).trans ?_
  rw [ENNReal.ofReal_mul hKF.le]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by
    have := nn (fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
    have := nn (fun ω => u.Z i ω - v.Z i ω)
    have := nn (dbA P T N gen W û i)
    have := nn (dσA P T N gen W û i)
    positivity]
  have hterm : ∀ i : Fin N, ENNReal.ofReal ((∫ ω, ‖u.Y i.castSucc ω - v.Y i.castSucc ω‖ ^ 2 ∂P
      + ∫ ω, ‖u.Z i ω - v.Z i ω‖ ^ 2 ∂P + ∫ ω, ‖dbA P T N gen W û i ω‖ ^ 2 ∂P
      + ∫ ω, ‖dσA P T N gen W û i ω‖ ^ 2 ∂P) * τ)
      ≤ (2 * dsq P û u i + 2 * esq P T N gen W û i
        + (meanSq P (dbA P T N gen W û i) + meanSq P (dσA P T N gen W û i)))
        * ENNReal.ofReal τ := by
    intro i
    have hy0 := nn (fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
    have hz0 := nn (fun ω => u.Z i ω - v.Z i ω)
    have hb0 := nn (dbA P T N gen W û i)
    have hs0 := nn (dσA P T N gen W û i)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) hs0,
      ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_add hy0 hz0,
      ← meanSq_eq_ofReal_integral (X := fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
        ((hu.1.Y _).2.sub (hv.Y _).2),
      ← meanSq_eq_ofReal_integral (X := fun ω => u.Z i ω - v.Z i ω)
        ((hu.1.Z _).2.sub (hv.Z _).2),
      ← meanSq_eq_ofReal_integral (X := dbA P T N gen W û i) (Db i).1.2,
      ← meanSq_eq_ofReal_integral (X := dσA P T N gen W û i) (Dσ i).1.2]
    refine mul_le_mul_left ?_ _
    have hY : meanSq P (fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω)
        ≤ 2 * meanSq P (fun ω => û.Y i.castSucc ω - v.Y i.castSucc ω)
          + 2 * meanSq P (fun ω => û.Y i.castSucc ω - u.Y i.castSucc ω) := by
      have e : (fun ω => u.Y i.castSucc ω - v.Y i.castSucc ω) = fun ω =>
          (û.Y i.castSucc ω - v.Y i.castSucc ω) - (û.Y i.castSucc ω - u.Y i.castSucc ω) := by
        funext ω; abel
      rw [e]
      exact meanSq_sub_le (((hû.Y _).2.1).sub ((hv.Y _).2.1))
    have hZ : meanSq P (fun ω => u.Z i ω - v.Z i ω)
        = meanSq P (fun ω => û.Z i ω - u.Z i ω) := by
      unfold meanSq
      congr 1; funext ω; rw [enorm_sub_rev]; rfl
    have hD : meanSq P (fun ω => û.Y i.castSucc ω - u.Y i.castSucc ω)
        + meanSq P (fun ω => û.Z i ω - u.Z i ω) ≤ dsq P û u i := by
      unfold meanSq dsq
      refine (le_lintegral_add _ _).trans (lintegral_mono fun ω => ?_)
      rw [add_assoc]
      exact le_add_self
    have hes : meanSq P (fun ω => û.Y i.castSucc ω - v.Y i.castSucc ω)
        ≤ esq P T N gen W û i := le_add_self
    rw [hZ]
    calc _ ≤ 2 * meanSq P (fun ω => û.Y i.castSucc ω - v.Y i.castSucc ω)
          + 2 * meanSq P (fun ω => û.Y i.castSucc ω - u.Y i.castSucc ω)
          + 2 * meanSq P (fun ω => û.Z i ω - u.Z i ω)
          + (meanSq P (dbA P T N gen W û i) + meanSq P (dσA P T N gen W û i)) := by
          rw [add_assoc _ (meanSq P (dbA P T N gen W û i))]
          gcongr
          exact le_mul_of_one_le_left' (by norm_num)
      _ = 2 * (meanSq P (fun ω => û.Y i.castSucc ω - u.Y i.castSucc ω)
            + meanSq P (fun ω => û.Z i ω - u.Z i ω))
          + 2 * meanSq P (fun ω => û.Y i.castSucc ω - v.Y i.castSucc ω)
          + (meanSq P (dbA P T N gen W û i) + meanSq P (dσA P T N gen W û i)) := by ring
      _ ≤ _ := by gcongr
  have hesq : ∀ i, esq P T N gen W û i ≤ 2 * E := fun i => by
    rw [two_mul]; exact add_le_add (hdX _) (hdY _)
  have hds : ∑ i : Fin N, (meanSq P (dbA P T N gen W û i) + meanSq P (dσA P T N gen W û i))
      * ENNReal.ofReal τ ≤ cG * E := by
    refine le_trans ?_ hgap
    unfold auxGap
    refine le_trans ?_ le_add_self
    gcongr with i
    rw [add_mul, add_assoc]
    exact le_add_self
  calc _ ≤ ∑ i : Fin N, (2 * dsq P û u i + 2 * esq P T N gen W û i
        + (meanSq P (dbA P T N gen W û i) + meanSq P (dσA P T N gen W û i)))
        * ENNReal.ofReal τ := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i : Fin N, dsq P û u i * ENNReal.ofReal τ
        + ∑ i : Fin N, 2 * esq P T N gen W û i * ENNReal.ofReal τ
        + ∑ i : Fin N, (meanSq P (dbA P T N gen W û i) + meanSq P (dσA P T N gen W û i))
          * ENNReal.ofReal τ := by
        rw [sum_add3_mul, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 2 * ∑ i : Fin N, dsq P û u i * ENNReal.ofReal τ
        + ∑ _i : Fin N, 2 * (2 * E) * ENNReal.ofReal τ + cG * E := by
        gcongr with i
        exact hesq i
    _ = _ := by rw [sum_const_mul_stepSize hN]; ring

end MVFBSDE.LemmaA3
