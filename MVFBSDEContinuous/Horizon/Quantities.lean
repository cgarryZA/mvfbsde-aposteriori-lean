/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.ItoTransfer
import MVFBSDEContinuous.TimeError.Estimator
import MVFBSDEContinuous.TimeError.ItoIso

/-!
# The quantities of Section 4 on `[0, T]` and on the extension

The conditional time averages `Z̄_i`, the path regularity `R_π` and the estimator `ℰ_π` of the
grid values of a solution are the same on `[0, T]` in a finite-horizon setting and in its
extension, read on the first factor. With the transfer of solutions, this gives the bound of the
estimator of the grid values of a solution on `[0, T]` (`estimator_gridTuple_le`), the
continuous-time input of Proposition 4.1 and Theorem 4.2. It uses (H.1)(2), (H.1)(3), adapted
coefficients and (H.2), and not the monotonicity (H.1)(1).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Multidim LevyStochCalc.Probability
open scoped ENNReal NNReal

namespace MVFBSDE

set_option linter.unusedSectionVars false

variable {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {n m d N : ℕ}

local notation "PP" => @Measure.prod Ω Ω' m0 m0' P P'

/-- A 4-tuple on `Ω`, read on the first factor of `Ω × Ω'`. -/
def Tuple.compFst (u : Tuple Ω n m d N) (Ω' : Type*) : Tuple (Ω × Ω') n m d N where
  X i p := u.X i p.1
  Y i p := u.Y i p.1
  Z i p := u.Z i p.1
  M i p := u.M i p.1

lemma meanSq_comp_fst {E : Type*} [NormedAddCommGroup E] (U : Ω → E) :
    meanSq PP (fun p => U p.1) = meanSq P U :=
  Bridges.lintegral_comp_fst (fun ω => ‖U ω‖ₑ ^ 2)

/-- The estimator does not see null sets: it is the same for two tuples whose components agree
almost surely. -/
lemma estimator_congr_ae {μ : Measure Ω} {T : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {W : Fin (N + 1) → Ω → Vec d} {u v : Tuple Ω n m d N} (hX : ∀ i, u.X i =ᵐ[μ] v.X i)
    (hY : ∀ i, u.Y i =ᵐ[μ] v.Y i) (hZ : ∀ i, u.Z i =ᵐ[μ] v.Z i) (hM : ∀ i, u.M i =ᵐ[μ] v.M i) :
    estimator μ T N ξ₀ gen W u = estimator μ T N ξ₀ gen W v := by
  have hΘ : ∀ j, u.Θ j =ᵐ[μ] v.Θ j := fun j => by
    filter_upwards [hX j.castSucc, hY j.castSucc, hZ j] with ω h1 h2 h3
    simp [Tuple.Θ, h1, h2, h3]
  have hlX : law μ (u.X (Fin.last N)) = law μ (v.X (Fin.last N)) := Measure.map_congr (hX _)
  have hlΘ : ∀ j, law μ (u.Θ j) = law μ (v.Θ j) := fun j => Measure.map_congr (hΘ j)
  have hall : ∀ᵐ ω ∂μ, (∀ i, u.X i ω = v.X i ω) ∧ (∀ i, u.Y i ω = v.Y i ω) ∧
      (∀ i, u.Z i ω = v.Z i ω) ∧ (∀ i, u.M i ω = v.M i ω) := by
    filter_upwards [ae_all_iff.2 hX, ae_all_iff.2 hY, ae_all_iff.2 hZ, ae_all_iff.2 hM]
      with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  unfold estimator
  simp only [hlX, hlΘ]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact meanSq_congr_ae (hall.mono fun ω h => by simp [h.1])
  · exact meanSq_congr_ae (hall.mono fun ω h => by simp [h.1, h.2.1])
  · exact iSup_congr fun i => meanSq_congr_ae (hall.mono fun ω h => by
      simp [Tuple.Θ, h.1, h.2.1, h.2.2.1])
  · exact iSup_congr fun i => meanSq_congr_ae (hall.mono fun ω h => by
      simp [Tuple.Θ, h.1, h.2.1, h.2.2.1, h.2.2.2])

/-- The estimator of a tuple read on the first factor, for the initial value, the generator and
the driving martingale read on the first factor, is the estimator of the tuple. -/
lemma estimator_compFst {T : ℝ} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {W : Fin (N + 1) → Ω → Vec d} {u : Tuple Ω n m d N} (hX : ∀ i, AEMeasurable (u.X i) P)
    (hY : ∀ i, AEMeasurable (u.Y i) P) (hZ : ∀ i, AEMeasurable (u.Z i) P) :
    estimator PP T N (fun p => ξ₀ p.1) (gen.compFst Ω') (fun i p => W i p.1) (u.compFst Ω') =
      estimator P T N ξ₀ gen W u := by
  have hΘm : ∀ j, AEMeasurable (u.Θ j) P := fun j =>
    Triple.continuous_mk.measurable.comp_aemeasurable
      ((hX j.castSucc).prodMk ((hY j.castSucc).prodMk (hZ j)))
  have hlX : law PP ((u.compFst Ω').X (Fin.last N)) = law P (u.X (Fin.last N)) :=
    Bridges.law_comp_fst (hX _)
  have hlΘ : ∀ j, law PP ((u.compFst Ω').Θ j) = law P (u.Θ j) := fun j =>
    Bridges.law_comp_fst (hΘm j)
  unfold estimator
  simp only [hlX, hlΘ]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact meanSq_comp_fst (fun ω => u.X 0 ω - ξ₀ ω)
  · exact meanSq_comp_fst (fun ω => u.Y (Fin.last N) ω
      - gen.g ω (u.X (Fin.last N) ω) (law P (u.X (Fin.last N))))
  · exact iSup_congr fun i => meanSq_comp_fst (fun ω => u.X i.succ ω - u.X 0 ω
      - ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.b ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            + Mat.mulVec (gen.σ ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j)))
              (increment W j ω)))
  · exact iSup_congr fun i => meanSq_comp_fst (fun ω => u.Y i.succ ω - u.Y 0 ω
      + ∑ j ∈ Finset.Iic i,
          (stepSize T N • gen.f ω (gridTime T N j) (u.Θ j ω) (law P (u.Θ j))
            - Mat.mulVec (u.Z j ω) (increment W j ω))
      - u.M i.succ ω)

namespace Bridges

namespace BrownianSettingOn

variable {T : ℝ} (S : BrownianSettingOn P T d) (hT : 0 < T) (B : MultidimBrownianMotion P' d)

include hT in
lemma stronglyMeasurable_cellIntegral {Z : ℝ → Ω → Mat m d}
    (hZ : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1) (j : Fin N) :
    StronglyMeasurable fun ω => ∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), Z s ω := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact j.elim0
  have hIT : Set.Icc (gridTime T N j) (gridTime T N (j + 1)) ⊆ Set.Icc 0 T :=
    ItoStep.cell_subset hT j
  have hAe : (fun ω => ∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)), Z s ω) =
      fun ω => ∫ s in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
        extendByZero T Z s ω := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp [extendByZero, Set.indicator_of_mem (hIT hs)]
  rw [hAe]
  exact hZ.stronglyMeasurable.integral_prod_right'

/-- The conditional time averages `Z̄_i` of the extension are those of `S`, read on the first
factor. -/
lemma zBar_extend (hN : 1 ≤ N) {Z : ℝ → Ω → Mat m d}
    (hZ : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1) (i : Fin N) :
    zBar PP (S.extend hT.le B).filtration T N (fun s p => Z s p.1) i =ᵐ[PP]
      fun p => zBar P S.filtration T N Z i p.1 := by
  have hmem : gridTime T N (i : ℕ) ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hN i.2.le
  have h := S.condExp_extend hT.le B hmem
    (stronglyMeasurable_cellIntegral hT hZ i).aestronglyMeasurable
  filter_upwards [h] with p hp
  simp only [zBar]
  rw [hp]

/-- `R_π` of the solution read on the first factor, in the extension, is `R_π` on `[0, T]`. -/
lemma pathRegularity_extend (hN : 1 ≤ N) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m}
    {Z : ℝ → Ω → Mat m d} (hZ : Measurable fun p : Ω × ℝ => extendByZero T Z p.2 p.1) :
    pathRegularity PP (S.extend hT.le B).filtration T N (fun s p => X s p.1)
      (fun s p => Y s p.1) (fun s p => Z s p.1) = pathRegularity P S.filtration T N X Y Z := by
  unfold pathRegularity
  congr 1
  · refine iSup_congr fun i => iSup_congr fun t => iSup_congr fun _ => ?_
    exact congrArg₂ (· + ·) (meanSq_comp_fst (fun ω => X t ω - X (gridTime T N i) ω))
      (meanSq_comp_fst (fun ω => Y t ω - Y (gridTime T N i) ω))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_congr_ae ((S.zBar_extend hT B hN hZ i).mono fun p hp => by rw [hp])]
    exact lintegral_comp_fst (fun ω => ∫⁻ t in Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
      ‖Z t ω - zBar P S.filtration T N Z i ω‖ₑ ^ 2 ∂volume)

end BrownianSettingOn

/-- **The estimator of the grid values on `[0, T]`.** In a finite-horizon setting `S`, under the
Lipschitz condition (H.1)(2) with constant `L`, the integrability (H.1)(3), adapted coefficients
and (H.2) with modulus `ρ`, for a solution `(X, Y, Z)` of (1.1) on `[0, T]` with `R_π < ∞` and
`N ≥ 1`, the estimator of `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` driven by the grid values of `W` is at most
`timeErrorConst T L 1 · (ρ(τ_N)² + R_π)`. -/
theorem BrownianSettingOn.estimator_gridTuple_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (S : BrownianSettingOn P T d)
    (hT : 0 < T) (hN : 1 ≤ N) {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d} {L : ℝ}
    (hLip : LipschitzH1 P T gen L) (hInt : IntegrabilityH1 P S.filtration T ξ₀ gen)
    (had : gen.IsAdapted S.filtration T) {ρ : ℝ≥0∞ → ℝ≥0∞} (hρ : TimeRegularity P T gen ρ)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDEOn S ξ₀ gen X Y Z) (hR : pathRegularity P S.filtration T N X Y Z < ∞) :
    estimator P T N ξ₀ gen (S.gridW N) (ItoStep.gridTuple P S.filtration T N X Y Z)
      ≤ ENNReal.ofReal (ItoStep.timeErrorConst T L 1)
        * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2 + pathRegularity P S.filtration T N X Y Z) := by
  obtain ⟨Ω', m', P', hP', ⟨B⟩⟩ := MultidimBrownianMotion.exists.{0} d
  set E := S.extend hT.le B with hE
  have hZm := hsol.Z_mem.measurable
  have hRe := S.pathRegularity_extend hT B hN (X := X) (Y := Y) hZm
  have key := ItoStep.estimator_gridTuple_le_of_lipschitz E hT hN
    (LipschitzH1.compFst (P' := P') hLip) (S.integrabilityH1_extend hT.le B hInt)
    (S.isAdapted_extend hT.le B had) (TimeRegularity.compFst (P' := P') hρ)
    (BrownianSettingOn.SolvesMVFBSDEOn.extend S hT B hsol) (hRe ▸ hR) 1
    fun hH V hV hV2 i => by
      rw [Nat.cast_one, one_mul]
      exact ItoStep.meanSq_ito_sub_euler_le_iso E hT hN hH V hV hV2 i
  rw [hRe, S.extend_gridW hT.le B hN] at key
  have hmem : ∀ i : Fin (N + 1), gridTime T N i ∈ Set.Icc 0 T := gridTime_mem hT.le hN
  have hXm : ∀ i : Fin (N + 1), AEMeasurable (X (gridTime T N i)) P := fun i =>
    ((hsol.X_mem.adapted _ (hmem i)).mono (S.filtration.le _)).measurable.aemeasurable
  have hYm : ∀ i : Fin (N + 1), AEMeasurable (Y (gridTime T N i)) P := fun i =>
    ((hsol.Y_mem.adapted _ (hmem i)).mono (S.filtration.le _)).measurable.aemeasurable
  have hzm : ∀ j : Fin N, AEMeasurable (zBar P S.filtration T N Z j) P := fun j =>
    ((ItoStep.memL2At_zBar hT hsol.Z_mem j).1.mono (S.filtration.le _)).measurable.aemeasurable
  have hcongr : estimator (P.prod P') T N (fun p => ξ₀ p.1) (gen.compFst Ω')
      (fun i p => S.gridW N i p.1)
      (ItoStep.gridTuple (P.prod P') E.filtration T N (fun s p => X s p.1) (fun s p => Y s p.1)
        (fun s p => Z s p.1)) =
      estimator (P.prod P') T N (fun p => ξ₀ p.1) (gen.compFst Ω') (fun i p => S.gridW N i p.1)
        ((ItoStep.gridTuple P S.filtration T N X Y Z).compFst Ω') :=
    estimator_congr_ae (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
      (fun i => S.zBar_extend hT B hN hZm i) (fun _ => Filter.EventuallyEq.rfl)
  rw [hcongr, estimator_compFst hXm hYm hzm] at key
  exact key

end Bridges

end MVFBSDE
