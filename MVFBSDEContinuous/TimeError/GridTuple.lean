/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.TimeError.Solution
import MVFBSDEContinuous.TimeError.ItoMat
import MVFBSDE.Continuation
import MVFBSDE.Estimator

/-!
# The grid values of the continuous solution as a tuple of `𝒮_N`

The 4-tuple `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` of the grid values of a process `(X, Y, Z)` on `[0, T]`
with its conditional time averages; for a solution of (1.1) with finite path regularity it lies
in `𝒮_N`. Also the sum over the cells of the integrated coefficient majorants, bounded by the two
parts of `R_π`.

* `gridTuple`: the tuple.
* `inSN_gridTuple`: its membership in `𝒮_N`.
* `sum_lintegral_coeffMajorant_le`: the bound of the majorants.
-/

noncomputable section

open MeasureTheory Filter Topology
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito
open scoped ENNReal NNReal

namespace MVFBSDE.ItoStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m d : ℕ}

/-- The grid values `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` of a process `(X, Y, Z)` on `[0, T]`. -/
def gridTuple (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n)
    (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) : Tuple Ω n m d N where
  X i := X (gridTime T N i)
  Y i := Y (gridTime T N i)
  Z := zBar P 𝓕 T N Z
  M _ _ := 0

/-- The supremum part of `R_π`. -/
def regSup (P : Measure Ω) (T : ℝ) (N : ℕ) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) : ℝ≥0∞ :=
  ⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1)),
    meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
      + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω)

/-- The `Z` part of `R_π` on the cell `j`. -/
def regZ (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (T : ℝ) (N : ℕ) (Z : ℝ → Ω → Mat m d)
    (j : Fin N) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Set.Icc (gridTime T N j) (gridTime T N (j + 1)),
    ‖Z t ω - zBar P 𝓕 T N Z j ω‖ₑ ^ 2 ∂volume ∂P

lemma pathRegularity_eq (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (T : ℝ) (N : ℕ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    pathRegularity P 𝓕 T N X Y Z = regSup P T N X Y + ∑ j, regZ P 𝓕 T N Z j := rfl

lemma regSup_cell (P : Measure Ω) {T : ℝ} {N : ℕ} (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m)
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (gridTime T N i) (gridTime T N (i + 1))) :
    meanSq P (fun ω => X t ω - X (gridTime T N i) ω)
      + meanSq P (fun ω => Y t ω - Y (gridTime T N i) ω) ≤ regSup P T N X Y := by
  refine le_trans ?_ (le_iSup _ i)
  refine le_trans ?_ (le_iSup _ t)
  exact le_iSup_of_le ht le_rfl

/-- **The grid values lie in `𝒮_N`.** For processes `X, Y ∈ ℳ²`, an Itô integrand `Z` and finite
`R_π`, the tuple `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` lies in `𝒮_N` for any driving process `W`; and
`X_s, Y_s` are square integrable at every time of `[0, T]`. -/
lemma inSN_gridTuple {𝓕 : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d} (hX : InM2 P 𝓕 T X)
    (hY : InM2 P 𝓕 T Y) (hZ : IsItoIntegrand P 𝓕 T Z)
    (hR : pathRegularity P 𝓕 T N X Y Z < ∞) (W : Fin (N + 1) → Ω → Vec d) :
    (∀ s ∈ Set.Icc 0 T, MemLp (X s) 2 P) ∧ (∀ s ∈ Set.Icc 0 T, MemLp (Y s) 2 P) ∧
      InSN P 𝓕 T N W (gridTuple P 𝓕 T N X Y Z) := by
  have hRs : regSup P T N X Y < ∞ :=
    lt_of_le_of_lt le_self_add (by rwa [pathRegularity_eq] at hR)
  have hX2 := InM2.memLp_of_cells hT hN hX hRs fun i t ht =>
    le_trans le_self_add (regSup_cell P X Y i ht)
  have hY2 := InM2.memLp_of_cells hT hN hY hRs fun i t ht =>
    le_trans le_add_self (regSup_cell P X Y i ht)
  have hti : ∀ i : Fin (N + 1), gridTime T N i ∈ Set.Icc 0 T := fun i =>
    ⟨gridTime_nonneg hT.le N i, gridTime_le_T hT (by omega)⟩
  refine ⟨hX2, hY2, ⟨fun i => ⟨hX.adapted _ (hti i), hX2 _ (hti i)⟩,
    fun i => ⟨hY.adapted _ (hti i), hY2 _ (hti i)⟩, fun j => memL2At_zBar hT hZ j,
    fun i => ⟨stronglyMeasurable_const, MemLp.zero'⟩, ae_of_all _ fun _ => rfl,
    ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _, fun _ => by
      simp [gridTuple]⟩, ?_⟩⟩
  have h0 : (fun (i : Fin (N + 1)) ω => Mat.outer ((gridTuple P 𝓕 T N X Y Z).M i ω) (W i ω)) =
      fun _ _ => (0 : Mat m d) := by
    funext i ω; exact Mat.outer_zero_left _
  unfold StronglyOrthogonal
  rw [h0]
  exact ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _, fun _ => by simp⟩

/-- **The sum of the majorants.** Over the cells of the grid,
`∑_j 𝔼 ∫_{t_j}^{t_{j+1}} (2 r² + c (|Θ_s - Θ̄_j|² + 𝔼|Θ_s - Θ̄_j|²)) ds
≤ 2 r² T + 2 c (T R_sup + R_Z)`, with `Θ̄_j = (X_{t_j}, Y_{t_j}, Z̄_j)`. -/
lemma sum_lintegral_coeffMajorant_le {𝓕 : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : IsItoIntegrand P 𝓕 T Z) (r c : ℝ≥0∞) :
    ∑ j : Fin N, ∫⁻ ω, coeffMajorant P (Set.Icc (gridTime T N j) (gridTime T N (j + 1))) r c
        (tripleExt T X Y Z) (fun ω => Triple.mk (X (gridTime T N j) ω) (Y (gridTime T N j) ω)
          (zBar P 𝓕 T N Z j ω)) ω ∂P
      ≤ 2 * r ^ 2 * ENNReal.ofReal T
        + 2 * c * (ENNReal.ofReal T * regSup P T N X Y + ∑ j, regZ P 𝓕 T N Z j) := by
  have hΘm := measurable_tripleExt hX.measurable hY.measurable hZ.measurable
  have hθm : ∀ j : Fin N, Measurable fun ω => Triple.mk (X (gridTime T N j) ω)
      (Y (gridTime T N j) ω) (zBar P 𝓕 T N Z j ω) := by
    intro j
    have htj : gridTime T N j ∈ Set.Icc 0 T :=
      ⟨gridTime_nonneg hT.le N j, gridTime_le_T hT (by omega)⟩
    exact Triple.continuous_mk.measurable.comp
      ((((hX.adapted _ htj).mono (𝓕.le _)).measurable).prodMk
        ((((hY.adapted _ htj).mono (𝓕.le _)).measurable).prodMk
          (((memL2At_zBar hT hZ j).1.mono (𝓕.le _)).measurable)))
  have hNτ : (N : ℝ≥0∞) * ENNReal.ofReal (stepSize T N) = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [stepSize]
    field_simp
  calc ∑ j : Fin N, ∫⁻ ω, coeffMajorant P (Set.Icc (gridTime T N j) (gridTime T N (j + 1))) r c
        (tripleExt T X Y Z) (fun ω => Triple.mk (X (gridTime T N j) ω) (Y (gridTime T N j) ω)
          (zBar P 𝓕 T N Z j ω)) ω ∂P
      ≤ ∑ j : Fin N, (2 * r ^ 2 * ENNReal.ofReal (stepSize T N)
          + 2 * c * (ENNReal.ofReal (stepSize T N) * regSup P T N X Y + regZ P 𝓕 T N Z j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lintegral_coeffMajorant _ r c hΘm (hθm j), volume_cell]
        exact add_le_add le_rfl (mul_le_mul_right (lintegral_triple_cell_le hT hX hY hZ j) _)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (N : ℝ≥0∞) * (2 * r ^ 2 * ENNReal.ofReal (stepSize T N))
              + 2 * c * ((N : ℝ≥0∞) * (ENNReal.ofReal (stepSize T N) * regSup P T N X Y)
                + ∑ j, regZ P 𝓕 T N Z j)
            = 2 * r ^ 2 * ((N : ℝ≥0∞) * ENNReal.ofReal (stepSize T N))
              + 2 * c * (((N : ℝ≥0∞) * ENNReal.ofReal (stepSize T N)) * regSup P T N X Y
                + ∑ j, regZ P 𝓕 T N Z j) := by ring
          _ = _ := by rw [hNτ]

end MVFBSDE.ItoStep
