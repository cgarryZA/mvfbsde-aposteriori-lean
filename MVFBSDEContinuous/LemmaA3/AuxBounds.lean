/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Reliability

/-!
# The auxiliary processes against the estimator

For a tuple `û ∈ 𝒮_N` and its auxiliary processes `ū` of Section 3, the distances
`𝔼|X̂_k - X̄_k|²`, `𝔼|Ŷ_k - Ȳ_k|²` and the right side `auxGap` of Proposition 2.1 for the pair
are bounded by the four terms `auxEstimator` of the estimator (3.1). These are the bounds inside
`Reliability.errorSq_le_of_stab`, stated separately.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.LemmaA3

open Reliability

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m0} {T L : ℝ}
  {W : Fin (N + 1) → Ω → Vec d} {gen : Generator Ω n m d}

/-- The distances between `û` and its auxiliary processes, and the right side of
Proposition 2.1 for the pair, against the four terms of the estimator. -/
theorem aux_bounds (hT : 0 < T) (hN : 1 ≤ N) (had : gen.IsAdapted 𝓕 T)
    (hlip : LipschitzH1 P T gen L) (hci : CoeffIntegrability P 𝓕 T gen)
    (hW : IsDrivingMartingale P 𝓕 T N W) {ξ₀ : Ω → Vec n} {û : Tuple Ω n m d N}
    (hû : InSN P 𝓕 T N W û) :
    (∀ k : Fin (N + 1), meanSq P (fun ω => û.X k ω - (û.auxiliary P T N gen W).X k ω)
        ≤ auxEstimator P T N ξ₀ gen W û) ∧
    (∀ k : Fin (N + 1), meanSq P (fun ω => û.Y k ω - (û.auxiliary P T N gen W).Y k ω)
        ≤ auxEstimator P T N ξ₀ gen W û) ∧
    auxGap P T N ξ₀ gen W û ≤ (9 + 2 * ENNReal.ofReal (4 * L ^ 2)
        + 3 * ENNReal.ofReal T * ENNReal.ofReal (4 * L ^ 2)) * auxEstimator P T N ξ₀ gen W û := by
  set v := û.auxiliary P T N gen W with hv
  have hvS : InSN P 𝓕 T N W v := auxiliary_inSN hT hN had hlip hci hW hû
  set A := meanSq P (fun ω => û.X 0 ω - ξ₀ ω) with hA
  set B := meanSq P (fun ω => û.Y (Fin.last N) ω
      - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) with hB
  set SX := ⨆ i : Fin N, meanSq P fun ω => û.X i.succ ω - v.X i.succ ω with hSX
  set SY := ⨆ i : Fin N, meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω with hSY
  set K := ENNReal.ofReal (4 * L ^ 2) with hK
  set τ := stepSize T N with hτdef
  have hEst : auxEstimator P T N ξ₀ gen W û = A + B + SX + SY := rfl
  rw [hEst]
  set E := A + B + SX + SY with hE
  have hAE : A ≤ E := le_self_add.trans (le_self_add.trans le_self_add)
  have hBE : B ≤ E := le_add_self.trans (le_self_add.trans le_self_add)
  have hSXYE : SX + SY ≤ E := by
    rw [hE, add_assoc]; exact le_add_self
  have hSXE : SX ≤ E := le_self_add.trans hSXYE
  have hSYE : SY ≤ E := le_add_self.trans hSXYE
  -- the differences at every index
  have hdX : ∀ k : Fin (N + 1), meanSq P (fun ω => û.X k ω - v.X k ω) ≤ SX := by
    intro k
    induction k using Fin.cases with
    | zero => simp [hv, auxiliary_X_zero, meanSq]
    | succ i => exact le_iSup (fun i : Fin N => meanSq P fun ω => û.X i.succ ω - v.X i.succ ω) i
  have hdY : ∀ k : Fin (N + 1), meanSq P (fun ω => û.Y k ω - v.Y k ω) ≤ SY := by
    intro k
    induction k using Fin.cases with
    | zero => simp [hv, auxiliary_Y_zero, meanSq]
    | succ i => exact le_iSup (fun i : Fin N => meanSq P fun ω => û.Y i.succ ω - v.Y i.succ ω) i
  -- the Lipschitz bound for the coefficients
  have hlipΘ : ∀ {F : Type} [NormedAddCommGroup F]
      (φ : Ω → Triple n m d → Measure (Triple n m d) → F),
      (∀ᵐ ω ∂P, IsLipschitzW2 L (φ ω)) → ∀ i : Fin N,
      meanSq P (fun ω => φ ω (v.Θ i ω) (law P (v.Θ i)) - φ ω (û.Θ i ω) (law P (û.Θ i)))
        ≤ K * (SX + SY) := by
    intro F _ φ hφ i
    refine (meanSq_sub_le_of_isLipschitzW2 hφ (hvS.memLp_Θ i) (hû.memLp_Θ i)).trans ?_
    gcongr
    have h := meanSq_tripleMk_sub_le (P := P) (X₁ := v.X i.castSucc) (X₂ := û.X i.castSucc)
      (Y₁ := v.Y i.castSucc) (Y₂ := û.Y i.castSucc) (Z₁ := v.Z i) (Z₂ := û.Z i)
      ((hvS.X _).2.sub (hû.X _).2).1 ((hvS.Y _).2.sub (hû.Y _).2).1
    have hZ : meanSq P (fun ω => v.Z i ω - û.Z i ω) = 0 := by simp [hv, Tuple.auxiliary, meanSq]
    rw [hZ, add_zero, meanSq_sub_comm (v.X _), meanSq_sub_comm (v.Y _)] at h
    exact h.trans (add_le_add (hdX _) (hdY _))
  have hLt : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.b ω t) ∧
      IsLipschitzW2 L (gen.σ ω t) ∧ IsLipschitzW2 L (gen.f ω t) := fun t ht =>
    hlip.ae.mono fun _ h => h.1 t ht
  have ht : ∀ i : Fin N, gridTime T N i ∈ Set.Icc 0 T := fun i =>
    gridTime_mem_Icc hT.le hN i.2.le
  -- the sum
  have hNτ : (N : ℝ≥0∞) * ENNReal.ofReal τ = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [τ, stepSize]
    field_simp
  have hsum : ∑ i : Fin N,
        (meanSq P (fun ω => gen.f ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.f ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal τ
          + meanSq P (fun ω => gen.b ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.b ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal τ
          + meanSq P (fun ω => gen.σ ω (gridTime T N i) (v.Θ i ω) (law P (v.Θ i))
            - gen.σ ω (gridTime T N i) (û.Θ i ω) (law P (û.Θ i))) * ENNReal.ofReal τ)
      ≤ 3 * ENNReal.ofReal T * K * E := by
    calc _ ≤ ∑ _i : Fin N, (K * (SX + SY) * ENNReal.ofReal τ + K * (SX + SY) * ENNReal.ofReal τ
            + K * (SX + SY) * ENNReal.ofReal τ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          · exact hlipΘ (fun ω => gen.f ω (gridTime T N i))
              ((hLt _ (ht i)).mono fun _ h => h.2.2) i
          · exact hlipΘ (fun ω => gen.b ω (gridTime T N i))
              ((hLt _ (ht i)).mono fun _ h => h.1) i
          · exact hlipΘ (fun ω => gen.σ ω (gridTime T N i))
              ((hLt _ (ht i)).mono fun _ h => h.2.1) i
      _ = 3 * ((N : ℝ≥0∞) * ENNReal.ofReal τ) * K * (SX + SY) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 3 * ENNReal.ofReal T * K * E := by rw [hNτ]; gcongr
  -- the terminal term
  have hXN : MemL2At P (𝓕 T) (û.X (Fin.last N)) := by
    have := hû.X (Fin.last N); rwa [gridTime_last hN] at this
  have hXN' : MemL2At P (𝓕 T) (v.X (Fin.last N)) := by
    have := hvS.X (Fin.last N); rwa [gridTime_last hN] at this
  have hgm : ∀ {X : Ω → Vec n}, MemL2At P (𝓕 T) X →
      AEStronglyMeasurable (fun ω => gen.g ω (X ω) (law P X)) P := fun {X} hX =>
    ((measurable_comp_prodMk (φ := fun ω x => gen.g ω x (law P X))
      (had.g _ (law_mem_P2 hX.2)) hX.1.measurable).mono (𝓕.le T) le_rfl).aestronglyMeasurable
  have hterm : meanSq P (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - v.Y (Fin.last N) ω) ≤ 2 * K * E + 4 * E + 4 * E := by
    have e : (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - v.Y (Fin.last N) ω) = fun ω =>
          (gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
            - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))))
          + ((gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))) - û.Y (Fin.last N) ω)
            + (û.Y (Fin.last N) ω - v.Y (Fin.last N) ω)) := by
      funext ω; abel
    rw [e]
    refine (meanSq_add_le (U := fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
      - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N))))
      ((hgm hXN').sub (hgm hXN))).trans ?_
    have h1 : meanSq P (fun ω => gen.g ω (v.X (Fin.last N) ω) (law P (v.X (Fin.last N)))
        - gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))) ≤ K * E := by
      refine (meanSq_sub_le_of_isLipschitzW2 (hlip.ae.mono fun _ h => h.2) hXN'.2 hXN.2).trans ?_
      gcongr
      rw [meanSq_sub_comm]
      exact (hdX _).trans hSXE
    have h2 := meanSq_add_le (P := P)
      (U := fun ω => gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))
        - û.Y (Fin.last N) ω) (V := fun ω => û.Y (Fin.last N) ω - v.Y (Fin.last N) ω)
      ((hgm hXN).sub (hû.Y _).2.1)
    have h3 : meanSq P (fun ω => gen.g ω (û.X (Fin.last N) ω) (law P (û.X (Fin.last N)))
        - û.Y (Fin.last N) ω) ≤ E := by rw [meanSq_sub_comm]; exact hBE
    have h4 : meanSq P (fun ω => û.Y (Fin.last N) ω - v.Y (Fin.last N) ω) ≤ E :=
      (hdY _).trans hSYE
    calc _ ≤ 2 * (K * E) + 2 * (2 * E + 2 * E) :=
          add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right (h2.trans
            (add_le_add (mul_le_mul_right h3 2) (mul_le_mul_right h4 2))) 2)
      _ = 2 * K * E + 4 * E + 4 * E := by ring
  -- the right side of Proposition 2.1
  have hgap : auxGap P T N ξ₀ gen W û
      ≤ (9 + 2 * K + 3 * ENNReal.ofReal T * K) * E := by
    have h0 : meanSq P (fun ω => ξ₀ ω - û.X 0 ω) ≤ E := by rw [meanSq_sub_comm]; exact hAE
    calc auxGap P T N ξ₀ gen W û ≤ E + (2 * K * E + 4 * E + 4 * E) + 3 * ENNReal.ofReal T * K * E :=
          add_le_add (add_le_add h0 hterm) hsum
      _ = (9 + 2 * K + 3 * ENNReal.ofReal T * K) * E := by ring
  exact ⟨fun k => (hdX k).trans hSXE, fun k => (hdY k).trans hSYE, hgap⟩

end MVFBSDE.LemmaA3
