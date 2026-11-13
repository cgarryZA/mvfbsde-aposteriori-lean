/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4TimeError
import MVFBSDEContinuous.Estimates.Triangle
import MVFBSDE.Acceptance.Section2WellPosedness
import MVFBSDE.Acceptance.Section3

/-!
# Theorem 4.2 with adapted coefficients

The a posteriori estimates of Theorem 4.2 (Theorem 4.3 of the journal version) for generators
with adapted coefficients: the two bounds between the grid error `ERR_π` and the estimator
`ℰ_π`, the bound of `ERR` by the estimator, and the conjunctions of these.

For `N` beyond the thresholds of Theorems 2.5, 3.2 and Proposition 4.1, let `u` be the solution
of (2.1) driven by the Brownian grid, `û = (X̂, Ŷ, Ẑ, 0)` the triple, and `g` the grid values
`(X_{t_i}, Y_{t_i}, Z̄_i, 0)` of the solution of (1.1), which lie in `𝒮_N` when `R_π < ∞`. With
`D` the distance of the components `(X, Y, Z)` of two tuples (`tripleErrorSq`), `ERR_π = D(g, û)`,
Proposition 4.1 bounds `D(g, u) + 𝔼|M^π_N|²`, Theorem 3.2 bounds `D(û, u)` by `C ℰ_π(û)`, and
Theorem 3.1 bounds `ℰ_π(û)` by `C (D(û, u) + 𝔼|M^π_N|²)`. The quasi-triangle inequality of `D`
gives the two bounds with `ERR_π`, and `ERR ≤ 2 (R_π + ERR_π)` gives the bound of `ERR`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The quasi-triangle inequality of `tripleErrorSq` for tuples of `𝒮_N`. -/
lemma tripleErrorSq_triangle_inSN {P : Measure Ω} {𝓕 : Filtration ℝ m0} {T : ℝ}
    {W : Fin (N + 1) → Ω → Vec d} {u v w : Tuple Ω n m d N} (hu : InSN P 𝓕 T N W u)
    (hv : InSN P 𝓕 T N W v) :
    tripleErrorSq P T N u w ≤ 2 * tripleErrorSq P T N u v + 2 * tripleErrorSq P T N v w :=
  tripleErrorSq_triangle T (fun i => (hu.aesm_X i).sub (hv.aesm_X i))
    (fun i => (hu.aesm_Y i).sub (hv.aesm_Y i)) (fun i => (hu.aesm_Z i).sub (hv.aesm_Z i))

lemma tripleErrorSq_comm' (P : Measure Ω) (T : ℝ) (u v : Tuple Ω n m d N) :
    tripleErrorSq P T N u v = tripleErrorSq P T N v u := by
  unfold tripleErrorSq
  simp only [meanSq_sub_comm (P := P) (u.X _), meanSq_sub_comm (P := P) (u.Y _),
    meanSq_sub_comm (P := P) (u.Z _)]

/-- The constant of `thm42_bounds_of`, from the constants `C₁` of Proposition 4.1, `C₂` of
Theorem 3.2 and `C₃` of Theorem 3.1. -/
def thm42Const (C₁ C₂ C₃ : ℝ) : ℝ := 2 * C₁ + 2 * C₂ + 2 * C₃ + 2 * C₃ * C₁ + 4 * C₁ + 4 * C₂ + 2

/-- The three bounds of Theorem 4.2 that hold with adapted coefficients, for a filtration `𝓕` and
grid drivers `Wg N` that are driving martingales, from the bounds of Proposition 4.1 (constant `C₁`, threshold `N₁`), Theorem 3.2 (`C₂`, `N₂`), Theorem 3.1 (`C₃`)
and the existence of the discrete solution (`N₃`): for `N ≥ max N₁ (max N₂ N₃)`, with the
constant `thm42Const C₁ C₂ C₃`. -/
theorem thm42_bounds_of_filtration {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ mΩ} {Wg : ∀ N : ℕ, Fin (N + 1) → Ω → Vec d}
    (hWg : ∀ N : ℕ, 1 ≤ N → IsDrivingMartingale P 𝓕 T N (Wg N))
    {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hX : InM2 P 𝓕 T X) (hY : InM2 P 𝓕 T Y) (hZ : IsItoIntegrand P 𝓕 T Z) (ρ : ℝ≥0∞ → ℝ≥0∞)
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) {N₁ N₂ N₃ : ℕ}
    (h41 : ∀ N : ℕ, 1 ≤ N → N₁ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen (Wg N) u →
        errGrid P 𝓕 T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C₁ * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P 𝓕 T N X Y Z))
    (h32 : ∀ N : ℕ, 1 ≤ N → N₂ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C₂ * estimator P T N ξ₀ gen W û)
    (h31 : ∀ N : ℕ, 1 ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
      ∀ û : Tuple Ω n m d N, InSN P 𝓕 T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u →
        estimator P T N ξ₀ gen W û / ENNReal.ofReal C₃ ≤ errorSq P T N û u)
    (hwp : ∀ N : ℕ, 1 ≤ N → N₃ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P 𝓕 T N W →
        ∃ u : Tuple Ω n m d N, IsSolution P 𝓕 T N ξ₀ gen W u) :
    ∀ N : ℕ, 1 ≤ N → max N₁ (max N₂ N₃) ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P 𝓕 T N (Wg N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P 𝓕 T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal (thm42Const C₁ C₂ C₃) * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P 𝓕 T N X Y Z
            + estimator P T N ξ₀ gen (Wg N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (Wg N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal (thm42Const C₁ C₂ C₃) * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P 𝓕 T N X Y Z
            + errGrid P 𝓕 T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal (thm42Const C₁ C₂ C₃) * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P 𝓕 T N X Y Z
            + estimator P T N ξ₀ gen (Wg N) (Tuple.ofTriple Xh Yh Zh)) := by
  -- the constant
  set K : ℝ := thm42Const C₁ C₂ C₃ with hK_def
  have hK : 0 < K := by rw [hK_def, thm42Const]; positivity
  intro N hN hNN Xh Yh Zh hin
  have hN1 : N₁ ≤ N := le_of_max_le_left hNN
  have hN2 : N₂ ≤ N := le_of_max_le_left (le_of_max_le_right hNN)
  have hN3 : N₃ ≤ N := le_of_max_le_right (le_of_max_le_right hNN)
  set W := Wg N
  have hW : IsDrivingMartingale P 𝓕 T N W := hWg N hN
  set û := Tuple.ofTriple Xh Yh Zh with hû_def
  set ρ2 := ρ (ENNReal.ofReal (stepSize T N)) ^ 2
  set R := pathRegularity P 𝓕 T N X Y Z
  set E := estimator P T N ξ₀ gen W û
  set Eπ := errGrid P 𝓕 T N X Y Z Xh Yh Zh
  set Ec := errCont P T N X Y Z Xh Yh Zh
  have hKofReal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ K → ∀ x : ℝ≥0∞,
      ENNReal.ofReal a * x ≤ ENNReal.ofReal K * x := fun a _ _ _ hab x =>
    by gcongr
  by_cases hR : R = ⊤
  · have htop : ∀ x y : ℝ≥0∞, ENNReal.ofReal K * (x + R + y) = ⊤ := fun x y => by
      rw [hR, add_top, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact ⟨(htop _ _).symm ▸ le_top, (htop _ _).symm ▸ le_top, (htop _ _).symm ▸ le_top⟩
  have hR' : R < ⊤ := lt_top_iff_ne_top.2 hR
  obtain ⟨-, -, hg⟩ := ItoStep.inSN_gridTuple hT hN hX hY hZ hR' W
  set g := ItoStep.gridTuple P 𝓕 T N X Y Z
  have hû : InSN P 𝓕 T N W û := hin.1
  obtain ⟨u, hu⟩ := hwp N hN hN3 W hW
  have hu' : InSN P 𝓕 T N W u := hu.1
  -- the pieces
  have hEπ : Eπ = tripleErrorSq P T N g û := rfl
  have hgu : tripleErrorSq P T N g u + meanSq P (u.M (Fin.last N)) ≤ ENNReal.ofReal C₁ * (ρ2 + R) :=
    h41 N hN hN1 u hu
  have hûu : errorSq P T N û u = tripleErrorSq P T N û u + meanSq P (u.M (Fin.last N)) := by
    have : meanSq P (fun ω => û.M (Fin.last N) ω - u.M (Fin.last N) ω)
        = meanSq P (u.M (Fin.last N)) := by
      simp [meanSq, û, Tuple.ofTriple]
    rw [← this]; rfl
  have h32' : errorSq P T N û u ≤ ENNReal.ofReal C₂ * E := h32 N hN hN2 W hW û hû u hu
  have h31' : E ≤ ENNReal.ofReal C₃ * errorSq P T N û u := by
    have := h31 N hN W hW û hû u hu
    rwa [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hC₃).ne' ENNReal.ofReal_ne_top,
      mul_comm] at this
  have hgu1 : tripleErrorSq P T N g u ≤ ENNReal.ofReal C₁ * (ρ2 + R) := le_trans le_self_add hgu
  have hûu1 : tripleErrorSq P T N û u ≤ ENNReal.ofReal C₂ * E :=
    le_trans (le_trans le_self_add hûu.symm.le) h32'
  -- `ERR_π ≤ C (ω̄² + R_π + ℰ_π)`
  have hA : Eπ ≤ ENNReal.ofReal (2 * C₁ + 2 * C₂) * (ρ2 + R + E) := by
    rw [hEπ]
    calc tripleErrorSq P T N g û
        ≤ 2 * tripleErrorSq P T N g u + 2 * tripleErrorSq P T N u û :=
          tripleErrorSq_triangle_inSN hg hu'
      _ ≤ 2 * (ENNReal.ofReal C₁ * (ρ2 + R)) + 2 * (ENNReal.ofReal C₂ * E) := by
          rw [tripleErrorSq_comm' P T u û]; gcongr
      _ ≤ ENNReal.ofReal (2 * C₁ + 2 * C₂) * (ρ2 + R + E) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          simp only [ENNReal.ofReal_ofNat]
          calc 2 * (ENNReal.ofReal C₁ * (ρ2 + R)) + 2 * (ENNReal.ofReal C₂ * E)
              ≤ 2 * ENNReal.ofReal C₁ * (ρ2 + R + E) + 2 * ENNReal.ofReal C₂ * (ρ2 + R + E) := by
                rw [← mul_assoc, ← mul_assoc]
                have h1 : ρ2 + R ≤ ρ2 + R + E := le_self_add
                have h2 : E ≤ ρ2 + R + E := le_add_self
                gcongr
            _ = _ := by ring
  -- `ℰ_π ≤ C (ω̄² + R_π + ERR_π)`
  have hB : E ≤ ENNReal.ofReal (2 * C₃ + 2 * C₃ * C₁) * (ρ2 + R + Eπ) := by
    calc E ≤ ENNReal.ofReal C₃ * errorSq P T N û u := h31'
      _ = ENNReal.ofReal C₃ * (tripleErrorSq P T N û u + meanSq P (u.M (Fin.last N))) := by
          rw [hûu]
      _ ≤ ENNReal.ofReal C₃ * ((2 * tripleErrorSq P T N û g + 2 * tripleErrorSq P T N g u)
            + 2 * meanSq P (u.M (Fin.last N))) := by
          gcongr
          · exact tripleErrorSq_triangle_inSN hû hg
          · exact le_mul_of_one_le_left zero_le (by norm_num)
      _ = ENNReal.ofReal C₃ * (2 * Eπ
            + 2 * (tripleErrorSq P T N g u + meanSq P (u.M (Fin.last N)))) := by
          rw [hEπ, tripleErrorSq_comm' P T û g]; ring
      _ ≤ ENNReal.ofReal C₃ * (2 * Eπ + 2 * (ENNReal.ofReal C₁ * (ρ2 + R))) := by gcongr
      _ ≤ ENNReal.ofReal (2 * C₃ + 2 * C₃ * C₁) * (ρ2 + R + Eπ) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp only [ENNReal.ofReal_ofNat]
          calc ENNReal.ofReal C₃ * (2 * Eπ + 2 * (ENNReal.ofReal C₁ * (ρ2 + R)))
              = 2 * ENNReal.ofReal C₃ * Eπ + 2 * ENNReal.ofReal C₃ * ENNReal.ofReal C₁ * (ρ2 + R)
                := by ring
            _ ≤ 2 * ENNReal.ofReal C₃ * (ρ2 + R + Eπ)
                + 2 * ENNReal.ofReal C₃ * ENNReal.ofReal C₁ * (ρ2 + R + Eπ) := by
                have h1 : Eπ ≤ ρ2 + R + Eπ := le_add_self
                have h2 : ρ2 + R ≤ ρ2 + R + Eπ := le_self_add
                gcongr
            _ = _ := by ring
  -- `ERR ≤ C (ω̄² + R_π + ℰ_π)`
  have hC : Ec ≤ ENNReal.ofReal (4 * C₁ + 4 * C₂ + 2) * (ρ2 + R + E) := by
    have htri : Ec ≤ 2 * R + 2 * Eπ := errCont_le_two_mul P 𝓕 T N X Y Z Xh Yh Zh
      (fun i => (hg.aesm_X i).sub (hû.aesm_X i)) (fun i => (hg.aesm_Y i).sub (hû.aesm_Y i))
      (fun i => (hg.aesm_Z i).sub (hû.aesm_Z i))
    calc Ec ≤ 2 * R + 2 * Eπ := htri
      _ ≤ 2 * R + 2 * (ENNReal.ofReal (2 * C₁ + 2 * C₂) * (ρ2 + R + E)) := by gcongr
      _ ≤ 2 * (ρ2 + R + E) + 2 * ENNReal.ofReal (2 * C₁ + 2 * C₂) * (ρ2 + R + E) := by
          rw [← mul_assoc]
          gcongr
          exact le_trans le_add_self le_self_add
      _ = ENNReal.ofReal (4 * C₁ + 4 * C₂ + 2) * (ρ2 + R + E) := by
          have e : ENNReal.ofReal (4 * C₁ + 4 * C₂ + 2)
              = 2 * ENNReal.ofReal (2 * C₁ + 2 * C₂) + 2 := by
            rw [show 4 * C₁ + 4 * C₂ + 2 = 2 * (2 * C₁ + 2 * C₂) + 2 by ring,
              ENNReal.ofReal_add (by positivity) (by norm_num),
              ENNReal.ofReal_mul (p := 2) (by norm_num)]
            simp
          rw [e]
          ring
  refine ⟨hA.trans (hKofReal _ _ (by positivity) hK.le (by rw [hK_def, thm42Const]; nlinarith) _),
    hB.trans (hKofReal _ _ (by positivity) hK.le (by rw [hK_def, thm42Const]; nlinarith) _),
    hC.trans (hKofReal _ _ (by positivity) hK.le (by rw [hK_def, thm42Const]; nlinarith) _)⟩

/-- The three bounds of Theorem 4.2 that hold with adapted coefficients, from the bounds of
Proposition 4.1 (constant `C₁`, threshold `N₁`), Theorem 3.2 (`C₂`, `N₂`), Theorem 3.1 (`C₃`)
and the existence of the discrete solution (`N₃`): for `N ≥ max N₁ (max N₂ N₃)`, with the
constant `thm42Const C₁ C₂ C₃`. -/
theorem thm42_bounds_of {n m d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {S : BrownianSetting P d} {ξ₀ : Ω → Vec n} {gen : Generator Ω n m d}
    {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) (ρ : ℝ≥0∞ → ℝ≥0∞)
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) {N₁ N₂ N₃ : ℕ}
    (h41 : ∀ N : ℕ, 1 ≤ N → N₁ ≤ N →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen (S.gridW T N) u →
        errGrid P S.filtration T N X Y Z u.X u.Y u.Z + meanSq P (u.M (Fin.last N))
          ≤ ENNReal.ofReal C₁ * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z))
    (h32 : ∀ N : ℕ, 1 ≤ N → N₂ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P S.filtration T N W →
      ∀ û : Tuple Ω n m d N, InSN P S.filtration T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen W u →
        errorSq P T N û u ≤ ENNReal.ofReal C₂ * estimator P T N ξ₀ gen W û)
    (h31 : ∀ N : ℕ, 1 ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P S.filtration T N W →
      ∀ û : Tuple Ω n m d N, InSN P S.filtration T N W û →
      ∀ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen W u →
        estimator P T N ξ₀ gen W û / ENNReal.ofReal C₃ ≤ errorSq P T N û u)
    (hwp : ∀ N : ℕ, 1 ≤ N → N₃ ≤ N →
      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingale P S.filtration T N W →
        ∃ u : Tuple Ω n m d N, IsSolution P S.filtration T N ξ₀ gen W u) :
    ∀ N : ℕ, 1 ≤ N → max N₁ (max N₂ N₃) ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal (thm42Const C₁ C₂ C₃) * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal (thm42Const C₁ C₂ C₃) * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal (thm42Const C₁ C₂ C₃) * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) :=
  thm42_bounds_of_filtration hT (fun N _ => S.isDrivingMartingale_gridW hT N) hsol.X_mem
    hsol.Y_mem hsol.Z_mem ρ hC₁ hC₂ hC₃ h41 h32 h31 hwp

/-- The three bounds of Theorem 4.2 that hold with adapted coefficients, under one constant and
one threshold: `ERR_π ≤ C (ω̄(τ_N)² + R_π + ℰ_π)`, `ℰ_π ≤ C (ω̄(τ_N)² + R_π + ERR_π)` and
`ERR ≤ C (ω̄(τ_N)² + R_π + ℰ_π)`. -/
theorem thm42_bounds_adapted (n m d : ℕ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (T : ℝ)
    (hT : 0 < T) (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [hP : IsProbabilityMeasure P]
    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
    (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ)
    (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L) (had : gen.IsAdapted S.filtration T)
    (ρ : ℝ≥0∞ → ℝ≥0∞) (hρ : TimeRegularity P T gen ρ)
    (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d)
    (hsol : SolvesMVFBSDE S T ξ₀ gen X Y Z) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        InSN0 P S.filtration T N (S.gridW T N) (Tuple.ofTriple Xh Yh Zh) →
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) ∧
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW T N) (Tuple.ofTriple Xh Yh Zh)) := by
  obtain ⟨C₁, hC₁, N₁, h41⟩ := time_error_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  obtain ⟨C₂, hC₂, N₂, h32⟩ := error_reliable_discrete_exp_adapted n m d hn hm hd T hT Ω P
    S.filtration ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨C₃, hC₃, h31⟩ := error_efficient_discrete_exp_adapted T hT L
  obtain ⟨N₃, -, hwp⟩ := wp_bwd_imp_adapted n m d hn hm hd T hT Ω mΩ P hP S.filtration ξ₀ gen
    G α β₁ β₂ L hH had
  have hK : 0 < thm42Const C₁ C₂ C₃ := by rw [thm42Const]; positivity
  refine ⟨thm42Const C₁ C₂ C₃, hK, max N₁ (max N₂ N₃), thm42_bounds_of hT hsol ρ hC₁ hC₂ hC₃ h41
    h32 (fun N hN W hW û hû u hu => h31 n m d hn hm hd Ω P S.filtration ξ₀ gen hH.measurable had
      hH.lipschitz N hN W hW û hû u hu) fun N hN hN3 W hW => (hwp N hN hN3 W hW).1⟩

/-- The last sentence of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients: the two bounds between `ERR_π` and `ℰ_π`. -/
theorem a_posterior_conts_errGrid_adapted : PaperSpec.a_posterior_conts_errGrid_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin =>
    ⟨(h N hN hNN Xh Yh Zh hin).1, (h N hN hNN Xh Yh Zh hin).2.1⟩⟩

/-- The display (4.reliable_T) of Theorem 4.2 (Theorem 4.3 of the journal version), corrected
with `ERR_π` and adapted coefficients: `ℰ_π ≤ C (ω̄(τ_N)² + R_π + ERR_π)`. -/
theorem reliable_T_errGrid_adapted : PaperSpec.reliable_T_errGrid_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin => (h N hN hNN Xh Yh Zh hin).2.1⟩

/-- The display (4.efficient_T) of Theorem 4.2 (Theorem 4.3 of the journal version) with adapted
coefficients: `ERR ≤ C (ω̄(τ_N)² + R_π + ℰ_π)`. -/
theorem efficient_T_adapted : PaperSpec.efficient_T_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin => (h N hN hNN Xh Yh Zh hin).2.2⟩

/-- Theorem 4.2 (Theorem 4.3 of the journal version) with adapted coefficients, without the
bound of `ℰ_π` by `ERR`: the three bounds under one constant. -/
theorem a_posterior_conts_adapted : PaperSpec.a_posterior_conts_adapted := by
  intro n m d hn hm hd T hT Ω mΩ P hP S ξ₀ gen G α β₁ β₂ L hH had ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, h⟩ := thm42_bounds_adapted n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L
    hH had ρ hρ X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hNN Xh Yh Zh hin =>
    ⟨(h N hN hNN Xh Yh Zh hin).2.2, (h N hN hNN Xh Yh Zh hin).1,
      (h N hN hNN Xh Yh Zh hin).2.1⟩⟩

end MVFBSDE.Acceptance

