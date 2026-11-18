/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.Section4PaperAE

/-!
# The approximations Theorem 4.2 admits

Theorem 4.2 (Theorem 4.3 of the journal version) bounds the error of every triple
`(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0`. Membership of `(X̂, Ŷ, Ẑ, 0)` in `𝒮_N^0` asks only that each component be
adapted to the grid σ-algebras `𝓕_{t_i}` and square integrable: the driving process enters
`𝒮_N` only through the strong orthogonality of the martingale component, which is `0` here.
So the theorem holds for a triple produced by any scheme, whatever increments drive it, provided
its values are `𝓕_{t_i}`-measurable and square integrable; the estimator is evaluated with the
Brownian increments.

* `inSN0_ofTriple_iff`: `(X̂, Ŷ, Ẑ, 0) ∈ 𝒮_N^0` for a driver `W` if and only if `X̂, Ŷ, Ẑ` are
  grid adapted and square integrable; in particular the driver does not matter
  (`inSN0_ofTriple_driver_iff`).
* `BrownianSettingOn.initial_le_filtration`, `BrownianSettingOn.rawFiltration_le_filtration`:
  the initial σ-algebra `𝓕₀`, and `𝓕₀ ⊔ σ(W_s : s ≤ t)`, lie in `𝓕_t`. A value that is a
  measurable function of `𝓕₀`-measurable variables (for instance increments of a random walk or
  of a quadrature rule drawn in advance, independently of `W`) and of `W` up to `t_i` is
  `𝓕_{t_i}`-measurable.
* `a_posterior_conts_adapted_paperAE_of_gridAdapted`: the corrected clause of Theorem 4.2 in the
  paper's setting for every grid-adapted square-integrable triple.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n m d N : ℕ}

/-- The tuple `(X̂, Ŷ, Ẑ, 0)` lies in `𝒮_N^0` for a driving process `W` exactly when `X̂`, `Ŷ`
and `Ẑ` are adapted to the grid σ-algebras and square integrable. -/
theorem inSN0_ofTriple_iff (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (W : Fin (N + 1) → Ω → Vec d) (Xh : Fin (N + 1) → Ω → Vec n)
    (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    InSN0 P 𝓕 T N W (Tuple.ofTriple Xh Yh Zh) ↔
      GridAdaptedL2 P 𝓕 T N Xh ∧ GridAdaptedL2 P 𝓕 T N Yh ∧ GridAdaptedL2 P 𝓕 T N Zh := by
  constructor
  · rintro ⟨h, -⟩
    exact ⟨h.X, h.Y, h.Z⟩
  · rintro ⟨hX, hY, hZ⟩
    have hmart : IsGridMartingale P 𝓕 T N fun (_ : Fin (N + 1)) (_ : Ω) => (0 : Vec m) :=
      ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _, fun _ => by simp⟩
    refine ⟨⟨hX, hY, hZ, fun _ => ⟨stronglyMeasurable_const, MemLp.zero'⟩,
      ae_of_all _ fun _ => rfl, hmart, ?_⟩, fun _ => ae_of_all _ fun _ => rfl⟩
    have h0 : (fun (i : Fin (N + 1)) ω => Mat.outer ((Tuple.ofTriple Xh Yh Zh).M i ω) (W i ω)) =
        fun _ _ => (0 : Mat m d) := by
      funext i ω; exact Mat.outer_zero_left _
    unfold StronglyOrthogonal
    rw [h0]
    exact ⟨fun _ => stronglyMeasurable_const, fun _ => integrable_zero _ _ _, fun _ => by simp⟩

/-- Membership of `(X̂, Ŷ, Ẑ, 0)` in `𝒮_N^0` does not depend on the driving process. -/
theorem inSN0_ofTriple_driver_iff (P : Measure Ω) (𝓕 : Filtration ℝ m0) (T : ℝ)
    (W W' : Fin (N + 1) → Ω → Vec d) (Xh : Fin (N + 1) → Ω → Vec n)
    (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d) :
    InSN0 P 𝓕 T N W (Tuple.ofTriple Xh Yh Zh) ↔ InSN0 P 𝓕 T N W' (Tuple.ofTriple Xh Yh Zh) := by
  rw [inSN0_ofTriple_iff, inSN0_ofTriple_iff]

namespace Bridges.BrownianSettingOn

variable {P : Measure Ω} {T : ℝ} (S : BrownianSettingOn P T d)

/-- `𝓕₀ ⊔ σ(W_s : 0 ≤ s ≤ t ∧ T)` lies in the filtration of Section 4 at time `t`. -/
lemma rawFiltration_le_filtration (t : ℝ) : S.rawFiltration t ≤ S.filtration t :=
  LevyStochCalc.Probability.le_aug (S.rawFiltration.le t)

/-- The initial σ-algebra `𝓕₀` lies in the filtration of Section 4 at every time. -/
lemma initial_le_filtration (t : ℝ) : S.initial ≤ S.filtration t :=
  le_sup_left.trans (S.rawFiltration_le_filtration t)

/-- A grid process whose value at `t_i` is strongly measurable for `𝓕₀ ⊔ σ(W_s : s ≤ t_i)` and
square integrable is adapted to the filtration of Section 4 and square integrable on the grid. -/
lemma gridAdaptedL2_of_raw {E : Type*} [NormedAddCommGroup E] {k : ℕ} {U : Fin k → Ω → E}
    (hU : ∀ i : Fin k, StronglyMeasurable[S.rawFiltration (gridTime T N i)] (U i))
    (hU2 : ∀ i : Fin k, MemLp (U i) 2 P) : GridAdaptedL2 P S.filtration T N U :=
  fun i => ⟨(hU i).mono (S.rawFiltration_le_filtration _), hU2 i⟩

end Bridges.BrownianSettingOn

namespace Acceptance

/-- Theorem 4.2 (Theorem 4.3 of the journal version), corrected, with adapted coefficients, in the
paper's setting, for every triple of grid processes that is adapted to the grid σ-algebras and
square integrable: the three inequalities `ERR ≤ C (R + ℰ_π)`, `ERR_π ≤ C (R + ℰ_π)` and
`ℰ_π ≤ C (R + ERR_π)`, with `R = ω̄(τ_N)² + R_π(X, Y, Z)` and `ℰ_π` evaluated with the Brownian
increments. -/
theorem a_posterior_conts_adapted_paperAE_of_gridAdapted :
    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d)
      (G : Matrix (Fin m) (Fin n) ℝ) (α β₁ β₂ L : ℝ),
      AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L → gen.IsAdapted S.filtration T →
      gen.SigmaMeasurableW2 T →
    ∀ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T gen ρ →
    ∀ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionAE S ξ₀ gen X Y Z →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∀ (Xh : Fin (N + 1) → Ω → Vec n) (Yh : Fin (N + 1) → Ω → Vec m) (Zh : Fin N → Ω → Mat m d),
        GridAdaptedL2 P S.filtration T N Xh → GridAdaptedL2 P S.filtration T N Yh →
        GridAdaptedL2 P S.filtration T N Zh →
        errCont P T N X Y Z Xh Yh Zh ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        errGrid P S.filtration T N X Y Z Xh Yh Zh
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)) ∧
        estimator P T N ξ₀ gen (S.gridW N) (Tuple.ofTriple Xh Yh Zh)
          ≤ ENNReal.ofReal C * (ρ (ENNReal.ofReal (stepSize T N)) ^ 2
            + pathRegularity P S.filtration T N X Y Z
            + errGrid P S.filtration T N X Y Z Xh Yh Zh) := by
  intro n m d hn hm hd T hT Ω _ P _ S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ X Y Z hsol
  obtain ⟨C, hC, N₀, hb⟩ :=
    a_posterior_conts_adapted_paperAE n m d hn hm hd T hT Ω P S ξ₀ gen G α β₁ β₂ L hH hAd hσ ρ hρ
      X Y Z hsol
  exact ⟨C, hC, N₀, fun N hN hN₀ Xh Yh Zh hX hY hZ =>
    hb N hN hN₀ Xh Yh Zh ((inSN0_ofTriple_iff P S.filtration T (S.gridW N) Xh Yh Zh).2
      ⟨hX, hY, hZ⟩)⟩

end Acceptance

end MVFBSDE
