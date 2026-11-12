/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Examples.Solutions

/-!
# A deterministic solution of the linear system (2.3) at `λ = 0` with a drift source

An explicit 4-tuple for the family (2.3) with `λ = 0`, `G = I_k`, `β₁ = β₂ = 1` (the constants
of `linearGenerator`), initial value `0`, and sources that vanish except the drift source `φ`;
for counterexamples, no statement of the paper is proved here. At `λ = 0` the generator enters
(2.3) multiplied by `0`, so the tuple solves (2.3) for every generator.

* `driftTuple k N v` is `X_i = 0` for `i < N`, `X_N = v`, `Y_i = v`, `Z = 0`, `M = 0`:
  deterministic, on every filtered probability space it lies in `𝒮_N`.
* `driftSources k T N v` is `φ_i = v` for `i < N - 1`, `φ_{N-1} = v + v / τ_N`, `ψ = 0`,
  `γ = 0`, `η = 0`.
* `driftTuple_solvesLambda`: for `T > 0`, `N ≥ 1` and every driving process, `driftTuple` solves
  (2.3) at `λ = 0` with these sources and initial value `0`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {k : ℕ}

/-- The 4-tuple `X_i = 0` (`i < N`), `X_N = v`, `Y_i = v`, `Z = 0`, `M = 0` on `π_N`. -/
def driftTuple (k : ℕ) (N : ℕ) (v : Vec k) : Tuple Ω k k k N where
  X i _ := if (i : ℕ) = N then v else 0
  Y _ _ := v
  Z _ _ := 0
  M _ _ := 0

/-- The sources `φ_i = v` (`i + 1 < N`), `φ_{N-1} = v + τ_N⁻¹ v`, `ψ = 0`, `γ = 0`, `η = 0`. -/
def driftSources (k : ℕ) (T : ℝ) (N : ℕ) (v : Vec k) : Sources Ω k k k N :=
  ⟨fun i _ => if (i : ℕ) + 1 = N then v + (stepSize T N)⁻¹ • v else v, fun _ _ => 0,
    fun _ _ => 0, fun _ => 0⟩

@[simp] lemma driftSources_ψ (T : ℝ) (N : ℕ) (v : Vec k) (i : Fin N) (ω : Ω) :
    (driftSources k T N v).ψ i ω = 0 := rfl

@[simp] lemma driftSources_γ (T : ℝ) (N : ℕ) (v : Vec k) (i : Fin N) (ω : Ω) :
    (driftSources k T N v).γ i ω = 0 := rfl

@[simp] lemma driftSources_η (T : ℝ) (N : ℕ) (v : Vec k) (ω : Ω) :
    (driftSources k T N v).η ω = 0 := rfl

@[simp] lemma driftTuple_Y (N : ℕ) (v : Vec k) (i : Fin (N + 1)) (ω : Ω) :
    (driftTuple k N v).Y i ω = v := rfl

lemma driftTuple_inSN (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0) (T : ℝ)
    (N : ℕ) (W : Fin (N + 1) → Ω → Vec k) (v : Vec k) :
    InSN P 𝓕 T N W (driftTuple k N v) := by
  have h0 := zero_inSN (n := k) (m := k) (d := k) P 𝓕 T N W
  refine ⟨fun i => ?_, fun _ => memL2At_const _, h0.Z, h0.M, h0.M_zero, h0.martingale,
    h0.orthogonal⟩
  exact memL2At_const (if (i : ℕ) = N then v else 0)

lemma driftSources_admissible (P : Measure Ω) [IsFiniteMeasure P] (𝓕 : Filtration ℝ m0)
    (T : ℝ) (N : ℕ) (v : Vec k) :
    (driftSources (Ω := Ω) k T N v).Admissible P 𝓕 T N :=
  ⟨fun i => memL2At_const (if (i : ℕ) + 1 = N then v + (stepSize T N)⁻¹ • v else v),
    fun _ => memL2At_zero, fun _ => memL2At_zero, memL2At_zero⟩

/-- For `T > 0` and `N ≥ 1`, `driftTuple` solves (2.3) at `λ = 0` with `G = I_k`,
`β₁ = β₂ = 1`, the sources `driftSources` and initial value `0`, for every generator and every
driving process. -/
lemma driftTuple_solvesLambda (P : Measure Ω) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (v : Vec k) (gen : Generator Ω k k k) (W : Fin (N + 1) → Ω → Vec k) :
    SolvesLambda P T N 1 1 1 0 (fun _ => 0) gen (driftSources k T N v) W
      (driftTuple k N v) where
  forward i := ae_of_all _ fun ω => by
    have hτ : stepSize T N ≠ 0 := (div_pos hT (by exact_mod_cast hN)).ne'
    have hi : (i : ℕ) ≠ N := i.isLt.ne
    simp only [increment_apply, driftTuple, driftSources, Fin.val_succ, Fin.val_castSucc,
      if_neg hi, Matrix.transpose_one, toEuclideanLin_one_apply, Mat.leftMul_one, sub_zero,
      one_smul, zero_smul, add_zero, neg_zero, Mat.mulVec_zero_left]
    by_cases h : (i : ℕ) + 1 = N
    · rw [if_pos h, if_pos h, neg_add_cancel_left, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    · rw [if_neg h, if_neg h, neg_add_cancel, smul_zero]
  backward i := ae_of_all _ fun ω => by
    have hi : (i : ℕ) ≠ N := i.isLt.ne
    simp [increment_apply, driftTuple, Tuple.Θ, hi]
  initial := ae_of_all _ fun ω => by
    simp only [driftTuple, Fin.val_zero]
    rw [if_neg (by omega)]
  terminal := ae_of_all _ fun ω => by
    simp [driftTuple]

/-- The second moment of a constant under a probability measure is the squared norm. -/
lemma meanSq_const (P : Measure Ω) [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    (c : E) : meanSq P (fun _ => c) = ‖c‖ₑ ^ 2 := by
  simp [meanSq]

end MVFBSDE
