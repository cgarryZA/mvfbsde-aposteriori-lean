/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContStepVersion

/-!
# Solutions in `ℳ²` for two generators that agree along the solution

A solution in `PaperSolutionAE` reads its drift, diffusion and driver only through their values
along the solution up to a `dt ⊗ dP`-null set, and its terminal function only through its value
at `X_T` up to a `P`-null set. So a solution for one generator is a solution for every generator
whose coefficients agree with its coefficients in this sense along it.

* `PaperSolutionAE.of_alongSol_ae`: the transfer.
* `interp_shift_b`, `interp_shift_σ`, `interp_shift_f`, `interp_shift_g`: the interpolated
  generator at `λ₀` with the sources shifted by `δ` times the differences of the coefficients
  and the reference system is the interpolated generator at `λ₀ + δ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ} {n m d : ℕ}
  {S : Bridges.BrownianSettingOn P T d} {ξ₀ : Ω → Vec n}
  {X : ℝ → Ω → Vec n} {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}

/-- **Transfer of a solution between generators.** If the drift, diffusion and driver of
`gen'` agree along `(X, Y, Z)` with those of `gen`, `dt ⊗ dP`-almost everywhere on `[0, T]`, and
their terminal functions agree at `X_T` almost surely, then a solution for `gen` in
`PaperSolutionAE` is a solution for `gen'`. -/
theorem PaperSolutionAE.of_alongSol_ae {gen gen' : Generator Ω n m d}
    (h : PaperSolutionAE S ξ₀ gen X Y Z)
    (hb : AeEqOn P T (alongSol P gen'.b X Y Z) (alongSol P gen.b X Y Z))
    (hσ : AeEqOn P T (alongSol P gen'.σ X Y Z) (alongSol P gen.σ X Y Z))
    (hf : AeEqOn P T (alongSol P gen'.f X Y Z) (alongSol P gen.f X Y Z))
    (hg : (fun ω => gen'.g ω (X T ω) (law P (X T))) =ᵐ[P]
      fun ω => gen.g ω (X T ω) (law P (X T))) :
    PaperSolutionAE S ξ₀ gen' X Y Z := by
  refine ⟨h.X_mem, h.Y_mem, h.Z_mem, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨D, hD, hDe⟩ := h.σ_mem
    refine ⟨D, hD, ?_⟩
    filter_upwards [hDe, hσ] with ω h1 h2
    filter_upwards [h1, h2] with s e1 e2
    rw [e1]
    exact e2.symm
  · filter_upwards [h.b_integrable, hb] with ω h1 h2
    exact h1.congr_fun_ae (h2.mono fun s hs => hs.symm)
  · filter_upwards [h.f_integrable, hf] with ω h1 h2
    exact h1.congr_fun_ae (h2.mono fun s hs => hs.symm)
  · intro t ht
    obtain ⟨J, hJ, hX⟩ := h.forward t ht
    refine ⟨J, isMatItoIntegralAt_congr ht hσ hJ, ?_⟩
    filter_upwards [hX, hb] with ω h1 h2
    rw [h1]
    have h3 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), alongSol P gen.b X Y Z s ω
        = alongSol P gen'.b X Y Z s ω :=
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl ht.2) h2).mono
        fun s hs => hs.symm
    have h4 := integral_congr_ae h3
    simp only [alongSol] at h4
    rw [h4]
  · intro t ht
    obtain ⟨JT, Jt, hJT, hJt, hY⟩ := h.backward t ht
    refine ⟨JT, Jt, hJT, hJt, ?_⟩
    filter_upwards [hY, hf, hg] with ω h1 h2 h3
    rw [h1, h3]
    have h4 : ∀ᵐ s ∂(volume.restrict (Set.Icc t T)), alongSol P gen.f X Y Z s ω
        = alongSol P gen'.f X Y Z s ω :=
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ht.1 le_rfl) h2).mono
        fun s hs => hs.symm
    have h5 := integral_congr_ae h4
    simp only [alongSol] at h5
    rw [h5]

section Shift

variable (gen : Generator Ω n m d) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam δ : ℝ)
  (src src' : ContSources Ω n m d)

/-- The drift of the interpolated system at `λ₀` with the drift source shifted by
`δ (b + β₁ G^* y)` is the drift at `λ₀ + δ`. -/
lemma interp_shift_b {s : ℝ} {ω : Ω}
    (h : src'.φ s ω = src.φ s ω + δ • (alongSol P gen.b X Y Z s ω
      + β₁ • Matrix.toEuclideanLin G.transpose (Y s ω))) :
    alongSol P (gen.interp G β₁ β₂ (lam + δ) src).b X Y Z s ω
      = alongSol P (gen.interp G β₁ β₂ lam src').b X Y Z s ω := by
  simp only [alongSol, Generator.interp, tripleProcess, Triple.y_mk] at h ⊢
  rw [h]
  module

/-- The diffusion of the shifted interpolated system. -/
lemma interp_shift_σ {s : ℝ} {ω : Ω}
    (h : src'.ψ s ω = src.ψ s ω + δ • (alongSol P gen.σ X Y Z s ω
      + β₁ • Mat.leftMul G.transpose (Z s ω))) :
    alongSol P (gen.interp G β₁ β₂ (lam + δ) src).σ X Y Z s ω
      = alongSol P (gen.interp G β₁ β₂ lam src').σ X Y Z s ω := by
  simp only [alongSol, Generator.interp, tripleProcess, Triple.z_mk] at h ⊢
  rw [h]
  module

/-- The driver of the shifted interpolated system. -/
lemma interp_shift_f {s : ℝ} {ω : Ω}
    (h : src'.γ s ω = src.γ s ω + δ • (alongSol P gen.f X Y Z s ω
      - β₂ • Matrix.toEuclideanLin G (X s ω))) :
    alongSol P (gen.interp G β₁ β₂ (lam + δ) src).f X Y Z s ω
      = alongSol P (gen.interp G β₁ β₂ lam src').f X Y Z s ω := by
  simp only [alongSol, Generator.interp, tripleProcess, Triple.x_mk] at h ⊢
  rw [h]
  module

/-- The terminal function of the shifted interpolated system. -/
lemma interp_shift_g {U : Ω → Vec n} {ω : Ω}
    (h : src'.η ω = src.η ω + δ • (gen.g ω (U ω) (law P U) - Matrix.toEuclideanLin G (U ω))) :
    (gen.interp G β₁ β₂ (lam + δ) src).g ω (U ω) (law P U)
      = (gen.interp G β₁ β₂ lam src').g ω (U ω) (law P U) := by
  simp only [Generator.interp] at h ⊢
  rw [h]
  module

end Shift

end ContStep

end Acceptance

end MVFBSDE
