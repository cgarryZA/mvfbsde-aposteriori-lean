/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Horizon.SolutionM2

/-!
# The paper's solution class with the diffusion read up to a `dt ⊗ dP`-null set

The paper's class `ℳ²` bounds `𝔼 ∫_0^T |Z_t|² dt` only, so `𝔼|Z_t|²` may be infinite on a
Lebesgue-null set of times. At such a time the law of `Θ_t = (X_t, Y_t, Z_t)` lies outside `𝒫₂`,
where nothing constrains the diffusion, and `s ↦ σ(s, Θ_s, ℙ_{Θ_s})` need not be adapted at that
time nor jointly measurable. `PaperSolutionAE` asks the evaluated diffusion only to agree
`dt ⊗ dP`-almost everywhere on `[0, T]` with a process in `ℳ²`; everything else is as in
`PaperSolution`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {n m d : ℕ}

/-- A solution of the MV-FBSDE (1.1) on `[0, T]` in the paper's class `ℳ²`, in the finite-horizon
setting `S`, with the diffusion along the solution read up to a `dt ⊗ dP`-null set: `X, Y, Z ∈ ℳ²`,
the evaluated diffusion `σ(·, Θ, ℙ_Θ)` agrees `dt ⊗ dP`-almost everywhere on `[0, T]` with some
process in `ℳ²`, `b(·, Θ, ℙ_Θ)` and `f(·, Θ, ℙ_Θ)` are almost surely integrable on `[0, T]`, and
for every `t ∈ [0, T]`, almost surely, the two equations of (1.1) hold with the Itô integrals of
`IsMatItoIntegralAt`.

It differs from `PaperSolution` in the field `σ_mem` only. `PaperSolution` asks the evaluated
diffusion itself to lie in `ℳ²`: `𝓕_t`-measurable at every `t ∈ [0, T]` and jointly measurable.
At the (Lebesgue-null) times where `𝔼|Z_t|² = ∞` the law `ℙ_{Θ_t}` is outside `𝒫₂`, where the
diffusion is unconstrained, so that requirement can fail for a version of a solution of the
paper. The Itô integral of `IsMatItoIntegralAt` and the Lebesgue integrals of the drift and the
driver depend only on the `dt ⊗ dP`-class of their integrands on `[0, T]`, so the equations and
the integrability of `b` and `f` read the same for the evaluated coefficients as for any of their
versions; in particular the Itô integral of the forward equation is that of the `ℳ²`
representative of `σ_mem`. -/
structure PaperSolutionAE {T : ℝ} (S : Bridges.BrownianSettingOn P T d) (ξ₀ : Ω → Vec n)
    (gen : Generator Ω n m d) (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d) :
    Prop where
  X_mem : InM2 P S.filtration T X
  Y_mem : InM2 P S.filtration T Y
  Z_mem : InM2 P S.filtration T Z
  σ_mem : ∃ D : ℝ → Ω → Mat n d, InM2 P S.filtration T D ∧
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      D s ω = gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))
  b_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  f_integrable : ∀ᵐ ω ∂P, IntegrableOn
    (fun s => gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
    (Set.Icc 0 T)
  forward : ∀ t ∈ Set.Icc 0 T, ∃ J : Ω → Vec n,
    IsMatItoIntegralAt P S.filtration T S.W
      (fun s ω => gen.σ ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s))) t J ∧
    X t =ᵐ[P] fun ω => ξ₀ ω
      + (∫ s in Set.Icc 0 t, gen.b ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
      + J ω
  backward : ∀ t ∈ Set.Icc 0 T, ∃ JT Jt : Ω → Vec m,
    IsMatItoIntegralAt P S.filtration T S.W Z T JT ∧
    IsMatItoIntegralAt P S.filtration T S.W Z t Jt ∧
    Y t =ᵐ[P] fun ω => gen.g ω (X T ω) (law P (X T))
      + (∫ s in Set.Icc t T, gen.f ω s (tripleProcess X Y Z s ω) (law P (tripleProcess X Y Z s)))
      - (JT ω - Jt ω)

end MVFBSDE
