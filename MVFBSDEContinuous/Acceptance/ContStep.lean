/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.ContStepContraction

/-!
# The continuation step in continuous time

`cont_step`: the continuation step of the method of continuation for (1.1) (the continuous-time
analogue of Proposition 2.4 of arXiv v3, Proposition 2.7 of the journal version). If the
interpolated system at `λ₀ ∈ [0, 1)` is solvable for every initial value in `L²(𝓕_0)` and every
admissible source, so is the system at every `λ ∈ [λ₀, λ₀ + c₀]`, `λ ≤ 1`.

The proof is a Picard iteration. With `δ = λ - λ₀`, an input `(x, y, z, ξ)` (`x, y, z ∈ ℳ²`,
`ξ ∈ L²(𝓕_T)`) is sent to a solution `(X, Y, Z)` at `λ₀` with the sources shifted along the
input (`ContStepSources`), read as `(X, Y, Z, X_T)`. The stability estimate makes this a
contraction for the squared distance `D` of `ContStepContraction` when `δ ≤ c₀`; the iterates
converge in `L²`, the limit has a version which is an input (`ContStepVersion`), and the solution
for this input is at distance `0` from it. Along that solution the shifted system at `λ₀` and the
system at `λ` have the same coefficients up to null sets (`ContStepTransfer`), so it solves the
system at `λ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDE

namespace Acceptance

namespace ContStep

set_option linter.unusedSectionVars false

section Helpers

/-- A sequence with `d_{k+1} ≤ d_k / 4` satisfies `d_k ≤ d_0 / 4ᵏ`. -/
lemma le_geometric {u : ℕ → ℝ≥0∞} (h : ∀ k, u (k + 1) ≤ ENNReal.ofReal (1 / 4) * u k) (k : ℕ) :
    u k ≤ u 0 * ENNReal.ofReal (1 / 4) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc u (k + 1) ≤ ENNReal.ofReal (1 / 4) * u k := h k
      _ ≤ ENNReal.ofReal (1 / 4) * (u 0 * ENNReal.ofReal (1 / 4) ^ k) := by gcongr
      _ = u 0 * ENNReal.ofReal (1 / 4) ^ (k + 1) := by ring

/-- If `e² ≤ D qᵏ` then `e ≤ √D (√q)ᵏ`. -/
lemma le_sqrt_geometric {e D q : ℝ≥0∞} {k : ℕ} (h : e ^ 2 ≤ D * q ^ k) :
    e ≤ D ^ (1 / 2 : ℝ) * (q ^ (1 / 2 : ℝ)) ^ k := by
  have h1 : e = (e ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 : (D * q ^ k) ^ (1 / 2 : ℝ) = D ^ (1 / 2 : ℝ) * (q ^ (1 / 2 : ℝ)) ^ k := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (k : ℝ)]
  rw [h1, ← h2]
  exact ENNReal.rpow_le_rpow h (by norm_num)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]

lemma distM2_comm (P : Measure Ω) (T : ℝ) (U V : ℝ → Ω → E) :
    distM2 P T U V = distM2 P T V U := by
  unfold distM2
  simp_rw [enorm_sub_rev]

lemma distL2_comm (P : Measure Ω) (U V : Ω → E) : distL2 P U V = distL2 P V U := by
  unfold distL2
  simp_rw [enorm_sub_rev]

/-- Two processes at distance zero agree `P ⊗ dt`-almost everywhere. -/
lemma ae_eq_of_distM2_eq_zero {P : Measure Ω} {T : ℝ} {U V : ℝ → Ω → E}
    (hm : AEMeasurable (fun p : Ω × ℝ => ‖U p.2 p.1 - V p.2 p.1‖ₑ ^ 2)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))))
    (h : distM2 P T U V = 0) :
    ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), U p.2 p.1 = V p.2 p.1 := by
  have h1 := (lintegral_eq_zero_iff' hm).1 h
  filter_upwards [h1] with p hp
  have : ‖U p.2 p.1 - V p.2 p.1‖ₑ = 0 := by
    simpa using hp
  exact sub_eq_zero.1 (enorm_eq_zero.1 this)

/-- Two random variables at distance zero agree almost surely. -/
lemma ae_eq_of_distL2_eq_zero {P : Measure Ω} {U V : Ω → E}
    (hm : AEMeasurable (fun ω => ‖U ω - V ω‖ₑ ^ 2) P) (h : distL2 P U V = 0) : U =ᵐ[P] V := by
  have h1 := (lintegral_eq_zero_iff' hm).1 h
  filter_upwards [h1] with ω hω
  have : ‖U ω - V ω‖ₑ = 0 := by
    simpa using hω
  exact sub_eq_zero.1 (enorm_eq_zero.1 this)

end Helpers

section Step

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ} {ξ₀ : Ω → Vec n}

/-- The stability inequality of `cont_stability` at `λ₀` for two solutions from `ξ₀`. -/
def StabAt (S : Bridges.BrownianSettingOn P T d) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ lam C : ℝ)
    (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d) : Prop :=
  ∀ (src src' : ContSources Ω n m d),
    src.Admissible P S.filtration T → src'.Admissible P S.filtration T →
  ∀ (X X' : ℝ → Ω → Vec n) (Y Y' : ℝ → Ω → Vec m) (Z Z' : ℝ → Ω → Mat m d),
    PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z →
    PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src' X' Y' Z' →
  ∀ t ∈ Set.Icc 0 T,
    ∫ ω, ‖X t ω - X' t ω‖ ^ 2 ∂P + ∫ ω, ‖Y t ω - Y' t ω‖ ^ 2 ∂P
      + ∫ ω, ∫ s in Set.Icc 0 T, ‖Z s ω - Z' s ω‖ ^ 2 ∂volume ∂P
    ≤ C * (∫ ω, ‖ξ₀ ω - ξ₀ ω‖ ^ 2 ∂P
      + ∫ ω, ∫ s in Set.Icc 0 T, (‖src.φ s ω - src'.φ s ω‖ ^ 2 + ‖src.ψ s ω - src'.ψ s ω‖ ^ 2
        + ‖src.γ s ω - src'.γ s ω‖ ^ 2) ∂volume ∂P
      + ∫ ω, ‖src.η ω - src'.η ω‖ ^ 2 ∂P)

/-- The squared distance of two inputs `(x, y, z, ξ)`. -/
def distIn (P : Measure Ω) (T : ℝ) (x x' : ℝ → Ω → Vec n) (y y' : ℝ → Ω → Vec m)
    (z z' : ℝ → Ω → Mat m d) (ξ ξ' : Ω → Vec n) : ℝ≥0∞ :=
  distM2 P T x x' + distM2 P T y y' + distM2 P T z z' + distL2 P ξ ξ'

/-- **The contraction of the continuation step.** Two solutions at `λ₀` for the sources
shifted by `δ` along two inputs are, as inputs, at a distance at most a quarter of the distance
of the inputs, when `(T + 2) C · 2 δ² · 4 M ≤ 1/4`. -/
theorem step_le (hT : 0 < T) (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (hξ₀ : MemL2At P (S.filtration 0) ξ₀) (hAd : gen.IsAdapted S.filtration T)
    (hσm : gen.SigmaMeasurableW2 T) (hbm : gen.DriftMeasurableW2 T)
    (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    {C lam₀ δ : ℝ} (hC : 0 ≤ C)
    (hq : (T + 2) * C * (2 * δ ^ 2) * (4 * contM G d β₁ β₂ L) ≤ 1 / 4)
    (hstab : StabAt S G β₁ β₂ lam₀ C ξ₀ gen)
    {src s₁ s₂ : ContSources Ω n m d} {x x' X X' : ℝ → Ω → Vec n}
    {y y' Y Y' : ℝ → Ω → Vec m} {z z' Z Z' : ℝ → Ω → Mat m d} {ξ ξ' : Ω → Vec n}
    (hx : InM2 P S.filtration T x) (hy : InM2 P S.filtration T y)
    (hz : InM2 P S.filtration T z) (hξ : MemLp ξ 2 P)
    (hx' : InM2 P S.filtration T x') (hy' : InM2 P S.filtration T y')
    (hz' : InM2 P S.filtration T z') (hξ' : MemLp ξ' 2 P)
    (hs₁ : s₁.Admissible P S.filtration T) (hs₂ : s₂.Admissible P S.filtration T)
    (h₁ : IsShift P T gen G β₁ β₂ δ src s₁ x y z ξ)
    (h₂ : IsShift P T gen G β₁ β₂ δ src s₂ x' y' z' ξ')
    (hO : PaperSolutionLambda S G β₁ β₂ lam₀ ξ₀ gen s₁ X Y Z)
    (hO' : PaperSolutionLambda S G β₁ β₂ lam₀ ξ₀ gen s₂ X' Y' Z') :
    distIn P T X X' Y Y' Z Z' (X T) (X' T)
      ≤ ENNReal.ofReal (1 / 4) * distIn P T x x' y y' z z' ξ ξ' := by
  have hL := hH.lipschitz.nonneg
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  have hlg : ∀ᵐ ω ∂P, IsLipschitzW2 L (gen.g ω) := hH.lipschitz.ae.mono fun ω hω => hω.2
  obtain ⟨Mx, Ny, hXp, hYp, -⟩ := interp_processes hT hH hξ₀ hAd hσm hbm hfm hb0 hs₁ hs₂ hO hO'
  have hO₀ : PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam₀ s₁) X Y Z := hO
  have hO₀' : PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam₀ s₂) X' Y' Z' := hO'
  have hK : ∀ t ∈ Set.Icc 0 T, distL2 P (X t) (X' t) + distL2 P (Y t) (Y' t)
      + distM2 P T Z Z' ≤ ENNReal.ofReal C * distSrc P T s₁ s₂ := fun t ht =>
    enn_of_real_stability hC hs₁ hs₂ hO₀.Z_mem hO₀'.Z_mem (memLp_of_isL2ItoProcessOn hXp ht)
      (memLp_of_isL2ItoProcessOn hYp ht) (hstab s₁ s₂ hs₁ hs₂ X X' Y Y' Z Z' hO hO' t ht)
  have hout := out_bound hT.le hO₀.X_mem hO₀'.X_mem hO₀.Y_mem hO₀'.Y_mem hK
  have hsrc := distSrc_shift_le hL hlb hlσ hlf hlg hH.measurable.g h₁ h₂ hx hy hz hx' hy' hz'
    hξ hξ'
  set M := contM G d β₁ β₂ L
  have hM := contM_nonneg G d β₁ β₂ L
  unfold distIn
  calc _ ≤ (ENNReal.ofReal T + 2) * (ENNReal.ofReal C * distSrc P T s₁ s₂) := hout
    _ ≤ (ENNReal.ofReal T + 2) * (ENNReal.ofReal C * (ENNReal.ofReal (2 * δ ^ 2)
          * (4 * ENNReal.ofReal M
            * (distM2 P T x x' + distM2 P T y y' + distM2 P T z z' + distL2 P ξ ξ')))) := by
        gcongr
    _ = ENNReal.ofReal ((T + 2) * C * (2 * δ ^ 2) * (4 * M))
          * (distM2 P T x x' + distM2 P T y y' + distM2 P T z z' + distL2 P ξ ξ') := by
        have e : ENNReal.ofReal ((T + 2) * C * (2 * δ ^ 2) * (4 * M))
            = (ENNReal.ofReal T + 2) * ENNReal.ofReal C * ENNReal.ofReal (2 * δ ^ 2)
              * (4 * ENNReal.ofReal M) := by
          rw [ENNReal.ofReal_mul (show 0 ≤ (T + 2) * C * (2 * δ ^ 2) by positivity),
            ENNReal.ofReal_mul (show 0 ≤ (T + 2) * C by positivity),
            ENNReal.ofReal_mul (show 0 ≤ T + 2 by positivity),
            ENNReal.ofReal_add hT.le zero_le_two,
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_ofNat]
        rw [e]
        ring
    _ ≤ _ := by gcongr

end Step

section FixedPoint

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {n m d : ℕ} {S : Bridges.BrownianSettingOn P T d} {gen : Generator Ω n m d}
  {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ L : ℝ} {ξ₀ : Ω → Vec n}

lemma PaperSolutionLambda.ae {lam : ℝ} {src : ContSources Ω n m d} {X : ℝ → Ω → Vec n}
    {Y : ℝ → Ω → Vec m} {Z : ℝ → Ω → Mat m d}
    (h : PaperSolutionLambda S G β₁ β₂ lam ξ₀ gen src X Y Z) :
    PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam src) X Y Z := h

/-- The squared distance of two processes in `ℳ²` is finite. -/
lemma distM2_ne_top {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {U V : ℝ → Ω → E} (hU : InM2 P S.filtration T U)
    (hV : InM2 P S.filtration T V) : distM2 P T U V ≠ ⊤ := by
  unfold distM2
  rw [ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq]
  exact (ENNReal.pow_lt_top (hU.memLp_prod.sub hV.memLp_prod).2).ne

/-- The squared distance of two square-integrable random variables is finite. -/
lemma distL2_ne_top {E : Type*} [NormedAddCommGroup E] {U V : Ω → E} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) : distL2 P U V ≠ ⊤ := by
  unfold distL2
  rw [ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq]
  exact (ENNReal.pow_lt_top (hU.sub hV).2).ne

/-- The quasi-triangle inequality for the distance of inputs. -/
lemma distIn_triangle {x₁ x₂ x₃ : ℝ → Ω → Vec n} {y₁ y₂ y₃ : ℝ → Ω → Vec m}
    {z₁ z₂ z₃ : ℝ → Ω → Mat m d} {ξ₁ ξ₂ ξ₃ : Ω → Vec n}
    (hx₁ : InM2 P S.filtration T x₁) (hx₂ : InM2 P S.filtration T x₂)
    (hy₁ : InM2 P S.filtration T y₁) (hy₂ : InM2 P S.filtration T y₂)
    (hz₁ : InM2 P S.filtration T z₁) (hz₂ : InM2 P S.filtration T z₂)
    (hξ₁ : MemLp ξ₁ 2 P) (hξ₂ : MemLp ξ₂ 2 P) :
    distIn P T x₁ x₃ y₁ y₃ z₁ z₃ ξ₁ ξ₃
      ≤ 2 * (distIn P T x₁ x₂ y₁ y₂ z₁ z₂ ξ₁ ξ₂ + distIn P T x₂ x₃ y₂ y₃ z₂ z₃ ξ₂ ξ₃) := by
  have h1 := lintegral_sub_sq_le (W := fun p : Ω × ℝ => x₃ p.2 p.1)
    (aemeasurable_sub_sq hx₁ hx₂)
  have h2 := lintegral_sub_sq_le (W := fun p : Ω × ℝ => y₃ p.2 p.1)
    (aemeasurable_sub_sq hy₁ hy₂)
  have h3 := lintegral_sub_sq_le (W := fun p : Ω × ℝ => z₃ p.2 p.1)
    (aemeasurable_sub_sq hz₁ hz₂)
  have h4 := lintegral_sub_sq_le (W := ξ₃) (((hξ₁.sub hξ₂).1.enorm.pow_const 2 :
    AEMeasurable (fun ω => ‖ξ₁ ω - ξ₂ ω‖ₑ ^ 2) P))
  unfold distIn distM2 distL2
  calc _ ≤ 2 * (∫⁻ p, ‖x₁ p.2 p.1 - x₂ p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T)))
        + ∫⁻ p, ‖x₂ p.2 p.1 - x₃ p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T))))
      + 2 * (∫⁻ p, ‖y₁ p.2 p.1 - y₂ p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T)))
        + ∫⁻ p, ‖y₂ p.2 p.1 - y₃ p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T))))
      + 2 * (∫⁻ p, ‖z₁ p.2 p.1 - z₂ p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T)))
        + ∫⁻ p, ‖z₂ p.2 p.1 - z₃ p.2 p.1‖ₑ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T))))
      + 2 * (∫⁻ ω, ‖ξ₁ ω - ξ₂ ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖ξ₂ ω - ξ₃ ω‖ₑ ^ 2 ∂P) :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

/-- The `L²` distance along a sequence tends to zero when its square does. -/
lemma tendsto_sq_of_tendsto {ι : Type*} {l : Filter ι} {e : ι → ℝ≥0∞}
    (h : Tendsto e l (𝓝 0)) : Tendsto (fun i => e i ^ 2) l (𝓝 0) := by
  have := ((ENNReal.continuous_pow 2).tendsto 0).comp h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact this

set_option maxHeartbeats 1000000 in
-- the proof builds the Picard sequence and its limit in one context
/-- **The Picard iteration of the continuation step.** Under the hypotheses of `cont_step`, if
the interpolated system at `λ₀` is solvable from `ξ₀` for every admissible source and
`(T + 2) C · 2 δ² · 4 M ≤ 1/4`, with `C` a constant of the stability estimate at `λ₀`, then the
interpolated system at `λ₀ + δ` is solvable from `ξ₀` for every admissible source. -/
theorem exists_solution_shift (hT : 0 < T) (hH : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L)
    (hξ₀ : MemL2At P (S.filtration 0) ξ₀) (hAd : gen.IsAdapted S.filtration T)
    (hσm : gen.SigmaMeasurableW2 T) (hbm : gen.DriftMeasurableW2 T)
    (hfm : gen.DriverMeasurableW2 T)
    (hb0 : InM2 P S.filtration T (fun t ω => gen.b ω t 0 (Measure.dirac 0)))
    (hσ0 : InM2 P S.filtration T (fun t ω => gen.σ ω t 0 (Measure.dirac 0)))
    (hf0 : InM2 P S.filtration T (fun t ω => gen.f ω t 0 (Measure.dirac 0)))
    {C lam₀ δ : ℝ} (hC : 0 ≤ C)
    (hq : (T + 2) * C * (2 * δ ^ 2) * (4 * contM G d β₁ β₂ L) ≤ 1 / 4)
    (hstab : StabAt S G β₁ β₂ lam₀ C ξ₀ gen)
    (hsolv : ∀ src' : ContSources Ω n m d, src'.Admissible P S.filtration T →
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
        PaperSolutionLambda S G β₁ β₂ lam₀ ξ₀ gen src' X Y Z)
    {src : ContSources Ω n m d} (hsrc : src.Admissible P S.filtration T) :
    ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
      PaperSolutionLambda S G β₁ β₂ (lam₀ + δ) ξ₀ gen src X Y Z := by
  have hTI : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hH0 : AssumptionH1 P S.filtration T 0 gen G α β₁ β₂ L :=
    ⟨hH.measurable, hH.monotone, hH.lipschitz, ⟨memL2At_zero, hH.integrable.coeff⟩⟩
  have hlb : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.b ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).1
  have hlσ : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.σ ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.1
  have hlf : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, IsLipschitzW2 L (gen.f ω t) :=
    hH.lipschitz.ae.mono fun ω hω t ht => (hω.1 t ht).2.2
  set μ := P.prod (volume.restrict (Set.Icc (0 : ℝ) T)) with hμ
  -- the inputs
  let Good : Type := {I : (ℝ → Ω → Vec n) × (ℝ → Ω → Vec m) × (ℝ → Ω → Mat m d) × (Ω → Vec n) //
    InM2 P S.filtration T I.1 ∧ InM2 P S.filtration T I.2.1 ∧ InM2 P S.filtration T I.2.2.1 ∧
      MemL2At P (S.filtration T) I.2.2.2}
  have hnext : ∀ I : Good, ∃ s' : ContSources Ω n m d, s'.Admissible P S.filtration T ∧
      IsShift P T gen G β₁ β₂ δ src s' I.1.1 I.1.2.1 I.1.2.2.1 I.1.2.2.2 ∧
      ∃ (X : ℝ → Ω → Vec n) (Y : ℝ → Ω → Vec m) (Z : ℝ → Ω → Mat m d),
        PaperSolutionLambda S G β₁ β₂ lam₀ ξ₀ gen s' X Y Z := by
    intro I
    obtain ⟨s', hs', h1, h2, h3, h4⟩ := exists_shifted_sources hH0 hAd hσm hbm hfm hb0 hσ0 hf0
      hsrc δ I.2.1 I.2.2.1 I.2.2.2.1 I.2.2.2.2
    exact ⟨s', hs', ⟨h1, h2, h3, h4⟩, hsolv s' hs'⟩
  choose sf hsf hshf Xf Yf Zf hsolf using hnext
  have hXT : ∀ I, MemL2At P (S.filtration T) (Xf I T) := fun I => by
    obtain ⟨-, -, -, -, -, -, -, hX, -⟩ := interp_processes hT hH hξ₀ hAd hσm hbm hfm hb0
      (hsf I) (hsf I) (hsolf I) (hsolf I)
    exact ⟨(hsolf I).X_mem.adapted T hTI, hX⟩
  let next : Good → Good := fun I => ⟨(Xf I, Yf I, Zf I, Xf I T),
    (hsolf I).X_mem, (hsolf I).Y_mem, (hsolf I).Z_mem, hXT I⟩
  let I₀ : Good := ⟨(fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0),
    Bridges.inM2_const 0, Bridges.inM2_const 0, Bridges.inM2_const 0, memL2At_zero⟩
  obtain ⟨seq, hseq⟩ : ∃ seq : ℕ → Good, ∀ k, seq (k + 1) = next (seq k) :=
    ⟨fun k => Nat.rec I₀ (fun _ I => next I) k, fun k => rfl⟩
  let D : Good → Good → ℝ≥0∞ := fun I J =>
    distIn P T I.1.1 J.1.1 I.1.2.1 J.1.2.1 I.1.2.2.1 J.1.2.2.1 I.1.2.2.2 J.1.2.2.2
  have hcon : ∀ I J : Good, D (next I) (next J) ≤ ENNReal.ofReal (1 / 4) * D I J := fun I J =>
    step_le hT hH hξ₀ hAd hσm hbm hfm hb0 hC hq hstab I.2.1 I.2.2.1 I.2.2.2.1 I.2.2.2.2.2
      J.2.1 J.2.2.1 J.2.2.2.1 J.2.2.2.2.2 (hsf I) (hsf J) (hshf I) (hshf J) (hsolf I) (hsolf J)
  have hgeo : ∀ k, D (seq k) (seq (k + 1)) ≤ D (seq 0) (seq 1) * ENNReal.ofReal (1 / 4) ^ k :=
    le_geometric (u := fun k => D (seq k) (seq (k + 1))) fun k => by
      simp only [hseq]
      exact hcon _ _
  have hD0 : D (seq 0) (seq 1) ≠ ⊤ := by
    simp only [D, distIn]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨distM2_ne_top (seq 0).2.1 (seq 1).2.1, distM2_ne_top (seq 0).2.2.1 (seq 1).2.2.1⟩,
      distM2_ne_top (seq 0).2.2.2.1 (seq 1).2.2.2.1⟩,
      distL2_ne_top (seq 0).2.2.2.2.2 (seq 1).2.2.2.2.2⟩
  set q : ℝ≥0∞ := ENNReal.ofReal (1 / 4) with hqdef
  have hr : q ^ (1 / 2 : ℝ) < 1 :=
    ENNReal.rpow_lt_one (by rw [hqdef]; exact ENNReal.ofReal_lt_one.2 (by norm_num))
      (by norm_num)
  have hC0 : D (seq 0) (seq 1) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD0
  -- the four components converge
  have hcomp : ∀ k, distM2 P T (seq k).1.1 (seq (k + 1)).1.1 ≤ D (seq k) (seq (k + 1)) ∧
      distM2 P T (seq k).1.2.1 (seq (k + 1)).1.2.1 ≤ D (seq k) (seq (k + 1)) ∧
      distM2 P T (seq k).1.2.2.1 (seq (k + 1)).1.2.2.1 ≤ D (seq k) (seq (k + 1)) ∧
      distL2 P (seq k).1.2.2.2 (seq (k + 1)).1.2.2.2 ≤ D (seq k) (seq (k + 1)) := fun k => by
    simp only [D, distIn]
    refine ⟨le_self_add.trans (le_self_add.trans le_self_add),
      (le_add_self.trans le_self_add).trans le_self_add, le_add_self.trans le_self_add,
      le_add_self⟩
  have hsq : ∀ {E : Type} [NormedAddCommGroup E] {α' : Type} [MeasurableSpace α']
      {ν : Measure α'} {f g : α' → E} {B : ℝ≥0∞},
      ∫⁻ a, ‖f a - g a‖ₑ ^ 2 ∂ν ≤ B → eLpNorm (f - g) 2 ν ^ 2 ≤ B := fun h => by
    rw [← ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq]
    exact h
  obtain ⟨gx, hgx, hlx⟩ := exists_memLp_limit (μ := μ)
    (f := fun k (p : Ω × ℝ) => (seq k).1.1 p.2 p.1) (fun k => (seq k).2.1.memLp_prod) hC0 hr
    fun k => le_sqrt_geometric (hsq (((hcomp k).1).trans (hgeo k)))
  obtain ⟨gy, hgy, hly⟩ := exists_memLp_limit (μ := μ)
    (f := fun k (p : Ω × ℝ) => (seq k).1.2.1 p.2 p.1) (fun k => (seq k).2.2.1.memLp_prod) hC0 hr
    fun k => le_sqrt_geometric (hsq (((hcomp k).2.1).trans (hgeo k)))
  obtain ⟨gz, hgz, hlz⟩ := exists_memLp_limit (μ := μ)
    (f := fun k (p : Ω × ℝ) => (seq k).1.2.2.1 p.2 p.1) (fun k => (seq k).2.2.2.1.memLp_prod)
    hC0 hr fun k => le_sqrt_geometric (hsq (((hcomp k).2.2.1).trans (hgeo k)))
  obtain ⟨gξ, hgξ, hlξ⟩ := exists_memLp_limit (μ := P)
    (f := fun k => (seq k).1.2.2.2) (fun k => (seq k).2.2.2.2.2) hC0 hr
    fun k => le_sqrt_geometric (hsq (((hcomp k).2.2.2).trans (hgeo k)))
  obtain ⟨Ux, hUx, hUxe⟩ := exists_inM2_of_tendsto S (fun k => (seq k).2.1) hgx hlx
  obtain ⟨Uy, hUy, hUye⟩ := exists_inM2_of_tendsto S (fun k => (seq k).2.2.1) hgy hly
  obtain ⟨Uz, hUz, hUze⟩ := exists_inM2_of_tendsto S (fun k => (seq k).2.2.2.1) hgz hlz
  obtain ⟨Uξ, hUξ, hUξe⟩ := exists_memL2At_of_tendsto (S.filtration.le T)
    (fun k => (seq k).2.2.2.2.1) hgξ hlξ
  let Ilim : Good := ⟨(Ux, Uy, Uz, Uξ), hUx, hUy, hUz, hUξ⟩
  have hlim : Tendsto (fun k => D (seq k) Ilim) atTop (𝓝 0) := by
    have e1 : ∀ k, distM2 P T (seq k).1.1 Ux = eLpNorm ((fun p : Ω × ℝ => (seq k).1.1 p.2 p.1)
        - gx) 2 μ ^ 2 := fun k => by
      rw [← ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq, distM2]
      refine lintegral_congr_ae ?_
      filter_upwards [hUxe] with p hp
      rw [hp]
      rfl
    have e2 : ∀ k, distM2 P T (seq k).1.2.1 Uy = eLpNorm ((fun p : Ω × ℝ =>
        (seq k).1.2.1 p.2 p.1) - gy) 2 μ ^ 2 := fun k => by
      rw [← ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq, distM2]
      refine lintegral_congr_ae ?_
      filter_upwards [hUye] with p hp
      rw [hp]
      rfl
    have e3 : ∀ k, distM2 P T (seq k).1.2.2.1 Uz = eLpNorm ((fun p : Ω × ℝ =>
        (seq k).1.2.2.1 p.2 p.1) - gz) 2 μ ^ 2 := fun k => by
      rw [← ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq, distM2]
      refine lintegral_congr_ae ?_
      filter_upwards [hUze] with p hp
      rw [hp]
      rfl
    have e4 : ∀ k, distL2 P (seq k).1.2.2.2 Uξ
        = eLpNorm ((seq k).1.2.2.2 - gξ) 2 P ^ 2 := fun k => by
      rw [← ProgressiveVersion.lintegral_sq_eq_eLpNorm_sq, distL2]
      refine lintegral_congr_ae ?_
      filter_upwards [hUξe] with ω hω
      rw [hω]
      rfl
    have h := (((tendsto_sq_of_tendsto hlx).add (tendsto_sq_of_tendsto hly)).add
      (tendsto_sq_of_tendsto hlz)).add (tendsto_sq_of_tendsto hlξ)
    simp only [add_zero] at h
    refine h.congr fun k => ?_
    simp only [D, distIn, Ilim, e1, e2, e3, e4]
  -- the solution for the limit input is at distance zero from it
  have hzero : D (next Ilim) Ilim = 0 := by
    have hle : ∀ k, D (next Ilim) Ilim ≤ 2 * (q * D Ilim (seq k) + D (seq (k + 1)) Ilim) :=
      fun k => by
        have h1 := distIn_triangle (S := S) (x₃ := Ux) (y₃ := Uy) (z₃ := Uz) (ξ₃ := Uξ)
          (next Ilim).2.1 (seq (k + 1)).2.1 (next Ilim).2.2.1 (seq (k + 1)).2.2.1
          (next Ilim).2.2.2.1 (seq (k + 1)).2.2.2.1 (next Ilim).2.2.2.2.2
          (seq (k + 1)).2.2.2.2.2
        have hc := hcon Ilim (seq k)
        rw [← hseq k] at hc
        exact h1.trans (mul_le_mul' le_rfl (add_le_add hc le_rfl))
    have hsymm : ∀ k, D Ilim (seq k) = D (seq k) Ilim := fun k => by
      dsimp only [D, distIn, Ilim]
      rw [distM2_comm P T Ux, distM2_comm P T Uy, distM2_comm P T Uz, distL2_comm P Uξ]
    have hlim2 : Tendsto (fun k => 2 * (q * D Ilim (seq k) + D (seq (k + 1)) Ilim)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun k => q * D Ilim (seq k)) atTop (𝓝 (q * 0)) := by
        simp_rw [hsymm]
        exact ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
      have h2 : Tendsto (fun k => D (seq (k + 1)) Ilim) atTop (𝓝 0) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have h3 := ENNReal.Tendsto.const_mul (h1.add h2) (a := 2) (Or.inr ENNReal.ofNat_ne_top)
      simpa using h3
    exact le_antisymm (ge_of_tendsto' hlim2 hle) bot_le
  set X := Xf Ilim with hXdef
  set Y := Yf Ilim with hYdef
  set Z := Zf Ilim with hZdef
  set sL := sf Ilim with hsdef
  have hsol : PaperSolutionAE S ξ₀ (gen.interp G β₁ β₂ lam₀ sL) X Y Z := hsolf Ilim
  have hsh : IsShift P T gen G β₁ β₂ δ src sL Ux Uy Uz Uξ := hshf Ilim
  have hz4 := hzero
  simp only [D, distIn, next, Ilim] at hz4
  rw [add_eq_zero, add_eq_zero, add_eq_zero] at hz4
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz4
  have hXe := ae_eq_of_distM2_eq_zero (aemeasurable_sub_sq hsol.X_mem hUx) h1
  have hYe := ae_eq_of_distM2_eq_zero (aemeasurable_sub_sq hsol.Y_mem hUy) h2
  have hZe := ae_eq_of_distM2_eq_zero (aemeasurable_sub_sq hsol.Z_mem hUz) h3
  have hTe := ae_eq_of_distL2_eq_zero (((hXT Ilim).2.sub hUξ.2).1.enorm.pow_const 2) h4
  have hΘ : ∀ᵐ p ∂μ, ItoStep.tripleExt T Ux Uy Uz p = ItoStep.tripleExt T X Y Z p := by
    filter_upwards [ae_tripleProcess_eq_tripleExt (P := P) (T := T) Ux Uy Uz,
      ae_tripleProcess_eq_tripleExt (P := P) (T := T) X Y Z, hXe, hYe, hZe]
      with p e1 e2 e3 e4 e5
    rw [← e1, ← e2]
    simp only [tripleProcess, e3, e4, e5]
  have hbe := ae_alongSol_sub_eq_zero hlb hUx hUy hUz hsol.X_mem hsol.Y_mem hsol.Z_mem hΘ
  have hσe := ae_alongSol_sub_eq_zero hlσ hUx hUy hUz hsol.X_mem hsol.Y_mem hsol.Z_mem hΘ
  have hfe := ae_alongSol_sub_eq_zero hlf hUx hUy hUz hsol.X_mem hsol.Y_mem hsol.Z_mem hΘ
  have hφ' : ∀ᵐ p ∂μ, sL.φ p.2 p.1 = src.φ p.2 p.1 + δ • (alongSol P gen.b X Y Z p.2 p.1
      + β₁ • Matrix.toEuclideanLin G.transpose (Y p.2 p.1)) := by
    filter_upwards [hsh.φ, hbe, hYe] with p e1 e2 e3
    rw [e1, e2, e3]
  have hψ' : ∀ᵐ p ∂μ, sL.ψ p.2 p.1 = src.ψ p.2 p.1 + δ • (alongSol P gen.σ X Y Z p.2 p.1
      + β₁ • Mat.leftMul G.transpose (Z p.2 p.1)) := by
    filter_upwards [hsh.ψ, hσe, hZe] with p e1 e2 e3
    rw [e1, e2, e3]
  have hγ' : ∀ᵐ p ∂μ, sL.γ p.2 p.1 = src.γ p.2 p.1 + δ • (alongSol P gen.f X Y Z p.2 p.1
      - β₂ • Matrix.toEuclideanLin G (X p.2 p.1)) := by
    filter_upwards [hsh.γ, hfe, hXe] with p e1 e2 e3
    rw [e1, e2, e3]
  have hlaw : law P (X T) = law P Uξ := Measure.map_congr hTe
  refine ⟨X, Y, Z, PaperSolutionAE.of_alongSol_ae hsol ?_ ?_ ?_ ?_⟩
  · exact (Measure.ae_ae_of_ae_prod hφ').mono fun ω hω => hω.mono fun s hs =>
      interp_shift_b gen G β₁ β₂ lam₀ δ src sL hs
  · exact (Measure.ae_ae_of_ae_prod hψ').mono fun ω hω => hω.mono fun s hs =>
      interp_shift_σ gen G β₁ β₂ lam₀ δ src sL hs
  · exact (Measure.ae_ae_of_ae_prod hγ').mono fun ω hω => hω.mono fun s hs =>
      interp_shift_f gen G β₁ β₂ lam₀ δ src sL hs
  · filter_upwards [hTe] with ω hω
    have hω' : X T ω = Uξ ω := hω
    exact interp_shift_g gen G β₁ β₂ lam₀ δ src sL (by rw [hsh.η, hω', hlaw])

end FixedPoint

/-- **The continuation step in continuous time** (the analogue for (1.1) of Proposition 2.4 of
arXiv v3, Proposition 2.7 of the journal version), with
`c₀ = 1 / (4 (T + 2) (C + 1) 8 (M + 1))`, `C` the constant of `cont_stability` and `M` that of
`contM`. -/
theorem cont_step : PaperSpec.cont_step := by
  intro n m d hn hm hd T hT G α β₁ β₂ L
  obtain ⟨C, hC, hst⟩ := cont_stability n m d hn hm hd T hT G α β₁ β₂ L
  set M := contM G d β₁ β₂ L with hMdef
  have hM := contM_nonneg G d β₁ β₂ L
  set A : ℝ := (T + 2) * (C + 1) * 8 * (M + 1) with hA
  have hA1 : 1 ≤ A := by
    have p1 : 1 ≤ (T + 2) * (C + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have p2 : 1 ≤ (T + 2) * (C + 1) * 8 := one_le_mul_of_one_le_of_one_le p1 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le p2 (by linarith)
  refine ⟨1 / (4 * A), by positivity, ?_⟩
  intro Ω _ P _ S gen hH hAd hσm hbm hfm hb0 hσ0 hf0 lam₀ hlam₀ hsolv lam hlam hlam1 ξ₀ src
    hξ₀ hsrc
  set δ := lam - lam₀ with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 hlam.1
  have hδ1 : δ ≤ 1 / (4 * A) := by linarith [hlam.2]
  have hq : (T + 2) * C * (2 * δ ^ 2) * (4 * M) ≤ 1 / 4 := by
    have e1 : (T + 2) * C * (2 * δ ^ 2) * (4 * M) = ((T + 2) * C * 8 * M) * δ ^ 2 := by ring
    have e2 : (T + 2) * C * 8 * M ≤ A := by
      have : A - (T + 2) * C * 8 * M = 8 * (T + 2) * (C + M + 1) := by rw [hA]; ring
      have h0 : 0 ≤ 8 * (T + 2) * (C + M + 1) := by positivity
      linarith
    have e3 : δ ^ 2 ≤ (1 / (4 * A)) ^ 2 := pow_le_pow_left₀ hδ0 hδ1 2
    have hA0 : 0 < A := by linarith
    have e4 : A * (1 / (4 * A)) ^ 2 = 1 / (16 * A) := by
      field_simp
      ring
    have e5 : 1 / (16 * A) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (T + 2) * C * (2 * δ ^ 2) * (4 * M) = ((T + 2) * C * 8 * M) * δ ^ 2 := e1
      _ ≤ A * δ ^ 2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
      _ ≤ A * (1 / (4 * A)) ^ 2 := mul_le_mul_of_nonneg_left e3 hA0.le
      _ = 1 / (16 * A) := e4
      _ ≤ 1 / 4 := e5
  have hH' : AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L :=
    ⟨hH.measurable, hH.monotone, hH.lipschitz, ⟨hξ₀, hH.integrable.coeff⟩⟩
  have hstab : StabAt S G β₁ β₂ lam₀ C ξ₀ gen :=
    fun s s' hs hs' X X' Y Y' Z Z' h h' t ht => hst Ω P S ξ₀ ξ₀ gen hH' hξ₀ hAd hσm hbm hfm
      hb0 lam₀ ⟨hlam₀.1, hlam₀.2.le⟩ s s' hs hs' X X' Y Y' Z Z' h h' t ht
  have e : lam = lam₀ + δ := by rw [hδ]; ring
  rw [e]
  exact exists_solution_shift hT hH' hξ₀ hAd hσm hbm hfm hb0 hσ0 hf0 hC hq hstab
    (fun s' hs' => hsolv ξ₀ s' hξ₀ hs') hsrc


end ContStep

end Acceptance

end MVFBSDE
