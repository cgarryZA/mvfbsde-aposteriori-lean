/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.Hybrid
import MVFBSDEContinuous.Examples5.LQGeneralODE
import MVFBSDEContinuous.Examples5.CuckerSmale
import MVFBSDEContinuous.Examples5.GridError
import MVFBSDEContinuous.Setting
import MVFBSDEContinuous.Error
import MVFBSDEContinuous.DeepBSDE
import MVFBSDE.IntroEstimator

/-!
# Statements of Section 5

The formal claims of Section 5 of the paper (arXiv v3, lines 3253–4060) about its two examples,
each a closed proposition written from the printed text: for the linear MV-FBSDE (5.1), that it
satisfies (H.1) and (H.2), the explicit decoupling field, mean and control of its solution, the
expression of the true error through `X^MS`, the coincidence of the Euler and Milstein schemes,
the form of the estimator (1.2) for the hybrid scheme, and the parameter values; for the
Cucker–Smale MV-FBSDE (5.8), that for `β = 0` it satisfies (H.1) and (H.2), the form of the
estimator for the deep BSDE output, and, for `β = 0`, the solution formulas and the reduction.

Every statement is posed in a Brownian setting `S` (`W` one-dimensional for (5.1),
`n`-dimensional for (5.8)) and quantifies over the probability space. Where the paper speaks of
the solution of an equation, the statement holds for every solution (`SolvesMVFBSDE`). The
parameters carry the conditions the paper prints: `x_0, T, c_α, σ, c_x, h̄ > 0` for (5.1)
(line 3281; `c_g` is not among them) and `T > 0`, `n ∈ ℕ`, `γ > 0` for (5.8) (lines 3863–3864);
the initial values of (5.8) are square integrable and `𝓕_0`-measurable.

Two printed claims are false (`audit/FINDINGS.md`, items 4 and 5): (5.1) satisfies (H.1) with
the printed constants only when `c_g > 0` (`lq_H1` as printed, `lq_H1_pos_cg` corrected), and
(5.8) with `β = 0` satisfies (H.2) but not (H.1) (`cs_linear_H1_H2` as printed,
`cs_linear_H2_not_H1` corrected). The rate `O(N^{-2})` of (5.5) is stated as printed
(`lq_true_error`) beside a corrected remainder `O(N^{-1} rhs^{1/2} + N^{-2})` for `c_g ≥ 0`
(`lq_true_error_relative`); `audit/FINDINGS.md` item 15 gives the evidence against the printed rate.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

/-! ### Section 5.1: the linear MV-FBSDE (5.1) -/

/-- Section 5.1 (lines 3294–3305), as printed: if `-c_x + h̄²/(4c_α) < 0`, then (5.1) satisfies
(H.1) with `G = 1`, `α = c_g`, `β₁ = 0` and `β₂ = c_x - h̄²/(4c_α)`, for some Lipschitz constant
`L`; the parameters `x_0, T, c_α, σ, c_x, h̄` are positive and `c_g` is any real number. -/
def lq_H1 : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    -cx + h ^ 2 / (4 * cα) < 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      ∃ L : ℝ, AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) 1 cg 0
        (cx - h ^ 2 / (4 * cα)) L

/-- Section 5.1 (lines 3294–3305), with `c_g > 0`: if `-c_x + h̄²/(4c_α) < 0` and `c_g > 0`, then
(5.1) satisfies (H.1) with `G = 1`, `α = c_g`, `β₁ = 0`, `β₂ = c_x - h̄²/(4c_α)` and some `L`. -/
def lq_H1_pos_cg : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 < cg →
    -cx + h ^ 2 / (4 * cα) < 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      ∃ L : ℝ, AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg) 1 cg 0
        (cx - h ^ 2 / (4 * cα)) L

/-- Section 5.1 (lines 3306–3307): (5.1) satisfies (H.2), its coefficients being constant in
time. -/
def lq_H2 : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (_ : BrownianSetting P 1),
      ∃ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T (lqGenerator Ω cα s cx h cg) ρ

/-- The affine decoupling field (5.2) of (5.1) (lines 3310–3322): every solution `(X, Y, Z)` of
(5.1) satisfies, for all `t ∈ [0, T]`, almost surely `Y_t = η_t X_t + ξ_t` with the functions
`η = lqEta` and `ξ = lqXi` of (5.2), `ξ` built from the mean `s ↦ 𝔼[Y_s]`. -/
def lq_decouple : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
        + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t

/-- The affine decoupling field (5.2) (lines 3310–3322), for `c_g ≥ 0`: `lq_decouple` with the
hypothesis `0 ≤ c_g`, under which the denominator of `η` does not vanish on `[0, T]`. -/
def lq_decouple_nonneg_cg : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
        + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t

/-- The affine decoupling field (5.2) (lines 3310–3322), where `η` has no pole: `lq_decouple`
with the hypothesis `0 < c_α r cosh(rT) + c_g sinh(rT)`, `r = √(c_x/c_α)`, which says exactly
that the denominator of `η` does not vanish on `[0, T]`. It holds for every `T > 0` exactly when
`c_g ≥ -c_α r = -√(c_α c_x)`, so in particular when `c_g ≥ 0`. -/
def lq_decouple_eta_no_pole : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    0 < cα * √(cx / cα) * Real.cosh (√(cx / cα) * T) + cg * Real.sinh (√(cx / cα) * T) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, Y t ω 0 = lqEta cα cx cg T t * X t ω 0
        + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t

/-- The mean of `Y` (lines 3323–3334): every solution of (5.1) satisfies, for all `t ∈ [0, T]`,
`𝔼[Y_t] = x_0 η̄_t exp(-(1/c_α) ∫_0^t η̄_u du)` with `η̄ = lqEtaBar` (the printed `C = C_x`
read as `c_x`). -/
def lq_mean_Y : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
        * Real.exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u)

/-- The mean of `Y` (lines 3323–3334), for `c_g ≥ 0`: `lq_mean_Y` with the hypothesis
`0 ≤ c_g`, under which the denominator of `η̄` does not vanish on `[0, T]`. -/
def lq_mean_Y_nonneg_cg : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
        * Real.exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u)

/-- The mean of `Y` (lines 3323–3334), where `η̄` has no pole: `lq_mean_Y` with the hypothesis
`0 < c_α ρ cosh(ρT) + (c_g - h̄/2) sinh(ρT)`, `ρ = √((h̄/(2c_α))² + c_x/c_α)`, which says exactly
that the denominator of `η̄` does not vanish on `[0, T]`. It holds for every `T > 0` exactly when
`c_g ≥ h̄/2 - c_α ρ = h̄/2 - √(h̄²/4 + c_α c_x)`, so in particular when `c_g ≥ 0`. -/
def lq_mean_Y_etabar_no_pole : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    0 < cα * √((h / (2 * cα)) ^ 2 + cx / cα) * Real.cosh (√((h / (2 * cα)) ^ 2 + cx / cα) * T)
      + (cg - h / 2) * Real.sinh (√((h / (2 * cα)) ^ 2 + cx / cα) * T) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
        * Real.exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u)

/-- The mean of `Y` (lines 3323–3334), with the definedness of the printed expression part of
the claim: for every solution of (5.1) and every `t ∈ [0, T]`, the denominator of `η̄_t` does not
vanish, `η̄` is integrable on `[0, t]`, and `𝔼[Y_t] = x_0 η̄_t exp(-(1/c_α) ∫_0^t η̄_u du)`. -/
def lq_mean_Y_defined : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ t ∈ Set.Icc 0 T, lqEtaBarDen cα cx h cg T t ≠ 0 ∧
        IntervalIntegrable (lqEtaBar cα cx h cg T) volume 0 t ∧
        ∫ ω, Y t ω 0 ∂P = x0 * lqEtaBar cα cx h cg T t
          * Real.exp (-(1 / cα) * ∫ u in (0 : ℝ)..t, lqEtaBar cα cx h cg T u)

/-- The control of (5.1) (lines 3335–3338): for every solution of (5.1), `Z_t = σ η_t`, for
`dt ⊗ dP`-almost every `(t, ω) ∈ [0, T] × Ω`. -/
def lq_Z : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))),
        Z p.2 p.1 = oneMat (s * lqEta cα cx cg T p.2)

/-- The control of (5.1) (lines 3335–3338), for `c_g ≥ 0`: `lq_Z` with the hypothesis
`0 ≤ c_g`. -/
def lq_Z_nonneg_cg : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))),
        Z p.2 p.1 = oneMat (s * lqEta cα cx cg T p.2)

/-- The control of (5.1) (lines 3335–3338), where `η` has no pole: `lq_Z` with the hypothesis
`0 < c_α r cosh(rT) + c_g sinh(rT)`, `r = √(c_x/c_α)`, of `lq_decouple_eta_no_pole`. -/
def lq_Z_eta_no_pole : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    0 < cα * √(cx / cα) * Real.cosh (√(cx / cα) * T) + cg * Real.sinh (√(cx / cα) * T) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))),
        Z p.2 p.1 = oneMat (s * lqEta cα cx cg T p.2)

/-- The true error (5.5) (lines 3478–3492), as printed: for a solution `(X, Y, Z)` of (5.1) and,
for each `N`, a numerical solution of the hybrid scheme on `π_N` (indicator basis with `K_N ≥ 3`
functions on `[x_min, x_max]`, weights `α^N_i, β^N_i`), the squared grid error
`max_{i ≤ N}(𝔼|X_{t_i} - X̂_i|² + 𝔼|Y_{t_i} - Ŷ_i|²) + ∑_{i<N} 𝔼|Z_{t_i} - Ẑ_i|² τ_N`, with `Z`
at the grid times given by its explicit version `Z_t = σ η_t`, equals
`max_{i ≤ N}(𝔼|X^MS_i - X̂_i|² + 𝔼|η_{t_i} X^MS_i + ξ_{t_i} - Ŷ_i|²)
+ ∑_{i<N} 𝔼|σ η_{t_i} - Ẑ_i|² τ_N` up to `O(N^{-2})`, the constant depending on the family. -/
def lq_true_error : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∀ (K : ℕ → ℕ), (∀ N, 3 ≤ K N) → ∀ (xmin xmax : ℝ) (a b : ∀ N : ℕ, Fin N → Fin (K N) → ℝ),
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (a N i)
      let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (b N i)
      let Xh := hybridX cα s x0 T N yh w
      let Yh := hybridY cα s x0 cg T N yh w
      let Zh := hybridZ cα s x0 T N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
      let XMS := lqXMS cα s x0 cx h cg T m N w
      let lhs := errGridAt P T N X Y
        (fun i _ => oneMat (s * lqEta cα cx cg T (gridTime T N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta cα cx cg T (gridTime T N i) * XMS i ω
            + lqXi cα cx h cg T m (gridTime T N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
          * ENNReal.ofReal (stepSize T N)
      lhs ≤ rhs + ENNReal.ofReal (C / (N : ℝ) ^ 2) ∧ rhs ≤ lhs + ENNReal.ofReal (C / (N : ℝ) ^ 2)

/-- The true error (5.5) (lines 3478–3492), corrected, for `c_g ≥ 0`: with the two sides `lhs`,
`rhs` of `lq_true_error`, there is a constant `C`, not depending on the numerical solution, with
`|lhs - rhs| ≤ C (N^{-1} rhs^{1/2} + N^{-2})` for every family of numerical solutions and every
`N`. The remainder is `O(N^{-2})` when `rhs` is. -/
def lq_true_error_relative : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h → 0 ≤ cg →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (X Y : ℝ → Ω → Vec 1) (Z : ℝ → Ω → Mat 1 1),
      SolvesMVFBSDE S T (lqInit x0) (lqGenerator Ω cα s cx h cg) X Y Z →
    ∃ C : ℝ, ∀ (K : ℕ → ℕ), (∀ N, 3 ≤ K N) → ∀ (xmin xmax : ℝ)
      (a b : ∀ N : ℕ, Fin N → Fin (K N) → ℝ), ∀ N : ℕ, 1 ≤ N →
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (a N i)
      let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax (K N)) (b N i)
      let Xh := hybridX cα s x0 T N yh w
      let Yh := hybridY cα s x0 cg T N yh w
      let Zh := hybridZ cα s x0 T N yh zh w
      let m : ℝ → ℝ := fun r => ∫ ω, Y r ω 0 ∂P
      let XMS := lqXMS cα s x0 cx h cg T m N w
      let lhs := errGridAt P T N X Y
        (fun i _ => oneMat (s * lqEta cα cx cg T (gridTime T N i)))
        (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω)) (fun i ω => oneMat (Zh i ω))
      let rhs := (⨆ i : Fin (N + 1), meanSq P (fun ω => XMS i ω - Xh i ω)
          + meanSq P (fun ω => lqEta cα cx cg T (gridTime T N i) * XMS i ω
            + lqXi cα cx h cg T m (gridTime T N i) - Yh i ω))
        + ∑ i : Fin N, meanSq P (fun ω => s * lqEta cα cx cg T (gridTime T N i) - Zh i ω)
          * ENNReal.ofReal (stepSize T N)
      let rem := ENNReal.ofReal C * (rhs ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (N : ℝ))
        + ENNReal.ofReal (1 / (N : ℝ) ^ 2))
      lhs ≤ rhs + rem ∧ rhs ≤ lhs + rem

/-- Section 5.1 (lines 3489–3492): for the forward equation of (5.1) with the drift
`-(1/c_α)(η_t x + ξ_t)` and the constant diffusion `σ`, one step of the Milstein scheme is one
step of the explicit Euler scheme. -/
def lq_euler_milstein : Prop :=
  ∀ cα s cx h cg T : ℝ, ∀ m : ℝ → ℝ, ∀ t x τ dw : ℝ,
    milsteinStep (lqDrift cα cx h cg T m) (fun _ _ => s) t x τ dw
      = eulerStep (lqDrift cα cx h cg T m) (fun _ _ => s) t x τ dw

/-- The estimator for the hybrid scheme (5.6) (lines 3493–3511): for the
numerical solution `(X̂^P, Ŷ^P, Ẑ^P)` of the hybrid scheme on `π_N` (indicator basis with
`K ≥ 3` functions, any weights), the estimator (1.2) equals
`max_{i<N} 𝔼|Ŷ_{i+1} - Ŷ_0 + ∑_{j=0}^{i} ((c_x X̂_j + (h̄/c_α) 𝔼[Ŷ_j]) τ_N - Ẑ_j ΔW_j)|²`. -/
def lq_error_estimate : Prop :=
  ∀ x0 T cα s cx h cg : ℝ, 0 < x0 → 0 < T → 0 < cα → 0 < s → 0 < cx → 0 < h →
    ∀ N : ℕ, 1 ≤ N → ∀ K : ℕ, 3 ≤ K → ∀ (xmin xmax : ℝ) (a b : Fin N → Fin K → ℝ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      let w : Fin (N + 1) → Ω → ℝ := fun i ω => S.gridW T N i ω 0
      let yh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (a i)
      let zh : Fin N → ℝ → ℝ := fun i => weightField (indicatorBasis xmin xmax K) (b i)
      let Xh := hybridX cα s x0 T N yh w
      let Yh := hybridY cα s x0 cg T N yh w
      let Zh := hybridZ cα s x0 T N yh zh w
      introEstimator P (fun k => gridTime T N k) (lqInit x0) (lqGenerator Ω cα s cx h cg)
          (S.gridW T N) (fun i ω => oneVec (Xh i ω)) (fun i ω => oneVec (Yh i ω))
          (fun i ω => oneMat (Zh i ω))
        = ⨆ i : Fin N, meanSq P fun ω => Yh i.succ ω - Yh 0 ω
            + ∑ j ∈ Finset.Iic i, ((cx * Xh j.castSucc ω + h / cα * ∫ ω', Yh j.castSucc ω' ∂P)
                * stepSize T N - Zh j ω * (w j.succ ω - w j.castSucc ω))

/-- The parameter values of Section 5.1 (lines 3514–3523): `x_0 = 1`, `T = 1`, `c_α = 10/3`,
`σ = 0.7`, `c_x = 2`, `h̄ = 2`, `c_g = 0.3` satisfy `-c_x + h̄²/(4c_α) < 0`, and (5.1) with these
values satisfies (H.1) (with the constants of `lq_H1`). -/
def lq_parameters : Prop :=
  -(2 : ℝ) + 2 ^ 2 / (4 * (10 / 3)) < 0 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1),
      ∃ L : ℝ, AssumptionH1 P S.filtration 1 (lqInit 1)
        (lqGenerator Ω (10 / 3) (7 / 10) 2 2 (3 / 10)) 1 (3 / 10) 0
        (2 - 2 ^ 2 / (4 * (10 / 3))) L

/-! ### Section 5.2: the Cucker–Smale MV-FBSDE (5.8) -/

/-- Section 5.2 (lines 3889–3891), as printed: for `β = 0`, (5.8) satisfies (H.1) (for some
constants) and (H.2) (for some modulus), for every `n ≥ 1`, `T > 0`, `γ > 0`, `σ ∈ ℝ^{n×n}` and
square-integrable `𝓕_0`-measurable initial values `x_0, v_0`. -/
def cs_linear_H1_H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
      (∃ (G : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (α β₁ β₂ L : ℝ),
          AssumptionH1 P S.filtration T (csInit x0 v0) (csGenerator Ω n 0 γ σ) G α β₁ β₂ L) ∧
        ∃ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T (csGenerator Ω n 0 γ σ) ρ

/-- Section 5.2 (lines 3889–3891), corrected: for `β = 0`, (5.8) satisfies (H.2), and it
satisfies (H.1) for no choice of the constants `G, α, β₁, β₂, L`. -/
def cs_linear_H2_not_H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
      (∃ ρ : ℝ≥0∞ → ℝ≥0∞, TimeRegularity P T (csGenerator Ω n 0 γ σ) ρ) ∧
        ∀ (G : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (α β₁ β₂ L : ℝ),
          ¬ AssumptionH1 P S.filtration T (csInit x0 v0) (csGenerator Ω n 0 γ σ) G α β₁ β₂ L

/-- The terminal loss (5.10) (lines 3934–3960), for `n = 1`: for the output
`Θ̂ = (X̂, V̂, Ŷ¹, Ŷ², Ẑ¹, Ẑ²)` of the deep BSDE scheme for (5.8) on `π_N` from measurable trial
functions, the estimator (1.2) equals `𝔼|Ŷ¹_N|² + 𝔼|Ŷ²_N - 2(V̂_N - 𝔼[V̂_N])|²`. -/
def cs_terminal : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin 1) (Fin 1) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P 1) (x0 v0 : Ω → Vec 1),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ N : ℕ, 1 ≤ N → ∀ c : Trial (1 + 1) (1 + 1) 1 N, c.Admissible →
      let gen := csGenerator Ω 1 β γ σ
      let Xh := deepX P T N (csInit x0 v0) gen (S.gridW T N) c
      let Yh := deepY P T N (csInit x0 v0) gen (S.gridW T N) c
      introEstimator P (fun k => gridTime T N k) (csInit x0 v0) gen (S.gridW T N) Xh Yh
          (deepZ P T N (csInit x0 v0) gen (S.gridW T N) c)
        = meanSq P (fun ω => fstHalf (Yh (Fin.last N) ω))
          + meanSq P (fun ω => sndHalf (Yh (Fin.last N) ω)
            - (2 : ℝ) • (sndHalf (Xh (Fin.last N) ω) - ∫ ω', sndHalf (Xh (Fin.last N) ω') ∂P))

/-- Section 5.2 (lines 3992–3993): for `β = 0`, every solution of (5.8) has `Y¹ = 0`, almost
surely at every `t ∈ [0, T]`, and `Z¹ = 0`, `dt ⊗ dP`-almost everywhere on `[0, T] × Ω`. -/
def cs_Y1_zero : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ (X Y : ℝ → Ω → Vec (n + n)) (Z : ℝ → Ω → Mat (n + n) n),
      SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z →
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P, fstHalf (Y t ω) = 0) ∧
        ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))),
          ∀ (i : Fin n) (k : Fin n), Z p.2 p.1 (Fin.castAdd n i, k) = 0

/-- The solution formulas (5.11) (lines 3994–4004): for `β = 0` and a solution `a` of
`a'_t - 2a_t - a_t²/(2γ) + 2 = 0`, `a_T = 2`, every solution of (5.8) has
`Y²_t = a_t (V_t - 𝔼[V_t])`, almost surely at every `t ∈ [0, T]`, and `Z²_t = σ a_t`,
`dt ⊗ dP`-almost everywhere. -/
def cs_3d : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ a : ℝ → ℝ, IsCsRiccati γ T a →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ (X Y : ℝ → Ω → Vec (n + n)) (Z : ℝ → Ω → Mat (n + n) n),
      SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z →
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
          sndHalf (Y t ω) = a t • (sndHalf (X t ω) - ∫ ω', sndHalf (X t ω') ∂P)) ∧
        ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))),
          ∀ (i : Fin n) (k : Fin n), Z p.2 p.1 (Fin.natAdd n i, k) = σ i k * a p.2

/-- The reduction of Section 5.2 (lines 4006–4013): for `β = 0`, the velocity `V`, `Y²` and `Z²`
of every solution of (5.8) solve the `n`-dimensional linear MV-FBSDE `csReduced` with initial
value `v_0`. -/
def cs_reduction : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ (X Y : ℝ → Ω → Vec (n + n)) (Z : ℝ → Ω → Mat (n + n) n),
      SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z →
      SolvesMVFBSDE S T v0 (csReduced Ω n γ σ) (fun t ω => sndHalf (X t ω))
        (fun t ω => sndHalf (Y t ω))
        (fun t ω => WithLp.toLp 2 fun q : Fin n × Fin n => Z t ω (Fin.natAdd n q.1, q.2))

/-- The reduction of Section 5.2 (lines 4006–4013), converse: for `β = 0`, every solution
`(V, Y², Z²)` of `csReduced` with initial value `v_0` is the velocity, second adjoint and second
control block of a solution of (5.8) whose first adjoint and first control block vanish. -/
def cs_reduction_converse : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (x0 v0 : Ω → Vec n),
      MemL2At P (S.filtration 0) x0 → MemL2At P (S.filtration 0) v0 →
    ∀ (V Y2 : ℝ → Ω → Vec n) (Z2 : ℝ → Ω → Mat n n),
      SolvesMVFBSDE S T v0 (csReduced Ω n γ σ) V Y2 Z2 →
      ∃ (X Y : ℝ → Ω → Vec (n + n)) (Z : ℝ → Ω → Mat (n + n) n),
        SolvesMVFBSDE S T (csInit x0 v0) (csGenerator Ω n 0 γ σ) X Y Z ∧
        (∀ t ω, sndHalf (X t ω) = V t ω ∧ Y t ω = pairVec 0 (Y2 t ω)) ∧
        ∀ t ω (i k : Fin n), Z t ω (Fin.castAdd n i, k) = 0 ∧
          Z t ω (Fin.natAdd n i, k) = Z2 t ω (i, k)

/-- The terminal loss (5.12) (lines 4025–4034): for the output
`(V̂, Ŷ², Ẑ²)` of the deep BSDE scheme for the reduced system `csReduced` on `π_N` from
measurable trial functions, the estimator (1.2) equals `𝔼|Ŷ²_N - 2(V̂_N - 𝔼[V̂_N])|²`. -/
def cs_terminal_3d : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T → ∀ γ : ℝ, 0 < γ → ∀ σ : Matrix (Fin n) (Fin n) ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : BrownianSetting P n) (v0 : Ω → Vec n), MemL2At P (S.filtration 0) v0 →
    ∀ N : ℕ, 1 ≤ N → ∀ c : Trial n n n N, c.Admissible →
      let gen := csReduced Ω n γ σ
      let Vh := deepX P T N v0 gen (S.gridW T N) c
      let Yh := deepY P T N v0 gen (S.gridW T N) c
      introEstimator P (fun k => gridTime T N k) v0 gen (S.gridW T N) Vh Yh
          (deepZ P T N v0 gen (S.gridW T N) c)
        = meanSq P (fun ω => Yh (Fin.last N) ω
            - (2 : ℝ) • (Vh (Fin.last N) ω - ∫ ω', Vh (Fin.last N) ω' ∂P))

end MVFBSDE.PaperSpec
