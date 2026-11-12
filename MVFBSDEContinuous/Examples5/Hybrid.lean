/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Examples5.LQ
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The hybrid scheme of Section 5.1

The numerical procedure of Section 5.1 of the paper (arXiv v3, lines 3339–3470 and 3532–3548)
for the linear MV-FBSDE (5.1), and the reference scheme `X^MS` of (5.5).

* `indicatorBasis x_min x_max K` is the basis `γ_1, …, γ_K` of indicators (lines 3386–3393), in
  `0`-based indexing; `weightField γ a` is the function `a^* γ`.
* `hybridX`, `hybridY`, `hybridZ` are the approximation `(X̂^P, Ŷ^P, Ẑ^P)` of (5.3)
  (lines 3364–3384) built from decoupling functions `ŷ_i`, `ẑ_i` and the values of `W` on the grid.
* `picardPaths`, `IsPicardUpdate`, `IsPicardIteration` are the Picard iteration with
  least-squares Monte Carlo regression (lines 3400–3464), on given sample increments.
* `nkN`, `nkK`, `nkΛ` are the choices (5.7) of `N`, `K` and `Λ` (lines 3540–3547).
* `eulerStep`, `milsteinStep` are one step of the Euler and Milstein schemes of a scalar SDE, and
  `lqXMS` is the Euler approximation `X^MS` of the forward equation of (5.1) with the drift
  `-(1/c_α)(η_t x + ξ_t)` (lines 3485–3492).
-/

noncomputable section

open MeasureTheory

namespace MVFBSDE

/-- The indicator basis on `[x_min, x_max]` of lines 3386–3393, indexed from `0`: the function of
index `0` is `𝟙_{(-∞, x_min)}`, that of index `K - 1` is `𝟙_{[x_max, ∞)}`, and that of index
`j ∈ {1, …, K - 2}` is the indicator of
`[x_min + (x_max - x_min)(j - 1)/(K - 2), x_min + (x_max - x_min) j/(K - 2))`. The paper takes
`K ≥ 3`. -/
def indicatorBasis (xmin xmax : ℝ) (K : ℕ) (j : Fin K) (x : ℝ) : ℝ :=
  if (j : ℕ) = 0 then Set.indicator (Set.Iio xmin) 1 x
  else if (j : ℕ) = K - 1 then Set.indicator (Set.Ici xmax) 1 x
  else Set.indicator (Set.Ico (xmin + (xmax - xmin) * (((j : ℕ) : ℝ) - 1) / ((K : ℝ) - 2))
    (xmin + (xmax - xmin) * ((j : ℕ) : ℝ) / ((K : ℝ) - 2))) 1 x

/-- The function `a^* γ : x ↦ ∑_k a_k γ_k(x)` of a weight vector `a ∈ ℝ^K` and basis functions
`γ_1, …, γ_K`. -/
def weightField {K : ℕ} (γ : Fin K → ℝ → ℝ) (a : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, a k * γ k x

variable {Ω : Type*}

/-- The forward component `X̂^P` of the hybrid scheme (5.3) (line 3367) with decoupling
functions `ŷ_i`, `i < N`, and the values `w_i = W_{t_i}` of a scalar driver on `π_N`:
`X̂_0 = x_0`, `X̂_{i+1} = X̂_i - (1/c_α) ŷ_i(X̂_i) τ_N + σ (w_{i+1} - w_i)`. -/
def hybridX (cα s x0 T : ℝ) (N : ℕ) (yhat : Fin N → ℝ → ℝ) (w : Fin (N + 1) → Ω → ℝ) :
    Fin (N + 1) → Ω → ℝ :=
  Fin.induction (fun _ => x0) fun i Xi ω =>
    Xi ω - 1 / cα * yhat i (Xi ω) * stepSize T N + s * (w i.succ ω - w i.castSucc ω)

/-- The backward component `Ŷ^P` of the hybrid scheme (lines 3369–3373): `Ŷ_N = c_g X̂_N` and
`Ŷ_i = ŷ_i(X̂_i)` for `i < N`. -/
def hybridY (cα s x0 cg T : ℝ) (N : ℕ) (yhat : Fin N → ℝ → ℝ) (w : Fin (N + 1) → Ω → ℝ) :
    Fin (N + 1) → Ω → ℝ :=
  Fin.lastCases (fun ω => cg * hybridX cα s x0 T N yhat w (Fin.last N) ω)
    fun i ω => yhat i (hybridX cα s x0 T N yhat w i.castSucc ω)

/-- The control component `Ẑ^P_i = ẑ_i(X̂_i)`, `i < N`, of the hybrid scheme (line 3374). -/
def hybridZ (cα s x0 T : ℝ) (N : ℕ) (yhat zhat : Fin N → ℝ → ℝ) (w : Fin (N + 1) → Ω → ℝ)
    (i : Fin N) (ω : Ω) : ℝ :=
  zhat i (hybridX cα s x0 T N yhat w i.castSucc ω)

/-- The forward pass (5.4) (lines 3421–3425) of the Picard iteration on given sample
increments `ΔW^λ_i`, `λ < Λ`: `X^λ_0 = x_0`,
`X^λ_{i+1} = X^λ_i - (1/c_α) ŷ_i(X^λ_i) τ_N + σ ΔW^λ_i`. -/
def picardPaths (cα s x0 T : ℝ) (N Λ : ℕ) (yhat : Fin N → ℝ → ℝ) (dW : Fin N → Fin Λ → ℝ) :
    Fin (N + 1) → Fin Λ → ℝ :=
  Fin.induction (fun _ => x0) fun i Xi l =>
    Xi l - 1 / cα * yhat i (Xi l) * stepSize T N + s * dW i l

/-- The decoupling functions of the backward pass extended to `i = N` by `ŷ_N(x) = c_g x`
(line 3427). -/
def extendedField (cg : ℝ) {N : ℕ} (yhat : Fin N → ℝ → ℝ) : Fin (N + 1) → ℝ → ℝ :=
  Fin.lastCases (fun x => cg * x) yhat

/-- One Picard step with least-squares Monte Carlo regression (lines 3426–3464): given the
weights `α^{p-1}` and the sample increments `ΔW^λ_i`, the weights `(α^p_i, β^p_i)_{i<N}` minimise,
for each `i`, `∑_λ |ΔW^λ_i/τ_N ŷ^p_{i+1}(X^λ_{i+1}) - β^* γ(X^λ_i)|²` over `β ∈ ℝ^K` and
`∑_λ |ŷ^p_{i+1}(X^λ_{i+1}) + τ_N (c_x X^λ_i + (h̄/c_α) Λ⁻¹ ∑_{λ'} ŷ^p_{i+1}(X^{λ'}_{i+1}))
- α^* γ(X^λ_i)|²` over `α ∈ ℝ^K`, where `X^λ` are the paths of `picardPaths` for
`ŷ^{p-1} = (α^{p-1})^* γ` and `ŷ^p_{i+1} = (α^p_{i+1})^* γ`, `ŷ^p_N(x) = c_g x`. -/
structure IsPicardUpdate (cα s x0 cx h cg T : ℝ) (N K Λ : ℕ) (γ : Fin K → ℝ → ℝ)
    (αprev : Fin N → Fin K → ℝ) (dW : Fin N → Fin Λ → ℝ) (αnew βnew : Fin N → Fin K → ℝ) :
    Prop where
  z_argmin : ∀ i : Fin N, ∀ β : Fin K → ℝ,
    let X := picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW
    let y := extendedField cg (fun j => weightField γ (αnew j))
    ∑ l, (dW i l / stepSize T N * y i.succ (X i.succ l)
        - weightField γ (βnew i) (X i.castSucc l)) ^ 2
      ≤ ∑ l, (dW i l / stepSize T N * y i.succ (X i.succ l) - weightField γ β (X i.castSucc l)) ^ 2
  y_argmin : ∀ i : Fin N, ∀ a : Fin K → ℝ,
    let X := picardPaths cα s x0 T N Λ (fun j => weightField γ (αprev j)) dW
    let y := extendedField cg (fun j => weightField γ (αnew j))
    let mean := (Λ : ℝ)⁻¹ * ∑ l', y i.succ (X i.succ l')
    ∑ l, (y i.succ (X i.succ l) + stepSize T N * (cx * X i.castSucc l + h / cα * mean)
        - weightField γ (αnew i) (X i.castSucc l)) ^ 2
      ≤ ∑ l, (y i.succ (X i.succ l) + stepSize T N * (cx * X i.castSucc l + h / cα * mean)
        - weightField γ a (X i.castSucc l)) ^ 2

/-- `P` Picard iterations (lines 3400–3464) from the initial weights `α^0`: each step `p` is a
Picard update with its own sample increments `ΔW^{p,λ}_i`. The numerical solution is the hybrid
scheme with the weights `α^P`, `β^P`. -/
def IsPicardIteration (cα s x0 cx h cg T : ℝ) (N K Λ P : ℕ) (γ : Fin K → ℝ → ℝ)
    (α β : Fin (P + 1) → Fin N → Fin K → ℝ) (dW : Fin P → Fin N → Fin Λ → ℝ) : Prop :=
  ∀ p : Fin P, IsPicardUpdate cα s x0 cx h cg T N K Λ γ (α p.castSucc) (dW p) (α p.succ)
    (β p.succ)

/-- The number of time steps `N = [2 √2^{j-1}]` of (5.7) (line 3541), `[x]` the nearest
integer. -/
def nkN (j : ℕ) : ℤ := round (2 * √2 ^ (j - 1))

/-- The number of basis functions `K = max(⌈√2^{j-1}⌉, 3)` of (5.7) (line 3541). -/
def nkK (j : ℕ) : ℤ := max ⌈√2 ^ (j - 1)⌉ 3

/-- The sample size `Λ = [2 √2^{l(j-1)}]` of (5.7) (line 3541). -/
def nkΛ (l j : ℕ) : ℤ := round (2 * √2 ^ (l * (j - 1)))

/-- One step of the Euler scheme of a scalar SDE `dX_t = a(t, X_t) dt + b(t, X_t) dW_t`:
`x + a(t, x) τ + b(t, x) Δw`. -/
def eulerStep (a b : ℝ → ℝ → ℝ) (t x τ dw : ℝ) : ℝ := x + a t x * τ + b t x * dw

/-- One step of the Milstein scheme of a scalar SDE `dX_t = a(t, X_t) dt + b(t, X_t) dW_t`:
`x + a(t, x) τ + b(t, x) Δw + ½ b(t, x) ∂_x b(t, x) (Δw² - τ)`. -/
def milsteinStep (a b : ℝ → ℝ → ℝ) (t x τ dw : ℝ) : ℝ :=
  x + a t x * τ + b t x * dw + 1 / 2 * b t x * deriv (b t) x * (dw ^ 2 - τ)

/-- The drift `-(1/c_α)(η_t x + ξ_t)` of the forward equation of (5.1) along the decoupling
field `Y_t = η_t X_t + ξ_t` (line 3492), for the mean `m(s) = 𝔼[Y_s]` entering `ξ`. -/
def lqDrift (cα cx h cg T : ℝ) (m : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(1 / cα) * (lqEta cα cx cg T t * x + lqXi cα cx h cg T m t)

/-- The approximation `X^MS` of `X` (lines 3488–3492): the explicit Euler scheme on `π_N` of
`dX_t = -(1/c_α)(η_t X_t + ξ_t) dt + σ dW_t`, `X_0 = x_0`, driven by the grid values `w_i` of
`W`. -/
def lqXMS (cα s x0 cx h cg T : ℝ) (m : ℝ → ℝ) (N : ℕ) (w : Fin (N + 1) → Ω → ℝ) :
    Fin (N + 1) → Ω → ℝ :=
  Fin.induction (fun _ => x0) fun i Xi ω =>
    eulerStep (lqDrift cα cx h cg T m) (fun _ _ => s) (gridTime T N i) (Xi ω) (stepSize T N)
      (w i.succ ω - w i.castSucc ω)

end MVFBSDE
