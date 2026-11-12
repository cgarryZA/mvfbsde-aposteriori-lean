# Remark 4.1: the proofs in Lean

Remark 4.1 of arXiv v3 (Remark 4.1 of the journal version), lines 2595–2655 of the arXiv v3
source. Restatements are mine.

Proved in `MVFBSDEContinuous/Acceptance/Section4Remark41.lean`, each over `propext`,
`Classical.choice` and `Quot.sound`, for the propositions as printed (no adaptedness of the
coefficients, no monotonicity (H.1)(1) used):

| theorem | clause |
|---|---|
| `rmkR_vanishing` | `sec4:rmkR-vanishing`, as printed |
| `rmkR_rate_decoupling` | `sec4:rmkR-rate-decoupling`, as printed |

Supporting modules (new, no definition of the paper changed): `PathRegularity/LagAverage.lean`
(deterministic: averages over the preceding cell), `Projection.lean` (`Z̄_i` against an adapted
value), `Increments.lean` (Itô isometry on an interval, a bound of the coefficients, absolute
continuity, the increments of `X` and `Y`), `Solution.lean` (moments of the solution).

## What the proofs use

Of (H.1) only (2) Lipschitz and (3) integrability; of (H.2) only that `ω̄` is finite near `0`
(monotone, `ω̄(0) = 0`, continuous at `0`). From these: on a fixed grid `π_{N₁}` with
`ω̄(τ_{N₁}) < 1`, `|φ(s, θ, μ)|² ≤ 2(2 ω̄(τ_{N₁})² + 4L²(|θ|² + 𝒲₂(μ, δ₀)²)) + 2 ∑_k |φ(t_k, 0, δ₀)|²`
for `φ = b, σ, f`, so the coefficients along the solution are in `L²(dt ⊗ dP)`. The solution
concept gives only almost-sure integrability in time of `b, f` along the solution; the square
integrability comes from here. Without (H.2) the per-time integrability of (H.1)(3) would not
bound `t ↦ 𝔼|φ(t, 0, δ₀)|²`.

The only measurability of `Z` used is the progressive measurability already in the solution
concept (`IsItoIntegrand`): it makes the average of `Z` over `[t_{i-1}, t_i]` measurable for
`𝓕_{t_i}`.

## Vanishing (`rmkR_vanishing`)

1. `𝔼|X_b - X_a|² ≤ 2d 𝔼∫_a^b |σ|² + 2(b - a) 𝔼∫_a^b |b|²` and the same for `Y` with `Z, f`
   (`meanSq_X_sub_le`, `meanSq_Y_sub_le`: the two equations of (1.1), the Itô isometry on `(a, b]`,
   Cauchy–Schwarz in time).
2. `𝔼∫_a^b |b|²` is bounded uniformly in `[a, b] ⊆ [0, T]` (step above), and `𝔼∫_a^b |σ|²`,
   `𝔼∫_a^b |Z|²` tend to `0` uniformly over intervals of length `τ_N` (absolute continuity of the
   integral, `tendsto_smallSup`). So the supremum part of `R_π` tends to `0`.
3. For any `η ∈ L²(𝓕_{t_i})`, `𝔼∫_{t_i}^{t_{i+1}} |Z - Z̄_i|² ≤ 4 𝔼∫_{t_i}^{t_{i+1}} |Z - η|²`
   (`lintegral_cell_sub_zBar_le`: `𝔼_i` is an `L²` contraction, the time average is controlled
   by the integral of the square). Take for `η` the average of the path of `Z` over the preceding
   cell (`0` on the first). The sum over the cells is `4 𝔼 D_N(Z)`, `D_N` the distance of a path
   from its lagged averages.
4. `D_N(f) ≤ 4 ∫_0^T |f|²`, and `D_N(f) → 0` for `f ∈ L²(0, T)`: for continuous `f` by uniform
   continuity, in general by density of bounded continuous functions in `L²(0, T)`
   (`tendsto_lagDefect`). Dominated convergence in `ω` gives `𝔼 D_N(Z) → 0`.

## Rate (`rmkR_rate_decoupling`)

1. `sup_{t ≤ T} 𝔼|X_t|² < ∞` from the forward equation and step 1 above, with
   `𝔼∫_0^T |b|², 𝔼∫_0^T |σ|² < ∞` (no Gronwall argument: the solution is in `ℳ²`).
2. `𝔼|F(t, ξ, ℙ_ξ) - F(s, ξ', ℙ_{ξ'})|² ≤ 2K₁²|t - s| + 8K₂² 𝔼|ξ - ξ'|²` for `F = 𝒰, 𝒱`
   (`meanSq_field_sub_le`, with `𝒲₂(ℙ_ξ, ℙ_{ξ'})² ≤ 𝔼|ξ - ξ'|²`). With `ξ' = 0`:
   `sup_t 𝔼|Y_t|², sup_t 𝔼|Z_t|² < ∞`.
3. Then `sup_t 𝔼|Θ_t|² < ∞`, so `𝔼∫_a^b |b|², 𝔼∫_a^b |σ|² ≤ C(b - a)`, so
   `𝔼|X_b - X_a|² ≤ C(b - a)`, and by step 2 `𝔼|Y_b - Y_a|² ≤ C(b - a)`.
4. The `Z` part through step 3 of the vanishing proof with `η = 𝒱(t_i, X_{t_i}, ℙ_{X_{t_i}})`
   (adapted, as `𝒱(t_i, ·, μ)` is continuous): each cell contributes `≤ 4 τ_N · C τ_N`, and there
   are `N = T/τ_N` cells.

The bound holds for every `N ≥ 1` (`N₀ = 0`).

## The printed justifications: classification

- **Vanishing, "the fact that `(X, Y, Z) ∈ ℳ²` and the dominated convergence theorem show"
  (l. 2601–2604): routine justification omitted.** The claim is true for the solution. As an
  inference from `ℳ²` alone it does not hold: an adapted `ℳ²` process with a jump in time
  (`X_t = 1_{t ≥ T/2} ξ`, `ξ ≠ 0` deterministic) has
  `max_i sup_{t ∈ [t_i, t_{i+1}]} 𝔼|X_t - X_{t_i}|² = |ξ|²` for every `N`. What is missing is the
  continuity in `L²` of `X` and `Y`, which the two integral equations give (with the square
  integrability of the coefficients along the solution, from (H.1)(2)–(3) and (H.2)). For the
  `Z` part, `ℳ²` with adaptedness suffices, but through an approximation argument (density of
  continuous functions in `L²(0, T)`, or Lebesgue differentiation with a maximal bound), not
  dominated convergence alone: the pointwise convergence of the step averages is not given. These
  are standard facts; no step of the remark is false. Not a typo; not a gap in the sense of a
  missing idea.
- **Rate, "standard regularity estimates of MV-SDEs and the regularity of `𝒰` and `𝒱` give"
  (l. 2652–2654): routine justification omitted.** The estimate needed is
  `𝔼|X_t - X_s|² ≤ C|t - s|`, which follows from the forward equation with the linear growth of
  `b, σ` and `sup_t 𝔼|Θ_t|² < ∞`; the rewriting as a McKean–Vlasov SDE with Lipschitz
  coefficients (l. 2649–2651) is not needed. The step from `Z` to `Z̄_i` (the `Z` part of `R_π`
  is against the conditional average `Z̄_i`, not against `𝒱` at the left grid point) is also
  left implicit; it is step 3 of the vanishing proof.

Neither claim needs adaptedness of the coefficients, so there is no "as printed" clause to refute.
