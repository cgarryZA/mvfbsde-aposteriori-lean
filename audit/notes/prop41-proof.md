# Proposition 4.1 with adapted coefficients: the proof in Lean

`MVFBSDE.Acceptance.time_error_adapted : PaperSpec.time_error_adapted`
(`MVFBSDEContinuous/Acceptance/Section4TimeError.lean`), over `propext`, `Classical.choice` and
`Quot.sound`. Line numbers are those of the arXiv v3 source. Restatements are mine.

## Route

Not the printed one (Lemma A.3, Appendix A.3), but the route of
`audit/notes/verification-section4.md`, with one simplification: the orthogonal martingale part of
the comparison tuple is taken to be `0`, not `∫(Z − Z̄) dW`.

1. For a solution `(X, Y, Z)` of (1.1) with `R_π < ∞`, the tuple `û = (X_{t_i}, Y_{t_i}, Z̄_i, 0)`
   lies in `𝒮_N` for the Brownian grid (`ItoStep.inSN_gridTuple`). The square integrability of
   `X_{t_i}`, `Y_{t_i}` is not part of `ℳ²` as defined (READINGS 60); it follows from `R_π < ∞`
   (`InM2.memLp_of_cells`). When `R_π = ∞` the bound holds trivially.
2. `ℰ_π(û) ≤ K (ω̄(τ_N)² + R_π)` with `K = (2d + 4T)(2T + 8L²(T + 1)) + 2d + 1`
   (`ItoStep.estimator_gridTuple_le`). The initial and terminal terms vanish by (1.1) at `t = 0`
   and `t = T`. Each residual is an Itô integral against its Euler sum plus a time integral
   against its Euler sum. The backward residual contains `∫(Z − Z̄) dW` because `M̂ = 0`, and the
   Itô isometry bounds it by the `Z` part of `R_π`. So no orthogonal martingale is needed in `û`.
3. Theorem 3.2 with adapted coefficients (`error_reliable_discrete_exp_adapted`, already proved)
   gives `errorSq(û, u) ≤ C₂ ℰ_π(û)` for `N ≥ N₀`. `errorSq(û, u)` is exactly the left side of
   Proposition 4.1, because `𝔼|0 − M^π_N|² = 𝔼|M^π_N|²`. The constant is `C₂ K`.

The constant of `time_error_adapted` depends on `d` (Cauchy–Schwarz over the coordinates of `W`
in the matrix Itô bound `meanSq_ito_sub_euler_le`), which that statement allows. The dimension-free
form, for Remark 3.1's clause `time_error_constant_dependence_adapted`
(`Acceptance/Section4Dependence.lean`), replaces it by the matrix Itô isometry
`meanSq_ito_sub_euler_le_iso` (`TimeError/ItoIso.lean`): the residual of each entry is one Itô
integral against one coordinate (`ito_sub_euler_ae_eq`), and integrals against distinct
coordinates are orthogonal (LevyStochCalc's `integral_stochasticIntegral_mul_eq_zero`). The
constant is then `C₂ · timeErrorConst T L 1` with `C₂` the uniform constant of Theorem 3.2.
`estimator_gridTuple_le_of` takes the factor of the Itô bound as a parameter.

## Why not the printed route

Repairing Lemma A.3 means redoing its energy estimate with a correct treatment of the cross
terms with `ΔM^π`, and then the absorption in the proof of Proposition 4.1. The route above
reuses Theorem 3.2, which is proved, and needs only the Itô isometry, the Itô integral of a
step process, and the time regularity of the solution.

## The printed proof (Lemma A.3 and lines 5880–6082): classification

The scheme's increment `ΔM^π_i` is orthogonal to `ΔW_i` (Definition 2.1), so it is orthogonal
to `V ΔW_i` for an `𝓕_{t_i}`-measurable `V`. It need not be orthogonal to `∫_{t_i}^{t_{i+1}} H dW`
for a non-constant `H`. Example: `d = 1`, one step `[0, τ]`, `H = 1` on `[0, τ/2]` and `−1` after,
`ΔM = ∫ H dW`. Then `𝔼[ΔM ΔW] = 0`, but `𝔼[ΔM ∫ H dW] = τ`.

- **Display (A.20) and the definition of `Σ_i`** (lines 5535–5579). The expansion of
  `𝔼⟨G Δ(δX)_i, Δ(δY)_i⟩` leaves out the product `⟨∫ G(σ(t) − σ^π(t_i)) dW, −ΔM^π_i⟩`. Its part with
  `σ̄(t_i) − σ^π(t_i)` vanishes by orthogonality. Its part with `σ(t) − σ̄(t_i)` does not vanish in
  general. **Gap.** The term can be bounded by Young's inequality, but the bound brings in
  `ε 𝔼|M^π_N|²`, which the right side of Lemma A.3 does not have with that weight. The repair
  belongs to the absorption in the proof of Proposition 4.1, which the paper does not give. The
  conclusion of Proposition 4.1 survives (this proof). Whether Lemma A.3 survives as printed is
  not settled here. The verification note sketches yes, from Theorem 3.2 for `N ≥ N₀` and a
  crude bound for `N < N₀`. Lemma A.3 has no Lean statement.
- **Line 5707 (`Σ_{i,2}`) and line 5972.** `𝔼|∫(Z − Z^π_i) dW − ΔM^π_i|²` is written as
  `𝔼∫|Z − Z^π_i|² + 𝔼|ΔM^π_i|²`. The cross term is dropped. As an equality this is a **false
  step**: in the example above with `Z − Z^π_i = H`, the left side is `0` and the right side is
  `2τ`. It is used only as an upper bound, so `≤ 2(…)` repairs it with a change of constant
  (routine).
- **Line 5926** (the identity for `𝔼|δY_i|² + ∑_j(𝔼∫|Z − Z^π_j|² + 𝔼|ΔM^π_j|²)`). The same
  dropped cross term, but on the side being bounded, so a factor `2` does not repair it. Write
  `ΔM̃_j = ∫_{t_j}^{t_{j+1}}(Z − Z̄_j) dW`. Then the correct term is
  `𝔼|δZ_j|² τ + 𝔼|ΔM̃_j − ΔM^π_j|²`, since `𝔼_j∫(Z − Z̄_j) = 0` and `ΔM^π ⟂ ΔW`. From
  `𝔼|M^π_N|² ≤ 2𝔼|M̃_N − M^π_N|² + 2∑_j 𝔼∫|Z − Z̄_j|²` and `∑_j 𝔼∫|Z − Z̄_j|² ≤ R_π`, the printed
  conclusion (A.28) follows with other constants. **Gap** (a step that needs an argument the
  paper does not give). The conclusion survives.
- **Line 5635** (`𝔼∫⟨Z_t − Z̄_i, δσ(t_i)⟩ dt = 0`). Correct, because `δσ(t_i)` is
  `𝓕_{t_i}`-measurable and `𝔼_i ∫(Z − Z̄_i) = 0`.

## Justified explicitly in the formal proof (integrability and measurability)

- `X_s, Y_s ∈ L²` at every `s ∈ [0, T]`, `Z_s ∈ L²` at almost every `s`, so that the laws are in
  `𝒫₂` and (H.1)(2), which holds only for laws in `𝒫₂`, applies at almost every time.
- `Z̄_j ∈ L²(𝓕_{t_j})`, by the conditional Jensen inequality and Cauchy–Schwarz in time.
- The Itô integral of `V 1_{(a, b]}` for an unbounded `V ∈ L²(𝓕_a)` (LevyStochCalc has it for
  bounded `V`; `ItoStep.ito_cell` clips `V` and applies Fatou's lemma), and so the Itô integral
  of the step process `∑_j V_j 1_{(t_j, t_{j+1}]}` is the Euler sum.
- `s ↦ b(s, Θ_s, ℙ_{Θ_s})` and `f` need not be jointly measurable in `(ω, s)`: (1.1) asks only
  that they be integrable in time for almost every `ω`. The bound goes through a measurable
  majorant (`ItoStep.coeffMajorant`). `𝒲₂(ℙ_{Θ_s}, ℙ_{Θ̄_j})²` is replaced by
  `𝔼|Θ_s − Θ̄_j|²`, which is measurable in `s`.

## Routine steps the paper leaves implicit

`X_0 = ξ₀` and `Y_T = g(X_T, ℙ_{X_T})` from (1.1). The integrals over `[0, t_{i+1}]` split over
the cells. `𝒲₂(ℙ_U, ℙ_V)² ≤ 𝔼|U − V|²`.
