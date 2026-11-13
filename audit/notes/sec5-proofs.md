# Section 5: proofs, the rate of (5.5), and what remains

Status of the Section 5 solution claims and of the true-error claim (5.5), with the route for
the remaining Lean work. Line numbers refer to arXiv v3. "Accepted" reviews of these statements
are by AI reviewers of the author's family, not human reviews.

## Done

- `lq_true_error` restated: the left side is `errGridAt` (`Examples5/GridError.lean`), the error
  at the grid times with the control at `t_i` given by its explicit version `σ η_{t_i}`
  (READINGS rows 69, 75). The two control sums of (5.5) are then identical.
- `lq_true_error_relative` stated (clause "corrected remainder, c_g >= 0", `corrects` the printed
  clause): `|lhs - rhs| ≤ C (N^{-1} rhs^{1/2} + N^{-2})`, `C` chosen before the numerical solution.
  Not proved.
- `cs_Y1_zero` proved (`Examples5/CuckerSmaleY1.lean`, `Acceptance.cs_Y1_zero`; axioms
  `propext`, `Classical.choice`, `Quot.sound`). No witness.
- New general lemmas: each coordinate of `S.itoIntegral` is an `𝔽`-martingale
  (`BrownianSetting.martingale_itoIntegral_apply`), and the coordinate Itô isometry
  (`BrownianSetting.lintegral_sq_itoIntegral_apply`).

## The rate of (5.5): refuted in Lean

Second refutation, on a fixed family: `MVFBSDE.Acceptance.lq_true_error_bounded`
(`MVFBSDEContinuous/Acceptance/Section5RateBounded.lean`, `Examples5/LQEuler.lean`; axioms
`propext`, `Classical.choice`, `Quot.sound`; not reviewed), `ŷ ≡ -5`, `ẑ ≡ 0` for every `N`, the
margin at `t_N` at least `1/N`. The account in `audit/reviews/accounts/Section5.md` gives the
steps. The first refutation, below, uses the growing family.

`MVFBSDE.Acceptance.lq_true_error : ¬ PaperSpec.lq_true_error`
(`MVFBSDEContinuous/Acceptance/Section5Rate.lean`; axioms `propext`, `Classical.choice`,
`Quot.sound`; not reviewed), along the route below with the family `ŷ ≡ -N⁴`, `ẑ ≡ 0`,
`K_N = 3` on `[0, 0]`. New modules: `Examples5/LQExplicit.lean` (`p`, `q`, `η ≡ 2`,
`ξ = q - 2p`, the Euler lag `lqPE_error`), `Examples5/LQSolution.lean` (the Ornstein–Uhlenbeck
process from `contW`, its moments, `𝔼 U_t = 0`, `lqSolution_solves`). Witnesses
`lq_decouple_hypotheses`, `lq_mean_Y_hypotheses`, `lq_Z_hypotheses`,
`lq_true_error_relative_hypotheses` (all from `lq_solution_exists`). The account is in
`audit/reviews/accounts/Section5.md`. What follows is the route as planned.

### Route (as planned)

Mathematics (my analysis). Write `e_i = X_{t_i} - X^MS_i`, `a_i = X^MS_i - X̂_i`,
`b_i = η_{t_i} X^MS_i + ξ_{t_i} - Ŷ_i`. With `Y_{t_i} = η_{t_i} X_{t_i} + ξ_{t_i}` a.s., the
`i`-th term of the left side minus that of the right is
`2𝔼[e_i a_i] + 𝔼 e_i² + 2η_{t_i} 𝔼[e_i b_i] + η_{t_i}² 𝔼 e_i²`. Strong order one gives
`𝔼 e_i² = O(N^{-2})`; the cross terms contain `𝔼[e_i] 𝔼[a_i]`, and `𝔼 e_i` is the Euler error of
the mean equation, of exact order `N^{-1}`. The maxima over `i` must also be handled: with all
weights zero and the experiment's parameters, the maximum of the right side can sit at `i = 0`,
where `e_0 = 0`; a refutation must pick a family whose maximum is at an index where the cross
term does not vanish.

Numerical evidence (`audit/notes/sec5-rate-check.py`; evidence, not proof): parameters
`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, so that `c_g = c_α √(c_x/c_α)` and
`η ≡ 2`; family `K = 3`, `ŷ_i ≡ -5`, `ẑ_i ≡ 0` for every `N` (constant weights give constant
functions, the indicator basis being a partition of `ℝ`). Both maxima at `i = N`;
`lhs - rhs ≈ -28.0/N` for `N = 4, …, 128`. With `ŷ_i ≡ 𝔼 Y_{t_i}` the difference is `≈ 9/N²`.
A second, independent check with the experiment's parameters and zero weights finds the
`X + Y` difference at `i = N` to be `≈ -0.215/N`.

Route for a Lean refutation (`theorem lq_true_error : ¬ PaperSpec.lq_true_error`), at the
parameters above:

1. **Explicit solution.** `p(t) = A e^t + B e^{-4t}`, `q = -p'`, `A + B = 1`,
   `3A e^T = 2B e^{-4T}` (so `q(T) = 2p(T)`); `U` the pathwise solution of
   `U_t = σ W_t - 2 ∫_0^t U_s ds` (`U_t = σ W_t - 2σ ∫_0^t e^{-2(t-r)} W_r dr`);
   `X = p + U`, `Y = q + 2U`, `Z ≡ 2σ`. Because `η` is constant, `Z` is constant and both
   equations of (5.1) are pathwise identities (FTC), with `∫ Z dW = 2σ W` a.s.
   (`itoIntegral_termZ`-type lemma for a constant integrand). Goals: `SolvesMVFBSDE S 1
   (lqInit 1) (lqGenerator Ω 1 (7/10) 4 3 2) X Y Z` — `InM2` (adaptedness of `∫_0^t e^{..} W_r dr`
   needs progressive measurability of `W`; continuity of paths holds only a.s., so define `U` from
   a continuous modification or prove the identities a.e.), `𝔼 U_t = 0` (so `law`-integral of `y`
   is `q(t)`), integrability of `b`, `f`.
2. **The explicit functions.** `lqEta 1 4 2 T t = 2` (the numerator `c_α√(c_x/c_α) - c_g`
   vanishes); `lqXi 1 4 3 2 T q t = q(t) - 2p(t)` (explicit exponential integrals).
3. **The scheme.** For constant weights `c`, `weightField (indicatorBasis 0 1 3) (fun _ => c) = c`;
   `X̂_i = 1 - c t_i + σ W_{t_i}`, `Ŷ_i = c` (`i < N`), `Ŷ_N = 2 X̂_N`; `X^MS` is the Euler
   scheme `X^MS_{i+1} = X^MS_i - τ(2 X^MS_i + q(t_i) - 2p(t_i)) + σ ΔW_i`, its mean `P^E_i`.
4. **The lower bound.** `d_i = p(t_i) - P^E_i` satisfies `d_{i+1} = (1 - 2τ) d_i + ℓ_i`,
   `ℓ_i = p(t_{i+1}) - p(t_i) - τ p'(t_i) ≥ (τ²/2) min p'' > 0` (`A, B > 0`), so `d_N ≥ c₀/N`.
   To keep the remaining terms crude, let the family grow: `ŷ ≡ -N²` makes the mean part
   `-10 N² d_N ~ -N` dominate terms bounded uniformly in `N` (second moments of `U`, `U^E`, `W`),
   and makes `i = N` the maximum of both sides by a margin of order `N⁴`. Then for each `C`,
   `rhs > lhs + C/N²` for large `N`.

### Remaining: `lq_true_error_relative`

Not proved. It quantifies over every solution of (5.1) for every `c_g ≥ 0`, so it needs the
general facts first: `lq_decouple` (`Y_{t_i} = η_{t_i} X_{t_i} + ξ_{t_i}` a.s.), `𝔼 Y = m`
(`lq_mean_Y` or directly from the decoupling), and a strong bound
`max_i 𝔼|X_{t_i} - X^MS_i|² ≤ K/N²` for `dX = -(1/c_α)(η_t X + ξ_t) dt + σ dW` with `C¹`
coefficients (`X - X^MS` satisfies a linear recursion with local errors
`∫_{t_i}^{t_{i+1}} (a_s X_s - a_{t_i} X_{t_i}) ds + ...`; additive noise, so no Itô formula is
needed for the strong rate, only `𝔼|X_s - X_{t_i}|² ≤ K|s - t_i|`). The exact remaining goals:
(a) `lq_decouple` for all parameters with `c_g ≥ 0` (needs the product rule `d(η_t X_t)`;
LevyStochCalc has no product rule for a deterministic `C¹` function and an Itô process in the
form of `SolvesMVFBSDE`); (b) the strong Euler bound above for a solution in the sense of
`SolvesMVFBSDE`; (c) the elementary step `|max L - max R| ≤ 2ε √(max R) + ε²` in `ℝ≥0∞`. At the
parameters `c_g = c_α √(c_x/c_α)` of the refutation (a) is immediate for the explicit solution
but not for every solution: uniqueness is not available.

Route for `lq_true_error_relative`: the triangle inequality in `L²(Ω; ℝ²)` at each `i`, the
cancellation of the control sums, `lq_decouple` (for `Y_{t_i} = η X_{t_i} + ξ_{t_i}`) and a
strong error bound `max_i 𝔼|X_{t_i} - X^MS_i|² ≤ K/N²` for the linear additive-noise SDE.

The orchestrator suggested an `O(N^{-1})` corrected clause. With `C` after the family that clause
is false for families that grow with `N` (the remainder is `2ε_N √rhs + ε_N²`), and with `C`
before the family it is false for unbounded families; the relative form is the one that holds
uniformly, and it gives `O(N^{-1})` for every family with bounded `rhs`.

## Remaining: the five solution claims

All need an Itô product rule for a deterministic `C¹` function times an Itô process (not in
LevyStochCalc in this form; its `VectorItoTimeFormula`/`ItoFormula*` modules concern `C^{1,2}`
functions of its own Itô-process structure, and would have to be bridged to `SolvesMVFBSDE`).
Routes (the review on branch `review/section5-proofs-2026-11-12`, §3–4):

- `cs_reduction`: `Y¹ = Z¹ = 0` (done) turns the second half of (5.8) into `csReduced`: the
  remaining goal is the block identity of the Itô integral (rows `n + i` of `∫ Z dW` are the
  integral of the `n × n` block) and the evaluation of the gradients at `β = 0` (`-I`, `I`), plus
  the `law` integrals. No Itô formula needed: feasible next.
- `cs_3d`: `D_t = Y²_t - a(t)(V_t - 𝔼V_t)` satisfies a linear BSDE with zero terminal value;
  needs the product rule for `a(t) U_t`, then the martingale argument of `cs_Y1_zero` with the
  integrating factor `e^{-A(t)}`. Also: `IsCsRiccati` has the explicit solution
  `a = (a₊ - q a₋)/(1 - q)`, `q(t) = (2 - a₊)/(2 - a₋) e^{-2r(T-t)}`, `r = √(1 + 1/γ)`, and is unique.
- `lq_decouple`, `lq_mean_Y`, `lq_Z`: the mean ODE argument (`q - η̄ p` solves a linear ODE with
  zero terminal value), then `D = Y - ηX - ξ` as above. These statements quantify over every
  real `c_g`; the review's proof covers `c_g ≥ 0`, where the denominators of `η`, `η̄` do not
  vanish. For `c_g < 0` they are open (a pole inside `[0, T]` may leave (5.1) without solution,
  which would make them vacuous there, or not).
- Witnesses for all six: a solution of (5.1), (5.8). Item 1 above gives one for (5.1) at
  `c_g = c_α √(c_x/c_α)` without stochastic integrals of non-constant integrands. For (5.8) the
  Riccati function is never constant (`a ≡ 2` would need `2 + 2/γ = 0`), so `Z² = σ a(t)` needs the
  Itô integral of a deterministic non-constant integrand; with `σ = 0` (allowed by the statements)
  and `𝓕_0`-measurable `v_0`, a witness is deterministic in time: `V = 𝔼v_0 + e^{-A(t)}(v_0 - 𝔼v_0)`,
  `Y² = a(t)(V - 𝔼V)`, `Z = 0`, `X = x_0 + ∫ V`.
