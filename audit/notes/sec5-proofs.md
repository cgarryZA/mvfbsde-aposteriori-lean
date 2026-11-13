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

Not proved. Done: the transfer to a proper interval (`sum_indicatorBasis_three`,
`lq_true_error_bounded_proper` on `[0, 2]`), and the reduction of the corrected clause to a strong
error bound, `Acceptance/Section5Relative.lean` (`LqStrongBound`,
`lq_true_error_relative_of_strongBound`, `lq_true_error_relative_of_forall_strongBound`;
generic inequalities in `Examples5/LQRelative.lean`): with
`ε_N² ≥ 𝔼|X_{t_i} - X^MS_i|² + 𝔼|Y_{t_i} - η_{t_i} X^MS_i - ξ_{t_i}|²` for all `i`, both
`lhs ≤ rhs + r` and `rhs ≤ lhs + r` with `r = 2ε_N rhs^{1/2} + 8ε_N²`; so `ε_N = K/N` gives the
clause with `C = 2K + 8K²`. The weighted inequality `(u + v)² ≤ (1 + λ)u² + (1 + 1/λ)v²` is used
instead of Minkowski, so the numerical solution (arbitrary weights) needs no measurability.

A supplemental mathematical derivation is in
[`lq-strong-bound-handoff-2026-11-13.md`](../reviews/lq-strong-bound-handoff-2026-11-13.md)
(non-blind AI review; not a Lean proof). It supplies the non-circular moment bootstrap, the
orthogonal Brownian local-error split, and an explicit constant valid for every `N ≥ 1`.
It also gives the direct decoupling argument without the closed formula for the mean, and a
lemma-by-lemma Lean handoff. The strong-bound theorem remains to be implemented and checked.

What remains is `LqStrongBound` for every solution of (5.1) with `c_g ≥ 0`. It quantifies over
every solution and every `c_g ≥ 0`, so it needs, in this order:

(a) `lq_decouple` for `c_g ≥ 0` (`Y_t = η_t X_t + ξ_t` a.s. for each `t`; another work stream).
With it the `Y` part of the bound is `η_{t_i}² 𝔼|e_i|²`, `e_i = X_{t_i} - X^MS_i`, and
`|η| ≤ c_α√(c_x/c_α) + c_g` on `[0, T]` (denominator `≥ 2c_α√(c_x/c_α)`).

(b) Deterministic regularity on `[0, T]`: `η` is Lipschitz (a Möbius map of
`E_t = e^{2k(T-t)}`, `k = √(c_x/c_α)`; `|η(E) - η(E')| ≤ |c_α²k² - c_g²| |E - E'| / (2 c_α k)`);
`ξ_t = (h̄/c_α) e^{G_t/c_α} ∫_t^T m_s e^{-G_s/c_α} ds`, `G_t = ∫_0^t η`, is Lipschitz once `m` is
bounded and measurable on `[0, T]`. `m` is measurable from `InM2.measurable` (Fubini) and bounded
by `(sup_r 𝔼 Y_r²)^{1/2}`.

(c) Moments: `InM2` gives only `∫_0^T 𝔼|Y_r|² dr < ∞`, not a supremum. The forward equation
(with `∫ σ dW = σ W_t`, `itoIntegral_oneMat_const`) gives
`𝔼 X_r² ≤ 3(x_0² + (T/c_α²) ∫_0^T 𝔼 Y² + σ² T)` for all `r`, then (a) bounds `sup_r 𝔼 Y_r²`.

(d) The error recursion, pathwise for a.e. `ω` (Fubini on the set where (a) or the forward
equation fails at `r`, from joint measurability of `X`, `Y`, `contW`): with
`D_r = x_0 - (1/c_α)∫_0^r Y`, `X̃ = D + σ W`, `a_i = 1 - τ η_{t_i}/c_α`,
`e_{i+1} = a_i e_i + s_i + n_i`,
`s_i = -(1/c_α)∫_{t_i}^{t_{i+1}} ((η_r - η_{t_i}) X̃_r + η_{t_i}(D_r - D_{t_i}) + ξ_r - ξ_{t_i}) dr`,
`n_i = -(σ η_{t_i}/c_α) ∫_{t_i}^{t_{i+1}} (W_r - W_{t_i}) dr`.
Then `𝔼 s_i² ≤ K τ⁴` (Cauchy–Schwarz in `r`, Tonelli, (b), (c)), `𝔼 n_i² ≤ K τ³`, and
`𝔼[e_i n_i] = 0` (`e_i` is `𝓕_{t_i}`-measurable; Fubini and
`integral_mul_increment_eq_zero`). This orthogonality is what gives order one: without it the
sum of the `n_i` is only `O(N^{-1/2})`. So
`𝔼 e_{i+1}² ≤ a_i²(1 + τ) 𝔼 e_i² + K' τ³`, and the discrete Gronwall inequality gives
`𝔼 e_i² ≤ K'' τ²`.

The orchestrator suggested an `O(N^{-1})` corrected clause. With `C` after the family that clause
is false for families that grow with `N` (the remainder is `2ε_N √rhs + ε_N²`), and with `C`
before the family it is false for unbounded families; the relative form is the one that holds
uniformly, and it gives `O(N^{-1})` for every family with bounded `rhs`.

## The solution claims: done and remaining

Proved (axioms `propext`, `Classical.choice`, `Quot.sound`; not reviewed), in
`MVFBSDEContinuous/Acceptance/Section5Solutions.lean`:

- `lq_decouple_nonneg_cg`, `lq_mean_Y_nonneg_cg`, `lq_Z_nonneg_cg`: the types of `lq_decouple`,
  `lq_mean_Y`, `lq_Z` with `0 ≤ c_g` inserted after the positivity hypotheses. The printed
  clauses quantify over every real `c_g` and stay without `accept`: for `c_g < 0` the
  denominators of `η`, `η̄` can vanish inside `[0, T]` and the claims are open there. A clause
  `..._nonneg_cg` in `PaperSpec/Section5.lean` (the orchestrator's decision) would be accepted
  by these theorems as they stand. `MVFBSDE.lq_decouple_of_cg_nonneg` (in
  `Examples5/LQGeneral.lean`) is the same decoupling for one solution.
- `cs_reduction` (accept set in `claims.json`).
- `cs_3d_Y2`: the first conjunct of `cs_3d` (`Y² = a(V - 𝔼V)`); `cs_3d` itself is not accepted.

Route used (no Itô formula, no FBSDE uniqueness theorem): for `A ∈ 𝓕_t` the functions
`𝔼[1_A X_u]`, `𝔼[1_A Y_u]` on `[t, T]` solve the integral equations of (1.1) with the Itô
integrals removed (`SolvesMVFBSDE.setIntegral_forward/backward`, `Examples5/LQGeneralTest.lean`;
the Itô integrals are martingales); the decoupling of the resulting linear two-point problem
(`linear_decouple`, `cs_linear_decouple`, `Examples5/LQGeneralODE.lean`) gives
`𝔼[1_A Y_t] = 𝔼[1_A (η_t X_t + ξ_t)]` for all `A ∈ 𝓕_t`, hence a.s. equality. The means:
`linear_mean`. The control: `ItoStep.ae_eq_of_increment_bound` (`Examples5/LQGeneralZ.lean`):
if `𝔼|M_u - M_t - ∑_l c_l(u) ΔW^l|² ≤ K(u-t)(G_u - G_t) + K(u-t)²` for a continuous
deterministic `c`, then `Z^{a·} = c` a.e. (Euler sums against the step process `c(t_{j+1})`,
lower Itô isometry, orthogonality of martingale increments, uniform continuity). For (5.1) the
bound is `lq_increment_bound` (`Examples5/LQGeneralControl.lean`).

Remaining:

- Done since: `cs_3d` (both conjuncts, `Examples5/CuckerSmaleControl.lean`), the `c_g ≥ 0`
  clauses (accepted), witnesses for `cs_reduction` and `cs_3d`.
- `cs_reduction_converse`: started in `Examples5/CuckerSmaleConverse.lean`. Done: the key step,
  `ae_eq_condExp_setIntegral` (for `U` square integrable on `Ω × [0, t]` with every `U_s`
  `𝓜`-measurable, `∫_0^t U = 𝔼[∫_0^t U | 𝓜]` a.s.). Remaining, in order: (a) a function a.e.
  equal to an `𝓕_t`-measurable one is `𝓕_t`-measurable (`measurableSet_augFiltration_of_null`
  for `{f ≠ g}` and its measurable subsets, then `𝓕.mono`); (b) define
  `X_t = pairVec (x_0 + toLp (j ↦ ∫_{[0,t]} V^j)) V_t`, `Y = pairVec 0 Y²`, `Z` = the block matrix
  with zero upper block (continuous linear maps, so `InM2.map`/`IsItoIntegrand.map`); joint
  measurability of `(ω, t) ↦ ∫_{[0,t]} V` from `StronglyMeasurable.integral_prod_right` on
  `(Ω × ℝ) × ℝ`; (c) the upper rows of `∫ Z dW` and of `∫ csDiffusion σ dW` vanish a.s. (an
  `fstHalf` version of `sndHalf_itoIntegral` and `itoIntegral_ae_zero`); (d) the equations by
  halves, reusing `csGenerator_b_sndHalf`, `csGenerator_f_sndHalf` and the first-half lemmas of
  `CuckerSmaleY1.lean`, as in `cs_reduction_solves` read backwards.
- Witnesses for `cs_reduction`, `cs_3d`: a solution of (5.8) with `β = 0` (the review's §3, or
  `σ = 0` and deterministic `v_0`).

Classification of the printed arguments (lines 3308–3338, 3992–4013): the derivations are
cited or omitted (routine justification omitted); they hold for `c_g ≥ 0`, where the
denominators do not vanish; the paper states no condition on `c_g` (gap: missing hypothesis, or
an implicit `c_g ≥ 0`, for the explicit formulas). The reduction is correct as stated once
`Y¹_T = 0` is read for the printed `Y²_T = 0` (typo, READINGS row 72).

## The solution claims: the earlier plan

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
