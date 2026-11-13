# Printed proof steps of Appendix A: a reading

The 47 inventory units with scope `proof-step` whose id has second component `appA` or `appA2`
(arXiv v3, lines 4302–6077): the proofs of Lemma A.2, Proposition 2.1, Lemma 2.3, Lemma A.3 and
Proposition 4.1. Each step was read in the context of its proof against the arXiv v3 source;
the verdicts and every restatement are the reader's own. This is a reading by an AI model of the
author's family, not a human review and not a MachineChecked review marker. Line numbers are
those of `mft_fbsde_revision.tex`.

Verdicts: **holds** (with the paper's justification or a routine one); **holds-with-gap** (true,
but the printed justification is missing or wrong; the correct one is given); **false** (a
concrete counterexample or the exact failure); **depends** (true only under an assumption the
paper does not state).

## Summary

| verdict | Lemma A.2 | Prop. 2.1 | Lemma 2.3 | Lemma A.3 / Prop. 4.1 | total |
|---|---|---|---|---|---|
| holds | 11 | 13 | 7 | 2 | 33 |
| holds-with-gap | 1 | 2 | 0 | 3 | 6 |
| depends | 3 | 2 | 0 | 1 | 6 |
| false | 0 | 0 | 0 | 2 | 2 |
| not checked | 0 | 0 | 0 | 0 | 0 |
| **total** | 15 | 17 | 7 | 8 | **47** |

**False.**

- `RSZ:appA2:Sigma_i2-young` (line 5707): the second moment of `∫(Z − Z^π_i) dW − ΔM^π_i` is
  written as the sum of the two second moments. The cross term does not vanish: the example E
  below has it equal to `−2c` with `c > 0` at the last step, for every `N`. Repair: an upper
  bound by twice the sum, so (A.24) survives with a factor 2.
- `RSZ:appA2:deltaY-identity` (line 5926): the backward energy identity drops the same cross
  term, on the side being bounded, and has coefficient 1 where the expansion gives 2 on the
  term `𝔼⟨∫(f − f^π) dt, ∫(Z − Z^π) dW − ΔM^π⟩`. In example E at `i = N − 1` the printed left
  side exceeds the printed right side by `2c + τ³/3 > 0`; at `N = 1`, `T = 1` the printed
  identity reads `0.3656 = 0`. Its conclusion (A.28) survives with other constants by the
  repair of `audit/notes/prop41-proof.md` (compare `ΔM^π` with `∫(Z − Z̄) dW`), which the paper
  does not give.

**Depends** (each on the adaptedness of the coefficients at every argument, i.e. `φ(t_i, ·)`
`𝓕_{t_i}`-measurable, which (H.1) asks only at `(0, δ₀)`; `audit/FINDINGS.md` item 1; the paper
cites it at line 4487):

- `RSZ:appA:lemA2:E-Phi-zero`: both generators (`b, σ, f` and `b̄, σ̄, f̄`).
- `RSZ:appA:lemA2:cond-covariance-trace`: `σ`.
- `RSZ:appA:lemA2:E-increment`: `σ` and `σ̄` (and the previous two steps).
- `RSZ:appA:stab:forward-CS`: `σ` and `σ̄` (discrete Itô isometry).
- `RSZ:appA:stab:Y-energy`: `f` and `f̄`.
- `RSZ:appA2:zero-mean-Zbar`: `σ` (also a typo: `G^*` is missing in the inner product).

**Holds-with-gap**: `RSZ:appA:lemA2:lambda-monotone` (read literally, with `−f^λ`, false when
`β₂ > 0`: a sign typo, the next display uses the right inequality), `RSZ:appA:stab:K1`,
`RSZ:appA:stab:case2-lemmaA2`, `RSZ:appA2:deltaY-cross`, `RSZ:appA2:case1`, `RSZ:appA2:case2`.

**Lemma A.3 as printed.** Of its printed steps in this assignment, the zero-mean step depends on
adaptedness, the step at line 5707 is false as an equality (repaired by a factor 2), and the
assembly is correct arithmetic. With (A.20) dropping the product `⟨∫G(σ(t) − σ^π(t_i)) dW,
−ΔM^π_i⟩` (FINDINGS item 6; that unit, `RSZ:eq:DeltaGXY_N_conts`, is outside this assignment;
see the last section), the printed proof does not establish Lemma A.3. This reading neither
proves nor refutes the lemma as printed. In example E that product vanishes (`σ` is constant),
so E does not refute it. Proposition 4.1 itself is proved in Lean, with adapted coefficients,
by another route (`MVFBSDE.Acceptance.time_error_adapted`).

### Example E (synthetic data for the two false steps; the reader's construction)

`d = n = m = 1`, `G = 1`, `T > 0`, Brownian `W` with its augmented filtration, `ξ₀ = 0`,
`b = 0`, `σ = 1`, `f(x) = x`, `g(x) = x + ½ sin x`. (H.1)(1) holds with `α = ½`, `β₁ = 0`,
`β₂ = 1` (the case `m = n` with `α, β₂ > 0`); (H.1)(2) with `L = 3/2`; (H.1)(3); (H.2) with
`ω̄ = 0`; the coefficients are deterministic. The scheme has a unique solution for every `N`, with
`X^π_i = W_{t_i}`, and `Z_t = ∂_x u(t, W_t) = 1 + (T − t) + ½ e^{−(T−t)/2} cos W_t`.
On the last step `[a, T]`, `a = T − τ`: `Y^π_N = g(W_T)`, so `ΔM^π_{N−1} = g(W_T) −
𝔼_a g(W_T) − Z^π_{N−1} ΔW_{N−1}`, and with `v(s, x) = x + ½ e^{−(T−s)/2} sin x` (so
`g(W_T) = 𝔼_a g(W_T) + ∫_a^T ∂_x v(s, W_s) dW_s`) the cross term is

`c := 𝔼⟨∫_a^T (Z − Z^π_{N−1}) dW, ΔM^π_{N−1}⟩ = 𝔼∫_a^T (∂_x v(s, W_s) − Z^π_{N−1})² ds > 0`,

because `𝔼 ∂_x v(s, W_s) = 1 + ½ e^{−T/2}` does not depend on `s` (so the deterministic part
`T − s` contributes 0) and `∂_x v(s, W_s)` is not constant on the step. At `N = 1`, `T = 1`,
`c = ¼ e^{−1}(sinh 1 − 1) ≈ 0.0161`; there `∫(Z − Z^π) dW − ΔM^π = ∫_0^1 W_s ds` exactly, so the
true second moment is `1/3` against the printed `0.3656`. Also `F := ∫_a^T (f(t) − f^π(a)) dt =
∫_a^T (T − s) dW_s`, so `𝔼⟨F, ∫(Z − Z^π) dW − ΔM^π⟩ = τ³/3`. Numerical support (Gauss–Hermite
quadrature, kept outside the repository): `c ≈ 1.61·10⁻², 2.69·10⁻³, 2.00·10⁻⁴, 1.30·10⁻⁵` for
`N = 1, 4, 16, 64`, `T = 1`.

## Lemma A.2 (lines 4302–4730)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:appA:lemA2:product-rule` | 4345–4385 | holds | Discrete product rule for `⟨GδX, δY⟩`, then the four products of the drift/noise parts of the two increments; every product is accounted for. | `integral_inner_step`, `integral_inner_G_step` |
| `RSZ:appA:lemA2:add-subtract` | 4386–4422 | holds | Pure algebra: each difference of the λ-coefficients split as `δh^{λ₀} + (ĥ^{λ₀} − h̄^{λ₀})`. | `integral_inner_step` |
| `RSZ:appA:lemA2:Phi-Psi-Sigma` | 4423–4478 | holds | Checked term by term: the three main terms plus `Φ_i, Ψ_i, Σ_i` reproduce the previous display exactly. | `integral_inner_step` |
| `RSZ:appA:lemA2:orthogonality` | 4480–4486 | holds | Strong orthogonality (`MW^*` a martingale) and the martingale property of `M` and `W` give `𝔼_i[ΔM ΔW^*] = 0`; linear in `M`, so it passes to `δM`. | `condExp_outer_increment_eq_zero` |
| `RSZ:appA:lemA2:E-Phi-zero` | 4487–4490 | depends | Each term of `Φ_i` has an `𝓕_{t_i}`-measurable factor against `ΔW_i`, `ΔδM_i` or their outer product only if `b, σ, f` and `b̄, σ̄, f̄` are adapted at every argument, which (H.1) and (H.1)(3) do not state. Also needs the cross terms integrable (Cauchy–Schwarz with `𝔼_i|HΔW|² = τ|H|²`). | `integral_inner_eq_zero_of_condExp` |
| `RSZ:appA:lemA2:cond-covariance-trace` | 4491–4499 | depends | The trace identity and `𝔼_i[ΔWΔW^*] = τI` are right; pulling `Gδσ^{λ₀}(t_i)` out of `𝔼_i` needs `σ(t_i, ·)` `𝓕_{t_i}`-measurable. | `integral_inner_step` |
| `RSZ:appA:lemA2:E-increment` | 4500–4541 | depends | Correct given the two previous steps; the third term of `𝔼[Ψ_i]` needs `σ̂ − σ̄` adapted (both generators). The λ-parts cancel, leaving `λ₀(ĥ − h̄)`, as printed. | `integral_inner_step` |
| `RSZ:appA:lemA2:lambda-monotone` | 4547–4550 | holds-with-gap | The convex combination of (H.1)(1) and the linear coefficients (which give equality) satisfies (H.1)(1) with the same constants for the triple `(b^λ, σ^λ, f^λ)`. As printed, with `−f^λ`, the claim is false at `λ = 0` when `β₂ > 0` (it yields `+β₂|GδX|²`); a sign typo. `λ₀ = 1` is (H.1)(1) itself. | `integral_lambda_monotone` |
| `RSZ:appA:lemA2:summed` | 4551–4579 | holds | Telescoping and (H.1)(1) at `(Θ_i, Θ̄_i)` with their laws. Typo: the `Ψ, Σ` terms stand outside the sum in the first line. | `integral_lambda_monotone`, `Fin.sum_succ_sub_castSucc` |
| `RSZ:appA:lemA2:terminal` | 4580–4627 | holds | The terminal value splits; monotonicity of `g^{λ₀}` gives the factor `1 − λ₀ + λ₀α`, and the linear parts cancel in `g^{λ₀} − ḡ^{λ₀}`. | `hterm`, `hIN` (in `stabAprioriEstimate_of_adapted`) |
| `RSZ:appA:lemA2:min` | 4628–4632 | holds | A convex combination of `1` and `α` is at least `min{1, α}`. | `hreal` |
| `RSZ:appA:lemA2:young` | 4628–4683 | holds | Young `⟨u, v⟩ ≤ ε|u|² + |v|²/(4ε)` on the initial, terminal and three `Ψ` terms with the weights printed. | `inner_le_young`, `step_integrand_le` |
| `RSZ:appA:lemA2:Sigma-bound` | 4679–4707 | holds | `⟨Gu, −v⟩ ≤ ½(|Gu|² + |v|²)` and `|a + b|² ≤ 2|a|² + 2|b|²` give the four terms with coefficient 1. | `step_integrand_le`, `integral_drift_sq_le` |
| `RSZ:appA:lemA2:lipschitz-delta` | 4708–4721 | holds | `(a + b)² ≤ 2a² + 2b²`, the Lipschitz bound and `𝒲₂² ≤ 𝔼|·|²` give `8λ₀²L²`. Typos `‖δY|`, `‖δX|`. | `lipschitz_diff_bound` |
| `RSZ:appA:lemA2:conclude` | 4722–4729 | holds | Adding the `Σ_i` bound to the Young estimate gives the lemma's display, the `τ` and `τ‖G‖²` weights and the `Cτ²` term included. | `step_bound`, `stabAprioriEstimate_of_adapted` |

## Proposition 2.1 (lines 4738–5206)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:appA:stab:forward-CS` | 4768–4792 | depends | `|a + b + c|² ≤ 3(…)` and Cauchy–Schwarz with `(i + 1)τ ≤ T` are right; the discrete Itô isometry for `∑ B_j ΔW_j` needs `B_j` `𝓕_{t_j}`-measurable, i.e. `σ` and `σ̄` adapted. | `Setting.forward_step`, `Setting.forward_bound` |
| `RSZ:appA:stab:Y-square-expansion` | 4831–4853 | holds | `|y'|² − |y|² = ⟨2y + Δ, Δ⟩` expanded with `Δ = −Fτ + Q + R`; checked term by term. | `integral_norm_add_mulVec_add_sq` |
| `RSZ:appA:stab:Y-energy` | 4854–4865 | depends | `𝔼|δZΔW|² = τ𝔼|δZ|²` and `𝔼⟨ΔδM, δZΔW⟩ = 0` are right; the terms with `F = f^{λ₀} − f̄^{λ₀} + δγ` vanish only if `f` and `f̄` are adapted. | `integral_norm_add_mulVec_add_sq`, `Setting.backward_step` |
| `RSZ:appA:stab:F-bound` | 4903–4923 | holds | `|a + b|² ≤ 2(…)`, Lipschitz with `𝒲₂² ≤ 𝔼|·|²`, and `f̂^{λ₀} − f̄^{λ₀} = λ₀(f̂ − f̄)`. | `Setting.backward_step` |
| `RSZ:appA:stab:Y-young` | 4924–4957 | holds | `2τ⟨δY, F⟩ ≤ τ|δY|²/ε + ετ|F|²`, and `−τ²|F|² ≤ τ²|F|²` (crude but true); then the F-bound and `|δΘ|² = |δX|² + |δY|² + |δZ|²`. | `Setting.backward_step`, `bwd_scalar` |
| `RSZ:appA:stab:K1` | 4958–4978 | holds-with-gap | Absorbing `(1/ε + C(ε + τ))τ𝔼|δY_i|²` and `C(ε + τ)∑𝔼|δZ_j|²τ` into the left side halves its coefficients, so `𝔼|δY_N|²` should carry a factor (2), not 1; harmless, the next step multiplies by `C`. "`K₁` depends only on `T, L`" needs `β₂‖G‖ ≤ 2L`, a consequence of (H.1) the paper does not state. | `Setting.backward_step`, `MVFBSDE.beta₂_mul_specNorm_le` |
| `RSZ:appA:stab:case-split` | 5004–5012 | holds | If `m = n` and `β₁ = 0`, then `α + β₁ > 0` and `β₁ + β₂ > 0` force `α, β₂ > 0`. | `Stab.exists_step_const` |
| `RSZ:appA:stab:case1-norm` | 5014–5021 | holds | `G` has rank `m ≤ n`, so `G^*` is injective and `x ↦ |G^*x|` is a norm on `ℝ^{m×m'}`, column by column with a constant independent of `m'`. | `exists_lower_bound_Gt`, `Mat.lower_bound_leftMul` |
| `RSZ:appA:stab:case1-lemmaA2` | 5019–5063 | holds | Lemma A.2 with `ε₃ = β₁/2`: subtract, drop the nonnegative `α, β₂` terms, apply the norm bound, and rename `ε₁, ε₂`; the weights `C(1/ε₂ + τ)`, `C(1 + τ)`, `C` follow. | `stab_case_one`, `Setting.bound_case_one` |
| `RSZ:appA:stab:K2` | 5064–5070 | holds | For `Cτ ≤ ½` the `δY, δZ` parts of the `τ²` term are absorbed into the left side, at the cost of a factor 2 in the other constants (and in `ε₁, ε₂`, which are arbitrary). | `stab_case_one` |
| `RSZ:appA:stab:case1-drop-tau2` | 5102–5109 | holds | `∑_{i<N} τ² = Tτ`, so the term is at most `CTτ` times the supremum, absorbed for `CTτ ≤ ½`; the supremum is finite. | `stab_case_one` |
| `RSZ:appA:stab:case1-conclude` | 5110–5113 | holds | Substituting into (`eq:deltaYZ_stab`) and using `𝔼|G^*δY₀|² ≤ ‖G‖² max 𝔼|δY_i|²`, a small `ε₁` absorbs that term; the bound on `δX` then follows. | `Setting.bound_case_one` |
| `RSZ:appA:stab:case2-norm` | 5116–5119 | holds | `G` has rank `n ≤ m`, so it is injective and `x ↦ |Gx|` is a norm on `ℝ^{n×m'}`. | `exists_lower_bound_G`, `Mat.lower_bound_leftMul` |
| `RSZ:appA:stab:case2-lemmaA2` | 5116–5169 | holds-with-gap | Lemma A.2 with `ε₂ = min{1, α, β₂}/2` gives the left side. The drift weight `1/(4ε₃) + τ‖G‖²` is at most `C/ε₃` only for `ε₃` below a constant (e.g. `ε₃ ≤ 1` with `C ≥ ¼ + T‖G‖²`), not for every `ε₃ > 0` as printed; the display is used only for small `ε₃`. | `stab_case_two`, `Setting.bound_case_two` |
| `RSZ:appA:stab:case2-drop-tau2` | 5166–5167 | holds | `Cτ∑𝔼|δX_i|²τ` is absorbed into the left side for `Cτ ≤ ½`. | `stab_case_two` |
| `RSZ:appA:stab:case2-YZM` | 5168–5197 | holds | Substituting into (`eq:deltaYZ_stab`); the `ε₃` terms and the remaining `τ²` terms are bounded by `max𝔼|δY|²` and `∑𝔼|δZ|²τ` and absorbed for small `ε₃` and `τ`. | `Setting.bound_case_two` |
| `RSZ:appA:stab:case2-conclude` | 5198–5205 | holds | A small `ε₁` absorbs `𝔼|G^*δY₀|²`; (`eq:deltaX_stab`) then bounds `sup 𝔼|δX_i|²`. | `Setting.bound_case_two` |

## Lemma 2.3 (lines 5211–5418)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:appA:linex:GGT-posdef` | 5217–5218 | holds | Rank `m` gives `GG^*` symmetric positive definite. | `Riccati.posSemidef_mul_transpose` |
| `RSZ:appA:linex:well-defined-n>m` | 5315–5318 | holds | `P_{i+1}K` is symmetric positive definite (commuting factors), so `I + β₁P_{i+1}K` is invertible; `X̃` is explicit forward, every process adapted and square integrable; the forward and terminal equations hold by construction. `Z̃` correctly has no factor `τ`. | `Binv_spec`, `Zs_memL2`, `Xs_memL2`, `Ys_memL2`, `Ms_memL2` |
| `RSZ:appA:linex:Y-increment` | 5319–5321 | holds | `P_{i+1}X̃_{i+1} − P_iX̃_i = (P_{i+1} − P_i)X̃_i + P_{i+1}ΔX̃_i`. | `backward_step_identity` |
| `RSZ:appA:linex:backward-n>m` | 5322–5329 | holds | Checked: the `β₁P_{i+1}KP_iX̃_i` and `β₁P_{i+1}Kp_i` terms cancel, the `dt` part is `−(β₂X̃_i + γ_i)τ`, the `ΔW` part is `Z̃_i` by its definition. | `backward_step_identity`, `sol_solvesLambda` |
| `RSZ:appA:linex:GTG-posdef` | 5332–5333 | holds | Rank `n` gives `G^*G` symmetric positive definite. | `Riccati.κ_nonneg` |
| `RSZ:appA:linex:barY-existence` | 5369–5371 | holds | Driver free of `Ȳ`: `Ȳ_i` is a conditional mean, then `Z̄_i = τ⁻¹𝔼_i[Ȳ_{i+1}ΔW_i^*]` and the remainder is orthogonal to `ΔW`; routine. | not needed (no reduction to a square system) |
| `RSZ:appA:linex:backward-m>n` | 5413–5417 | holds | Same cancellation with `P_N = K`: `dt` part `−(β₂KX̃ + G^*γ)τ`, `ΔW` part `Z̃_i`, terminal `KX̃_N + G^*η`. (The preceding positivity of `P_i` needs `P_i` to commute with `K`; outside this unit, `audit/notes/lem23-proof.md` item 1.) | `backward_step_identity`, `sol_solvesLambda` |

## Lemma A.3 and Proposition 4.1 (lines 5491–6077)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:appA2:zero-mean-Zbar` | 5632–5636 | depends | True for `⟨G^*(Z_t − Z̄_i), δσ(t_i)⟩` (typo: `G^*` missing): `τZ̄_i = 𝔼_i∫Z dt`, Fubini, and `δσ(t_i)` `𝓕_{t_i}`-measurable, which needs `σ(t_i, ·)` adapted. | none (printed route not formalised) |
| `RSZ:appA2:Sigma_i2-young` | 5677–5718 | false | Dropping the `δb(t_i)` part uses `δb(t_i) ∈ L²(𝓕_{t_i})` (adaptedness of `b`), and Young with `τ^{±1/2}` is right; but the equality at line 5707 drops `−2𝔼⟨∫(Z − Z̄_i) dW, ΔM^π_i⟩`, which is `−2c ≠ 0` in example E at `i = N − 1`. Repair: `≤ 2(…)`; (A.24) holds with a factor 2. | none |
| `RSZ:appA2:lemmaA3-assembly` | 5837–5846 | holds | Correct arithmetic: `∑_i 𝔼∫|Θ_t − Θ̄_i|² ≤ T·(max part) + (Z part) ≤ max{T, 1}R_π`, `∑𝔼|ΔM^π_i|² = 𝔼|M^π_N|²` (orthogonal increments, `M_0 = 0`), `τ^{1/2} ≤ T^{1/2}`. It assembles (A.20)–(A.26), whose printed derivation has the gap and the false step above. | none |
| `RSZ:appA2:deltaY-identity` | 5917–5943 | false | The expansion gives `𝔼|δY_i|² + ∑𝔼|Q_j|² = 𝔼|δY_N|² + ∑𝔼⟨2δY_j − F_j, F_j⟩ + 2∑𝔼⟨F_j, Q_j⟩` with `Q_j = ∫(Z − Z^π_j) dW − ΔM^π_j`; the printed identity has coefficient 1 and replaces `𝔼|Q_j|²` by the two separate moments. In example E at `i = N − 1` its left side exceeds its right side by `2c + τ³/3`. | none (Proposition 4.1: `time_error_adapted`, another route) |
| `RSZ:appA2:deltaY-cross` | 5944–5976 | holds-with-gap | Young, Hölder, (H.1)(2) and (H.2) (not cited) bound the `F` part correctly. The bound `𝔼|Q_i|² ≤ 𝔼∫|Z − Z^π_i|² + 𝔼|ΔM^π_i|²` does not follow from the Itô isometry; `𝔼|Q_i|² ≤ 2(…)` does. Whether the printed bound fails for some admissible data is not settled here (in example E it holds, since `c > 0`). | none |
| `RSZ:appA2:Zbar-pythagoras` | 5977–5986 | holds | The cross term is `2𝔼⟨𝔼_i∫(Z − Z̄_i) dt, δZ_i⟩ = 0`, `δZ_i` being `𝓕_{t_i}`-measurable; no assumption on the coefficients. | none |
| `RSZ:appA2:case1` | 6015–6044 | holds-with-gap | The displayed consequence of Lemma A.3 (`ε₁ = β₁c²/4`, the `τ^{1/2}` terms absorbed for large `N`) and the absorption through (A.27), then (A.28), are valid; the paper defers that absorption to Proposition 2.1. The inputs Lemma A.3 and (A.28) are not established by their printed proofs (above). | none |
| `RSZ:appA2:case2` | 6045–6077 | holds-with-gap | As case 1 with `|Gx| ≥ c|x|`; absorbing `Cτ^{1/2}∑𝔼|δX_i|²τ` needs `N` large, which the display ("for all `ε > 0`") omits. Same dependence on Lemma A.3 and (A.28). | none |

## Lemma A.3: its other printed steps (outside the 47; not counted)

The units below are `eq:` units of the inventory, not in this assignment; the verdicts are given
because the assignment asks for one on Lemma A.3's printed steps. A separate agent reads Lemma
A.3 as printed in Lean; nothing here duplicates that.

| claim id | verdict | reason |
|---|---|---|
| `RSZ:eq:difference_fwd` (A.18), `RSZ:eq:difference_bwd` (A.19) | holds | Difference of (1.1) on `[t_i, t_{i+1}]` and the scheme, with `∫ c dW = cΔW_i` for `𝓕_{t_i}`-measurable `c`. |
| `RSZ:eq:DeltaGXY_N_conts` (A.20) | holds-with-gap at best | The product `𝔼⟨∫G(σ(t) − σ^π(t_i)) dW, −ΔM^π_i⟩` is dropped; its part with `σ(t) − σ̄(t_i)` need not vanish (FINDINGS item 6). Whether Lemma A.3 holds as printed is not settled by this reading. |
| `RSZ:eq:DeltaGXYZ_N_conts` (A.22) | depends | Uses the zero-mean step (adaptedness of `σ`). |
| `RSZ:eq:Psi_i_conts` (A.23) | holds | Young, (H.1)(2), (H.2), `𝒲₂(ℙ_{Θ_t}, ℙ_{Θ̄_i})² ≤ 𝔼|Θ_t − Θ̄_i|²`. |
| `RSZ:eq:Sigma_i2_conts` (A.24) | holds-with-gap | Follows from the previous step only after the factor 2 repair. |
| `RSZ:eq:Sigma_i3_conts` (A.25) | depends | Dropping the `δf(t_i)τ` part needs `f` adapted; then Young, the isometry and Hölder are right. |
| `RSZ:eq:Sigma_i1_conts` (A.26) | holds | Young, Hölder and `τ ≤ T^{1/2}τ^{1/2}`. |
