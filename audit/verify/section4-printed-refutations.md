# verify4: adversarial check of the "printed, no adaptedness" refutations (Lemma A.2, Section 4)

Interpretations below are mine. Line numbers refer to arXiv v3 LaTeX
(`.machinechecked/sources/RSZ/mft_fbsde_revision.tex`). Kernel correctness of the Lean proofs is
taken as given; only correspondence is examined. No `lake` run.

## 0. The one reading that saves every clause (applies to all eight)

(H.1) (lines 919-1011) asks the coefficients to be "measurable functions" of
`(ω, t, x, y, z, μ)`; nowhere does a statement require them to be adapted. But:

- the proofs invoke "the adaptedness of coefficients" as if assumed (line 1785, proof of
  Thm 3.2; line 4487, proof of Lemma A.2);
- (H.1)(3) puts `b(·,·,0,δ₀)`, `σ(·,·,0,δ₀)`, `f(·,·,0,δ₀)` in `ℳ²(0,T)`, which line 806 defines
  as `𝔽`-adapted processes: adaptedness of the zero section is printed;
- "possibly random functions" (line 862) in the BSDE literature normally means progressively
  measurable for each fixed state.

So a reader can hold that adaptedness is a standing convention. Under that reading none of the
eight is refuted (the project's `_adapted` clauses carry it). Against the **literal** text, which
states no such condition and which the zero-section clause even makes look deliberate
(why restrict the zero section only if adaptedness is assumed?), the refutations stand.
Verdict class for all eight: **confirmed under the literal reading only**; the literal reading is
the printed one, so "refutes the printed clause" is correct, provided every status line says
the adapted reading is untouched.

## 1. Lemma A.2, `lemma_stab_a_priori_exp_uniform` — valid (modulo a routine driver bridge)

Printed (lines 4199-4290): `C_{(G,β₁,β₂,L)}` depends only on `G, β₁, β₂, L`; everything else
(`N, λ₀`, sources, both solutions, `ε₁, ε₂, ε₃`) is quantified after. Encoding
(`MVFBSDE/PaperSpec/AppendixA.lean:33`) has `∀ n m G β₁ β₂ L, ∃ C` then everything else,
including `α` and `T`. Correct order. Even a weaker reading (C may also depend on T, d, the
generators, W) is refuted, because the refutation needs only `C τ_p ≤ 1/4` with the grid chosen
after C. A reading with C depending on N is not reasonable (the lemma is used in Prop 2.1 with N
large).

Instance check (by hand): `G = 1`, `b = -y`, `σ = -z + c y`, `f = x`, `g = x`, `|c| ≤ 1`:
`⟨δb,δy⟩ + ⟨δσ,δz⟩ - ⟨δf,δx⟩ = -δy² - δz² + c δy δz - δx² ≤ -(1/2)(δy²+δz²) - δx²`, so
`β₁ = β₂ = 1/2` hold (β₂ ≤ 1); `g`: `α = 1`; Lipschitz `L = 2`; zero section 0. With
`ΔW = ±√τ` and `c ΔW = w |ΔW|`, the scheme is a deterministic two-point linear recursion, so a
deterministic nonzero solution with `X_0 = 0`, `Z = M = 0` is plausible; the Lean proves it.
The left side `x_p² + Q/2` vs the right side `≤ x_p²/2 + Q/2`: contradiction with `x_p > 0`.
All finite sums of squares of reals: no junk.

Issue #8. (1) *Process admissibility*: the paper asks `W ∈ ℳ²(0,T;ℝ^d)` to be a martingale on
`[0,T]` (line 865); the encoding's `IsDrivingMartingale` is a grid martingale. The piecewise
constant interpolation of the sign walk is not an `𝔽`-martingale for the Brownian filtration.
Bridge (mine, unformalised): `W'_t := E[W_{t_{i+1}} | 𝓕_t]` on `[t_i, t_{i+1}]` is a
square-integrable `𝔽`-martingale with a continuous version (Brownian filtration), equal to the
walk at grid times; every quantity of Lemma A.2 reads W only at grid times, and `M = 0` makes
strong orthogonality trivial. So the gap is real in Lean but mathematically routine.
(2) *Quantifier scope*: does not arise for Lemma A.2: under any reading W, N and the generator
come after C. The covariance condition `E_i[ΔW_i ΔW_i^*] = τ_N I` (line 868), with the
"possibly piecewise-constant" W, supports W chosen per grid anyway.

## 2. The Section 4 instance (common)

- Space/filtration: completed Wiener space, augmented right-continuous Brownian filtration,
  trivial `𝓕₀`, `T = 1` (`section4_printed_setting`). Matches lines 2366-2369.
- Driver: `S.gridW` (grid values of one Brownian motion) — the paper's Section 4 driver. One field
  `c = levelSign`, one generator, one modulus, fixed before `C, N₀`
  (`Section4Printed.lean:636-649`). No per-grid choice: issue #8 does not apply here.
- (H.1)(1) as printed (lines 940-960) only sees `G δX`, `G^* δY`, `G^* δZ`. With `n = 2`,
  `m = d = 1`, `G = (1 0)` (full rank 1), `G^*δZ = (δz, 0)`, so the second row of `σ` is
  invisible; `b = -G^*y`, `σ₁ = -z` give `-|G^*δY|² - |G^*δZ|²`: `β₁ = 1`, `β₂ = 0`, and `g = 0`
  forces `α = 0`. Constraints: `m < n ⇒ β₁ > 0` ✓, `α + β₁ > 0` ✓, `β₁ + β₂ > 0` ✓. The paper
  explicitly allows `m < n` (line 945). Pointwise random check: lhs - rhs ≤ 3e-14 (equality up to
  rounding). Lipschitz: `|δσ| ≤ 2|δz| + |c||δx₂| ≤ 3|δθ|` ✓. The hidden component is in the class
  as printed; with adapted `c` it would be harmless (Peng–Wu's `m < n` case controls X by the
  forward equation, which uses `E⟨X_i, σ_i ΔW_i⟩ = 0`, i.e. adaptedness).
- clipGrowth (`n = m = d = 1`): `-δz² + c δκ δz - δx² ≤ -(3/4)δz² - (3/4)δx²` (with `|c| ≤ 1/2`),
  so `β₁ = 0`, `β₂ = 3/4`, `α = 1` ✓ (`m = n`, no extra condition).
- (H.2) (lines 2418-2428): `|σ(t)-σ(s)| = |c(t)-c(s)||κ| ≤ ω̄(|t-s|)`, `ω̄(h) = 2 sup_k 2^{-k}
  min(2, 2·64^k h)`, increasing, `ω̄(0) = 0`, `ω̄(h) = O(h^{1/6})` → continuous at 0 ✓; checked
  numerically with random signs (max ratio 0.57 over 2·10⁵ pairs). Joint measurability in
  `(ω, t, θ, μ)` proved (`section4_printed_setting`).
- Mechanism: on `π_{N_K}`, at odd `j` of the window of level K, `c(t_j) = 2^{-K} sgn(ΔB_j)`;
  coarser levels vanish after `1 - 2^{-K}`; finer ones vanish at all points of `π_{N_K}`
  (`64^{k-K} j` even). Before the window the field is anticipating but the counterexamples keep
  the multiplied state at 0. Monte Carlo: `E[c(t_j)ΔB_j] / (2^{-K}E|ΔB_j|) = 1.001 (K=1), 0.999
  (K=2)` (an adapted coefficient would give 0).
- Solution of (1.1): zero triple, `ξ₀ = 0`. The paper says "the solution" (presumes uniqueness).
  In the paper's sense (`ℳ²`, Itô integrals of adapted integrands) it is unique here: `f = g = 0`
  force `Y = Z = 0`, then `X₁ = 0`, and `c κ(X₂)` adapted with `c(t)` non-`𝓕_t`-measurable on a
  set of full Lebesgue measure in `[1/2,1)` forces `X₂ = 0`. So "∀ solutions" (encoding) vs "the
  solution" (paper) makes no difference. `R_π = 0`, `Z̄ = 0`.
- Junk: estimator, errors are `lintegral`s of finite second moments; `ω̄ ≤ 4`; `T/N` with
  `N ≥ 1`; no measure argument used. No junk value of Lean drives any inequality.

## 3. Theorem 4.2, `efficient_T` — valid (literal reading)
Quantifiers (lines 2725-2760, encoding `Section4.lean:137`): data, `ω̄`, solution, then `C`,
then `N₀`, then every triple of `𝒮_N^0`. ✓. Triple `X̂ = (0, x̂)`, `x̂` jumps to 1 at
`j₀ = N - 32^K`, then follows `c κ(x̂) ΔB` exactly: adapted, L², `M = 0` ✓. Estimator (line
495-521): forward cumulative residual is 1 after `j₀`, all else 0, so `ℰ_π = 1` (MC: 1.0).
`ERR ≥ E x̂_{N-1}² ≥ (1 + 2^{K-2}√(2/π))²` (MC: 1.97 vs 1.957 at K=1; 3.232 vs 3.232 at K=2);
RHS `≤ 17C`. Growth is only like `4^K`, but unbounded. ✓

## 4. Theorem 4.2 last sentence, `a_posterior_conts_errGrid` — valid
Refuted through its first conjunct (`ERR_π ≤ C(…+ℰ_π)`), same instance: `ERR_π ≥ E|X_{N-1} -
X̂_{N-1}|²` at a grid time. The encoding as a conjunction is the printed "the same estimates also
hold"; refuting one conjunct refutes the sentence. ✓

## 5. Corollary 4.3, `deep_bsde` — valid
Families `𝒴_N = {0}`, `𝒵_{N,i} = {√N 1{i = kick N}}` fixed before C (the paper's `𝒞` is indexed
by N implicitly; "functions in 𝒞 of linear growth" per function ✓). Terminal loss
`E N ΔB_{j₀}² = 1` (MC 0.997, 0.987); error grows (MC 3.81, 4.10, lower bound `(2^{K-2} E min(|G|,1) E|G|)²`).
Possible objection: the families are not of linear growth *uniformly* in N (constant `√N`). The
paper does not ask uniformity; moreover (my estimate, unformalised) the bounded family `z = 1`
also works: the kick `ΔB_{j₀} ≈ 8^{-K}` grows multiplicatively by `≈ exp(2^{K-2}·0.8)` and
saturates, then grows linearly, while the loss is `τ_N → 0`. So not a straw man.

## 6. `deep_bsde_constant_dependence` — valid
C fixed after `T, α, β₁, β₂, L` and spectral norms (`‖G‖ = 1`, `‖(GG^*)^{-1}G‖ = 1`), before
everything else; weaker than `deep_bsde` in what C may depend on is not the case — it is
*stronger* (C earlier), and is implied false by §5 anyway. ✓

## 7. Remark 4.3, `rmk43_euler` — valid
Printed (lines 3150-3170): "for any given `(y₀,z) ∈ 𝒞`" … "≤ C{…}", no threshold; C is the
paper's generic constant. Encoding: C after families, before N, for every `N ≥ 1`, against every
solution of (2.1). Against the zero solution of (2.1) (coefficients vanish at 0) the RHS is
`C·1`, LHS grows. The refutation picks K after C with no lower bound on N needed, but can take K
arbitrarily large, so a "for all large N" reading is also refuted. A reading with C depending on N
or on the chosen `(y₀,z)` would make the display empty, so it is not reasonable. ✓

## 8. Remark 4.3, `rmk43_loss` — valid
clipGrowth, singleton families. After the kick `X̂ = -√NΔB_{j₀}`, `Ŷ = √NΔB_{j₀}`, `X̂` keeps
its sign and `|X̂|` grows by `2^{-K} min(|X̂|,1)|ΔB|`; `Ŷ_N - X̂_N` has `|·| ≥ |X̂_N|`. MC terminal
loss = estimator: 8.25 (K=1), 8.68 (K=2), vs the right side `C(ω̄² + 0 + 1)`. Refuted via the
second conjunct; the first (equality of infima) holds here (Euler output has zero residuals). ✓

## 9. Assumptions the constructions break
Only the unprinted one: adaptedness of the coefficients (σ reads the future Brownian sign). Also
note the paper's own claim (line 2400) that (1.1) is uniquely solvable under (H.1) alone is false
for non-adapted coefficients in general (the Itô integral of `σ(Θ)` is undefined), which is
further support for the convention reading of §0; it is harmless here because `ξ₀ = 0`.

## Numerical check
`scripts/levelsign_mc.py` (this directory): exact re-implementation of `c` from its definition
on `π_{64^K}`, K = 1 (2·10⁵ paths) and K = 2 (4000 paths). Output summarised above.
