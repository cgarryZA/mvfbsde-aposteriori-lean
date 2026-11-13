## Section 4 (`MVFBSDEContinuous/PaperSpec/Section4.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers are those of the arXiv v3 source. All restatements are mine. The readings the
statements embody are rows 43–62 of `audit/READINGS.md`.

### Choices common to every proposition

- **Setting.** Each proposition quantifies, inside itself, `n, m, d > 0`, `T > 0`, a probability
  space `(Ω, P)`, a Brownian setting `S : BrownianSetting P d` (the motion, `𝓕₀` and the
  filtration `S.filtration`), `ξ₀`, the generator, the constants `G, α, β₁, β₂, L` with
  `AssumptionH1 P S.filtration T ξ₀ gen G α β₁ β₂ L`, and a modulus `ρ` (the paper's `ω̄`) with
  `TimeRegularity P T gen ρ`: the hypotheses "(H.1)–(H.2)" every Section 4 result names, in the
  setting of l. 2373–2379. The space is not asked to be complete (READINGS 43, 61) and
  `S.filtration` is the usual augmentation and equals the completion of the raw filtration by a
  Blumenthal-type theorem (`BrownianSetting.filtration_eq_completedFiltration`,
  `Filtration/Blumenthal.lean`; READINGS 45, 59): the Lean class of settings is at least the
  paper's.
- **The solution.** "Let `(X,Y,Z) ∈ ℳ²` be the solution" is read as every triple with
  `SolvesMVFBSDE S T ξ₀ gen X Y Z` (READINGS 51); existence and uniqueness are cited by the
  paper and not formalised. No pointwise moment `𝔼|X_t|² < ∞` is added (READINGS 60): every
  quantity is in `[0, ∞]`, and an infinite `R_π` or `ERR` on the right of a bound makes it hold
  trivially, as in the paper.
- **Constants.** `∃ C > 0, ∃ N₀` after all the data and the solution, then `∀ N ≥ N₀` (and
  `N ≥ 1`), then the discrete objects: the solution of (2.1) driven by `S.gridW T N` (every
  `u` with `IsSolution`, as in Section 3), the triple of `𝒮_N^0` (`InSN0` of `Tuple.ofTriple`,
  READINGS 56) or the trial. The remark on what `C` depends on (Remark 3.1's last sentence)
  is not stated here.
- **Squared quantities** in `ℝ≥0∞`; `ω̄(τ_N)²` is `ρ (ofReal τ_N) ^ 2`; `C` enters as
  `ENNReal.ofReal C`. No division, no subtraction, no empty maximum occurs; infima over the
  trial family are `⨅ c ∈ 𝒞`, `∞` when `𝒞` is empty, on both sides.
- **Adaptedness.** Where the proof route needs adapted coefficients (the Itô isometry of
  `σ(t_j, Θ̂_j, ·) − σ(t, Θ_t, ·)`, the cross terms in the Euler steps, the membership of the deep
  BSDE output in `𝒮_N^0`, and every use of Theorems 3.1 and 3.2), there is a clause "as printed"
  without it and one with `Generator.IsAdapted S.filtration T` (`corrects`). Remark 4.1 needs no
  adaptedness and has one clause.

### Proposition 4.1 (`time_error`, `time_error_adapted`)

Printed (l. 2665–2702): under (H.1)–(H.2) and for the solution, `∃ C > 0` such that for all large
`N`, the grid error of the discrete solution against the grid values of `(X, Y, Z̄)` plus
`𝔼|M^π_N|²` is at most `C(ω̄(τ_N)² + R_π)`. The left side is `errGrid … u.X u.Y u.Z` (the same
expression as `ERR_π` with `X̂ = X^π`, maximum over `i = 0..N`) plus `meanSq P (u.M (Fin.last N))`.
The printed proof (Appendix A.3, Lemma A.3) has gaps (FINDINGS 6), but the statement is proved
with adapted coefficients through Theorem 3.2 (`audit/notes/prop41-proof.md`).

### Theorem 4.2 (`a_posterior_conts`, `a_posterior_conts_adapted`; clauses below)

Printed (l. 2706–2771): one `C` for the two displays, and "the same estimates" with `ERR_π`. The
parent proposition has all four inequalities under one `C`; this equals the conjunction of the
three child claims (take the larger constant and threshold). The labels are swapped relative to
content (FINDINGS, typos): `efficient_T` is `ERR ≤ C(R + ℰ_π)`, `reliable_T` is
`ℰ_π ≤ C(R + ERR)`; the Lean names follow the labels and the docstrings say the content.
The corrected parent drops the bound by `ERR`, which is false even with adapted coefficients
(the counterexample below is deterministic), and keeps the other three.

- **`eq:efficient_T`** (`efficient_T`, `_adapted`): `errCont ≤ C(ρ² + R_π + ℰ_π)`.
- **`eq:reliable_T`** (`reliable_T`; corrected `reliable_T_errGrid_adapted`):
  `ℰ_π ≤ C(ρ² + R_π + ERR)` as printed. False: `ERR` compares the solution on `[t_i, t_{i+1}]`
  with `X̂_i, Ŷ_i` for `i < N` only, so `X̂_N, Ŷ_N` never enter it, while `ℰ_π` contains them.
  Example (FINDINGS 3): `T = 1`, `n = m = d = 1`, `ξ₀ = 0`, `b = σ = 0`, `f = x`, `g = x`; the
  solution is `X = Y = Z = 0`; the triple is zero except `X̂_N = 1`, so `ERR = R_π = 0`,
  `ω̄ = 0`, and `ℰ_π ≥ 𝔼|X̂_N − X̂_0 − 0|² = 1`. The correction is the printed "Moreover" bound
  with `ERR_π`, whose maximum runs over `i = 0..N`.
  Refuted in Lean (`MVFBSDEContinuous/Acceptance/Section4Refutations.lean`, theorems
  `reliable_T` and `a_posterior_conts`), with the linear generator of `MVFBSDE/Examples/`
  (`b = −y`, `σ = −z`, `f = x`, `g = x`, (H.1) with constants 1, continuous, deterministic,
  adapted) in place of `b = σ = 0`: along the zero triple both agree, and (H.1) is already proved
  for it. The terminal term gives `ℰ_π ≥ 𝔼|0 − g(X̂_N)|² = 1`. The space is the completion of
  LevyStochCalc's Wiener space (`completedSetting`, `𝓕₀ = ⊥`): complete
  (`Measure.completion.isComplete`), with the right-continuous augmented filtration
  (`isRightContinuous_filtration`), stated in `reliable_T_counterexample_complete`. That
  `S.filtration` equals the augmentation of `σ(W_s : s ≤ t)` without the right limit is proved
  (`Filtration/Blumenthal.lean`, READINGS 59), so the clause carries its `refute` mark; every
  object of the counterexample is deterministic in any case. `reliable_T_counterexample` gives
  the failure on every Brownian setting in dimension one, for every `C` and every `N`.
- **`sec4:thm42-errpi`** (`a_posterior_conts_errGrid`, `_adapted`): both inequalities with
  `ERR_π`.

### Corollary 4.3 (`deep_bsde`, `deep_bsde_adapted`)

Printed (l. 3090–3141). The trial family `𝒞 = 𝒴 × ∏_{i<N} 𝒵_i` is built on `π_N`, so it is a
sequence: `𝒴 : ℕ → Set (ℝ^n → ℝ^m)`, `𝒵 : ∀ N, Fin N → Set (ℝ^n → ℝ^{m×d})`, quantified before
`C` with two hypotheses: every element is measurable (`Trial.Admissible`, the passage's
"families of measurable functions") and of linear growth (the corollary's hypothesis, written
inline with `LinearGrowth`, after the reviewer's point that it does not belong to the trial
notion). Conclusion `errCont` of `(deepX, deepY, deepZ)` driven by `S.gridW T N` is at most
`C(ρ² + R_π + terminalLoss)`. Over every sequence of families the statement is equivalent to
the one over all measurable trials of linear growth.

### Remark 4.1 (`rmkR_vanishing`, `rmkR_rate_decoupling`)

Taken under Section 4's standing (H.1)–(H.2) and for a solution. Vanishing: `R_π → 0` as
`N → ∞` (`Tendsto … atTop (𝓝 0)` in `[0, ∞]`); this asserts finiteness of `R_π` for large `N`,
which is not assumed (READINGS 60). Rate: decoupling fields `U, V : ℝ → ℝ^n → Measure → ·`
with `Y_t = U(t, X_t, ℙ_{X_t})`, `Z_t = V(t, X_t, ℙ_{X_t})` a.s. for each `t ∈ [0,T]`,
`1/2`-Hölder in time uniformly and Lipschitz in `(x, μ)` uniformly in `t` (READINGS 62); then
`∃ C, N₀`, `R_π ≤ C τ_N` for `N ≥ N₀`. The cited Malliavin result (l. 2633–2637) is literature
and not stated.

### Remark 4.3 (`rmk43_euler`, `rmk43_loss`, each with `_adapted`)

Taken with Corollary 4.3's hypotheses. Euler: for every `N ≥ 1`, every trial in `𝒞_N` and every
solution `u` of (2.1), `max_{i ≤ N}(𝔼|X̂_i − X^π_i|² + 𝔼|Ŷ_i − Y^π_i|²) ≤ C(𝔼|Ŷ_0 − Y^π_0|² +
∑ 𝔼|Ẑ_i − Z^π_i|² τ_N + 𝔼|M^π_N|²)`, one `C` for all `N`. The remark prints no threshold for
this bound (its Gronwall argument holds on every grid), so the clause has none; an earlier
encoding with `∃ N₀` weakened it. The loss bound below goes through Theorem 3.2 and
Proposition 4.1, which hold for small steps, so it keeps `∃ N₀`. Loss: the equality of the two infima and
the bound of the second by `C(ρ² + R_π + inf_𝒞(𝔼|Ŷ_0 − Y_0|² + ∑ 𝔼|Ẑ_i − Z̄_i|² τ_N))`, as one
conjunction under one `C, N₀`; `Y_0` is the solution at time `0`, `Z̄_i` is `zBar` for
`S.filtration`. The equality holds for every `N` (the scheme's residuals vanish identically).

### Witnesses (`MVFBSDEContinuous/Acceptance/Section4Witnesses.lean`)

Every clause has a witness `<name>_hypotheses` (the four statements of Theorem 4.2 share
`efficient_T_hypotheses` and `efficient_T_adapted_hypotheses`, Remark 4.3's loss shares Corollary
4.3's). Each is an existential: a complete probability space (the completion of the Wiener space,
`completedSetting`, `𝓕₀ = ⊥`) with a Brownian setting in dimension one, `T = 1`, and the
hypotheses at one instance:

- **Generator** `terminalGenerator S 1`: `b = -y`, `σ = I - z`, `f = 0`, `g(ω, x, ν) = W_1(ω)`.
  (H.1) with `G = I_1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 1` (monotonicity:
  `⟨-δY, δY⟩ + ⟨-δZ, δZ⟩ = -(|δY|² + |δZ|²)`, and the terminal inequality is `0 ≤ 0`), adapted,
  (H.2) with `ω̄ = 0`, `ξ₀ = 0`. The suggested `b = σ = f = 0` or `σ` constant with `g = x` fail
  (H.1)(1): its left side is `0` while `β₁ + β₂ > 0` makes its right side negative for
  `δX = δY ≠ 0`; with `α = 0` the condition `α + β₁ > 0` forces `b` to carry `-β₁ y`, and then `Y`
  enters the drift of `X`.
- **Solution** `Y = W` (a version with continuous paths everywhere, `contW`), `Z = I`,
  `X_t = -∫_0^t W_s ds`: `Y_t =ᵐ W_t`, `𝔼|Y_t|² = t`, `Z ≠ 0`. The Itô integrals used: of
  `Z = I` (`= W_t` through LevyStochCalc's `stochasticIntegralBrownian_one`) and of
  `σ(Θ) = I - Z = 0`.
- **Discrete objects, for every `N ≥ 1`** (so for every threshold): the solution of (2.1)
  `termTuple S 1 N` (`Y_i = W_{t_i}`, `Z_i = I`, `X_i = -τ_N ∑_{j<i} W_{t_j}`, `M = 0`) for
  Proposition 4.1 and Remark 4.3's Euler bound; its triple in `𝒮_N^0` for Theorem 4.2; the trial
  family with the one trial `y₀ = 0`, `z_i = I` (measurable, linear growth, nonempty) for
  Corollary 4.3 and Remark 4.3.
- **Remark 4.1, rate**: the solution above has no decoupling field (`Y_t = W_t` is not a function
  of `X_t`), so the witness is the linear generator with `ξ₀ = e₁` and the deterministic solution
  `X_t = Y_t = e^{-t} e₁`, `Z = 0`, `𝒰(t, x, μ) = x`, `𝒱 = 0` (Hölder constant `0`, Lipschitz
  constant `1`). Nonzero, but deterministic and with `Z = 0`.

The witnesses of the printed clauses refuted (or to be refuted) are the same as those of the
corrected ones: the hypotheses do not differ.

## Remark 3.1 for the constants of Section 4 (`RSZ:rmk:constant_dependence`, clauses 3–8)

Statements in `MVFBSDEContinuous/PaperSpec/Section4.lean`; proofs and witnesses in
`MVFBSDEContinuous/Acceptance/Section4Dependence.lean`. Line numbers are those of arXiv v3.

**What the paper prints.** Remark 3.1 (l. 2138–2152) says the constant of Theorem 3.2 depends on
`T, α, β₁, β₂, L` and three spectral norms (of `G`, of `(G^*G)^{-1}G^*` when `m ≥ n`, of
`(GG^*)^{-1}G` when `n ≥ m`), in particular not explicitly on `m, n, d`, and that "similar
remarks also apply" to the constant `C` of Proposition 4.1, Theorem 4.2 and Corollary 4.3. The
footnote to Proposition 4.1 (l. 2706–2714) points back to the remark for all three.

**What the propositions say.** For each of the three results, in Remark 3.1's uniform order:
`∀ T > 0, ∀ α β₁ β₂ L κ κ₁ κ₂, ∃ C > 0`, then `∀ n m d > 0, ∀ G` with the three spectral norms
equal to `κ, κ₁, κ₂` (each of the last two only in its case), then the space, the Brownian
setting, `ξ₀`, the generator, (H.1), (adaptedness for the `_adapted` clauses), the modulus `ω̄`
with (H.2), the trial families (Corollary 4.3 only), the solution of (1.1), then `∃ N₀, ∀ N ≥ N₀`
and the bound of the printed statement with that `C`. "No explicit dependence on the dimensions"
is the content: `C` is chosen before them.

- `time_error_constant_dependence` (Proposition 4.1 as printed), `_adapted` (corrects it).
- `a_posterior_conts_constant_dependence`: the four inequalities of `a_posterior_conts` (the
  printed Theorem 4.2, with the `ERR_π` sentence). `_adapted` (corrects it): the three true
  inequalities of `a_posterior_conts_adapted` (`ERR ≤ C(R + ℰ_π)`, `ERR_π ≤ C(R + ℰ_π)`,
  `ℰ_π ≤ C(R + ERR_π)`), without the false bound of `ℰ_π` by `ERR`.
- `deep_bsde_constant_dependence` (Corollary 4.3 as printed), `_adapted` (corrects it).

**Choices.**

1. *What else `C` may depend on: the modulus of (H.2).* (H.2) (l. 2418–2425) carries no constant:
   only the function `ω̄`, which enters each bound through `ω̄(τ_N)²`. It has no Lipschitz
   constant of its own. The proofs say their generic constant depends "only on the constants
   appearing in (H.1)" (Theorem 4.2, l. 2784–2786; Proposition 4.1, l. 5870–5873, "on constants
   in (H.1) but independent of `N`"). So `C` is chosen before `ω̄`, as before the generator. This
   is the stronger reading. The weaker one (`C` after `ω̄`) is implied by it. READINGS row 64.
2. *What else `C` may depend on: the solution, `ξ₀`, the trial families.* The remark lists none
   of them, and the proofs' constants are those of (H.1). So `C` comes before them. The linear
   growth constants of the trial functions do not enter.
3. *The threshold `N₀`.* The remark speaks of `C` only. `N₀` stays where the printed statements
   put it, after the solution (and so after the generator, as in the Section 3 clauses).
4. *Spectral norms.* The same encoding as `constant_dependence` (Section 3). `m ≥ n` is
   `n ≤ m`. In the square case both conditions apply.
5. *Theorem 4.2 as printed.* The remark is about the printed theorem, so the printed clause
   carries all four inequalities. It is false in the formal class, because it implies
   `a_posterior_conts`, which is refuted (`Acceptance.a_posterior_conts`, with its `refute`
   mark since the filtration was identified). The theorem
   `¬ PaperSpec.a_posterior_conts_constant_dependence` is in the module and reduces to it; the
   inventory gives this clause no `refute` mark yet.

**Witnesses.** `<name>_hypotheses` for each of the six: `κ = κ₁ = κ₂ = 1` (the spectral norms
of `G = I_1`, from `constant_dependence_hypotheses`) together with the Section 4 witness of the
underlying statement (`time_error_hypotheses`, `efficient_T_hypotheses`,
`deep_bsde_hypotheses` and their adapted forms). The uniform statements quantify over every
dimension, so one instance in dimension one shows only that the hypotheses are jointly
satisfiable, not that they are uniformly so. They are, trivially: the hypotheses after `C` do not
mention `C`.

**Proofs (adapted clauses).** The constant of Proposition 4.1 is
`C₂ · timeErrorConst T L 1`, with `C₂` the uniform constant of Theorem 3.2
(`constant_dependence_adapted`) and `timeErrorConst T L 1 = (2 + 4T)(2T + 8L²(T + 1)) + 3`.
The earlier constant had `d` in place of `1`. It came from Cauchy–Schwarz over the coordinates
of `W` in the matrix Itô bound. The new bound `meanSq_ito_sub_euler_le_iso`
(`MVFBSDEContinuous/TimeError/ItoIso.lean`) writes the residual of each entry `(a, l)` as one Itô
integral against `W^l` (`ito_sub_euler_ae_eq`). Itô integrals against distinct coordinates are
orthogonal in `L²` (LevyStochCalc's `integral_stochasticIntegral_mul_eq_zero`), so the second
moment of the row sum is the sum of the second moments. Theorem 4.2's constant is
`thm42Const C₁ C₂ C₃`, with `C₃` the constant of Theorem 3.1, which depends on `T, L` only.
Corollary 4.3's constant is that of Theorem 4.2. The thresholds come from Theorems 2.5 and 3.2
and are chosen after the generator.

**Classification.** The remark's justification is "examining the proofs carefully". For
Section 4 it is a **routine justification omitted**: the constants of the printed proofs depend
on (H.1) only, and the matrix Itô isometry they use has no dimension factor. The dimension
factor of the earlier Lean constant came from the Lean proof, not from the paper. No new gap. The
printed Theorem 4.2 clause inherits the known false step (FINDINGS 3).
