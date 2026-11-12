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
  `S.filtration` contains the paper's augmented filtration and equals it by a Blumenthal-type
  theorem not proved here (READINGS 45, 59): the Lean class of settings is at least the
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
The printed proof (Appendix A.3, Lemma A.3) is flawed (FINDINGS 6), but the statement is
expected true through Theorem 3.2 (`audit/notes/verification-section4.md`), with adapted
coefficients.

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
  (`isRightContinuous_filtration`), stated in `reliable_T_counterexample_complete`. The one
  condition of the paper's class not proved is that `S.filtration` equals the augmentation of
  `σ(W_s : s ≤ t)` without the right limit (Blumenthal, READINGS 59); every object of the
  counterexample is deterministic, so the same computation refutes the printed bound for that
  filtration too. `reliable_T_counterexample` gives the failure on every Brownian setting in
  dimension one, for every `C` and every `N`.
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

Taken with Corollary 4.3's hypotheses. Euler: for all large `N`, every trial in `𝒞_N` and every
solution `u` of (2.1), `max_{i ≤ N}(𝔼|X̂_i − X^π_i|² + 𝔼|Ŷ_i − Y^π_i|²) ≤ C(𝔼|Ŷ_0 − Y^π_0|² +
∑ 𝔼|Ẑ_i − Z^π_i|² τ_N + 𝔼|M^π_N|²)`; the remark prints no threshold, and `∃ N₀` only weakens
the claim (I expect it for every `N`, `C` from `T, L`). Loss: the equality of the two infima and
the bound of the second by `C(ρ² + R_π + inf_𝒞(𝔼|Ŷ_0 − Y_0|² + ∑ 𝔼|Ẑ_i − Z̄_i|² τ_N))`, as one
conjunction under one `C, N₀`; `Y_0` is the solution at time `0`, `Z̄_i` is `zBar` for
`S.filtration`. The equality holds for every `N` (the scheme's residuals vanish identically).

### Witnesses (not written)

None is written. Every proposition needs, for a witness: a Brownian setting (LevyStochCalc's Wiener
space with `𝓕₀ = ⊥`), a generator with (H.1) for `S.filtration` (e.g. the linear generator of
`MVFBSDE/Examples/`, constants 1, which is adapted, so it serves the `_adapted` clauses), a
modulus with (H.2) (`timeRegularity_of_const` with `ρ = 0` for time-independent coefficients),
and a solution `SolvesMVFBSDE` of (1.1): the hard part. A deterministic one (`ξ₀ = 0`,
coefficients vanishing at `0`, `X = Y = Z = 0`) exists now (`solves_zero` in
`Section4Refutations.lean`, through `itoIntegral_ae_zero`), but it is degenerate (zero
solution), and a non-degenerate one
(`X = ξ₀ + W`, explicit `Y, Z` for a decoupled linear equation) needs Itô integrals of simple
integrands. Corollary 4.3 and Remark 4.3 also need a nonempty family of measurable trials of
linear growth (constant functions). Remark 4.1's rate needs decoupling fields of the witness
solution (for the zero solution, `U = V = 0`).
