# Design decisions for the Lean definitions (the orchestrator's; binding)

The inventory pass found that the paper's text leaves several things open and that some printed
statements are false under a literal reading. This file fixes how the formalisation reads the
paper. Every item is either a **representation choice** (R: the mathematics is the paper's, the
encoding is ours), a **reading** of text that admits several (D: we pick one and say why), or an
**added hypothesis / correction** (C: the printed statement is false or unprovable without it).
Every R, D and C item must be recorded where a reviewer will see it: in the docstring-free
ledger `audit/READINGS.md` (one line per item: where, what the paper prints, what the Lean says,
why, kind R/D/C), and each C item also as a clause of the inventory beside the printed one.
Nothing is repaired silently.

## The discrete setting (Sections 2 and 3, Appendix A.1)

1. **(R) Probability space.** `Ω` with a σ-algebra `m0` and a probability measure `P`. Do not
   assume completeness; design so that it is not needed (measurability hypotheses are stated for
   all `ω`, inequalities and identities almost surely).
2. **(R) Filtration.** A filtration indexed by real time, `𝓕 : Filtration ℝ m0` (only the values
   at times in `[0, T]` matter). No right-continuity or completeness assumed. The grid σ-algebras
   are `𝓕 (t i)`, and `E_i` is the conditional expectation given `𝓕 (t i)`.
3. **(R) Grid.** `T > 0`, `N ≥ 1` (the paper's ℕ starts at 1 here: `τ = T/N`), `τ = T/N`,
   `t i = i τ` for `0 ≤ i ≤ N`.
4. **(D) Processes "defined on π_N" are their grid values.** The paper writes processes on
   `[0,T]` that are constant on `[t_i, t_{i+1})`; only grid values enter any equation, norm or
   proof of Sections 2–3. `X, Y, M` are indexed by `{0..N}` and **`Z` by `{0..N-1}`** (the value
   `Z_N` enters nothing; with it, uniqueness would be false and the norm a seminorm). Prefer
   junk-free indexing (`Fin (N+1)`, `Fin N`); if ℕ-indexed sequences are used, every statement
   must restrict to the indices that matter and equality of solutions is equality there.
5. **(D) "Martingale" in the solution space means a martingale on the grid**: `(M_i)` is a
   martingale for `(𝓕 (t i))`, and strong orthogonality to `W` is that `(M_i W_i^*)` is one
   (componentwise). The continuous-time reading is not taken: with a Brownian driver and its
   own filtration it forces `M = 0` and makes the well-posedness theorem false; the paper
   itself speaks of "the discrete-time martingale (W_i)" and uses only `E_i`.
6. **(D) The driving martingale is given on the grid and may depend on N**: `W_i`, `0 ≤ i ≤ N`,
   `ℝ^d`-valued, square integrable, adapted to `(𝓕 (t i))`, a martingale, with
   `E_i[ΔW_i ΔW_i^*] = τ I_d` almost surely for `i < N` (componentwise). Statements quantify over
   every such `W` after `N` (this is what the proofs give, and a piecewise-constant `W` cannot
   satisfy the condition on every grid).
7. **(R) Vectors, matrices, norms.** Euclidean norm on `ℝ^k`; Frobenius norm and trace inner
   product on matrices; on triples `θ = (x, y, z)` the Euclidean product norm
   `|θ|² = |x|² + |y|² + |z|²` (NOT Mathlib's default sup norm on products). Types: see the
   substrate section below.
8. **(R) Laws.** `P_2(E)`: probability measures on `E` with finite second moment. The law of a
   random vector is the push-forward of `P`. **`W_2` is the 2-Wasserstein distance, defined as
   printed** (infimum over couplings of the square root of the transport cost). Do not replace
   it by an abstract distance: (H.1) quantifies over all pairs of measures.
9. **(D) "Measurable" coefficients.** The paper says only that `b, σ, f, g` are measurable
   functions of `(ω, t, x, y, z, μ)` and names no σ-algebra on `P_2`. The Lean hypothesis
   `Measurable` is: for every `t` and `μ`, the map `(ω, θ) ↦ φ(ω, t, θ, μ)` is measurable for
   `m0 ⊗ Borel` (for `g`: `(ω, x) ↦ g(ω, x, ν)`). Measurability in `t` and `μ` is not required
   by anything in the discrete part and is not assumed (the Lean statements are then about more
   generators than the paper's, never fewer).
10. **(C) Adaptedness of the coefficients is added.** Printed: measurable only. The proofs use
    adaptedness (the proof of Theorem 3.1 cites it), and without it Theorems 2.5 and 3.1 are
    false (counterexamples in the inventory). Lean: a separate predicate `Adapted`: for every
    `t ∈ [0,T]` and `μ`, `(ω, θ) ↦ φ(ω, t, θ, μ)` is measurable for `𝓕 t ⊗ Borel`, and
    `(ω, x) ↦ g(ω, x, ν)` for `𝓕 T ⊗ Borel`. Keep it **separate from (H.1)** so that a printed
    statement can be stated without it (and refuted) and with it (and proved).
11. **(H.1) as printed**, each item its own predicate:
    - (1) monotonicity: a full-rank `G ∈ ℝ^{m×n}`, `α, β₁, β₂ ≥ 0`, `α + β₁ > 0`, `β₁ + β₂ > 0`,
      `β₁ > 0` if `m < n`, `α > 0` and `β₂ > 0` if `m > n`; the two inequalities between
      expectations for every `t ∈ [0,T]` and every pair of square-integrable (`m0`-measurable)
      random triples. The words "for P-a.s. ω" in front of an inequality between numbers carry no
      meaning and are dropped (D).
    - (2) Lipschitz with constant `L ≥ 0`, for almost every `ω` (one null set), all `t ∈ [0,T]`,
      all points and all measures in `P_2`.
    - (3) integrability: `ξ₀ ∈ L²(𝓕 0)`; for each `t ∈ [0,T]` the coefficient at
      `(0, δ₀)` is `𝓕 t`-measurable and square integrable (D: the paper's `M²` membership, whose
      "square-integrable" is not defined, read pointwise in time, which is what the scheme
      needs at grid times); `g(·, 0, δ₀) ∈ L²(𝓕 T)`.
12. **(R) Squared L² quantities are extended nonnegative reals.** `E|U|²` in the estimator and
    in the error quantities is `∫⁻ ‖U‖² dP ∈ [0, ∞]`, not a Bochner integral (which would
    silently give 0 for a non-integrable integrand, for example under the Lipschitz hypothesis
    alone in Theorem 3.1). Inequalities `A ≤ C · B` are stated in `ℝ≥0∞` with `C` a positive
    real. Inner-product expectations in (H.1)(1) are Bochner integrals of integrable functions
    (integrability follows from square integrability of the triples and the Lipschitz bound).
13. **(R) The solution space `S_N`**: `(X, Y, Z, M)` adapted to the grid σ-algebras, square
    integrable, `M_0 = 0` a.s., `M` a grid martingale strongly orthogonal to `W`. `S_N^0`: `M = 0`.
    Two tuples are equal when their components are almost surely equal at every index.
14. **The scheme (2.1), the λ-family (2.3), the estimator (3.1)** as printed, as predicates
    and a definition on these objects. In the λ-family the initial condition of each of the two
    systems of Proposition 2.1 is its own (`ξ₀`, `ξ̄₀ ∈ L²(𝓕 0; ℝ^n)`; the printed `ℝ^m` is a
    typo, R).

## Quantifier order and constants

15. State each result **in the printed order**: the probability space, filtration and generator
    are fixed first; then the constants (`N₀`, `C`, `c₀`) are asserted to exist; then `N ≥ N₀`,
    the driver `W`, and everything else are arbitrary. Where the paper also claims what the
    constants depend on (Theorem 3.1: only `T` and `L`; Remark 3.1; Proposition 2.4: only the
    constants of (H.1)), that claim is its own clause, stated in the uniform order (the constants
    of (H.1) first, then the constants, then every space and generator with those constants).

## Printed statements that are false or ambiguous (each gets clauses for both)

16. Proposition 2.1, drift term: the parenthesis. Intended `|λ₀(b − b̄) + φ − φ̄|²` (the proof's);
    the journal's printing `|λ₀(b − b̄ + φ − φ̄)|²` is false at `λ₀ = 0`.
17. Theorems 2.5, 3.1 (and what depends on them) without adaptedness: false; with it: the
    theorem. (Item 10.)
18. Theorem 4.2, the inequality bounding the estimator by the error measured with `ERR`: false as
    printed (the terminal index is not in `ERR`); the version with `ERR_π` beside it.
19. Lemma A.3 and the proof of Proposition 4.1: a cross term with the orthogonal martingale is
    dropped without justification. State as printed; whether it is refuted, proved by another
    route or left open is decided when Section 4 is reached.

## Continuous time (Section 4, Appendix A.2): not started

Section 4 needs Brownian motion and the L² Itô integral. It is planned after Sections 2–3 are
stated and reviewed; its definitions are not part of the first definitions pass.
