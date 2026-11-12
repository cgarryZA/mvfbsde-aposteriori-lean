## Lemma A.2 (`MVFBSDE.PaperSpec.lemma_stab_a_priori_exp` and three companions): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.

**What the paper prints** (arXiv v3, Lemma A.2, lines 4199–4300; the same number in the journal
version). A generator `(b, σ, f, g)` satisfies (H.1), with constants `G, α, β₁, β₂` of (H.1)(1)
and `L` of (H.1)(2); a second generator `(b̄, σ̄, f̄, ḡ)` satisfies (H.1)(3) only. Given `N`,
`λ₀ ∈ [0, 1]`, sources `(φ, ψ, γ)`, `(φ̄, ψ̄, γ̄)` in `ℳ²`, terminal sources `η, η̄ ∈ L²(𝓕_T)`,
initial values `ξ₀, ξ̄₀` in `L²(𝓕_0)`, and two tuples of `𝒮_N` solving the system (2.3) at
`λ = λ₀` (the first with the first generator and the unbarred data, the second with the second
generator and the barred data), the lemma asserts, for all `ε₁, ε₂, ε₃ > 0`, one inequality: a
weighted sum of `𝔼|GδX_N|²` and of `𝔼[β₂|GδX_i|² + β₁(|G^*δY_i|² + |G^*δZ_i|²)]τ_N` is bounded
by `ε`-weighted copies of the left-hand terms and of `𝔼|G^*δY_0|²`, `1/(4ε)`-weighted squares of
the differences of initial values, of terminal data and of the coefficients (both evaluated at the
second solution) plus sources, and `C ∑ 𝔼|δΘ_i|² τ_N²`, where the constant `C` depends only on
`G, β₁, β₂, L`. The proof (line 4707) says that `‖G‖` is the spectral norm, and (line 4487) that it
uses the adaptedness of the coefficients.

**The four clauses.**

| clause | proposition | content |
|---|---|---|
| as printed | `lemma_stab_a_priori_exp` | the data in the printed order, then `∀ ε₁ ε₂ ε₃ > 0, ∃ C > 0`, the estimate |
| with adapted coefficients | `lemma_stab_a_priori_exp_adapted` | the same, with `gen.IsAdapted 𝓕 T` and `gen'.IsAdapted 𝓕 T` |
| dependence of the constants | `lemma_stab_a_priori_exp_uniform` | `∀ n m G β₁ β₂ L, ∃ C > 0`, then everything else, `α` included |
| the same, with adapted coefficients | `lemma_stab_a_priori_exp_adapted_uniform` | both |

The conclusion of each is `StabAprioriEstimate P T N G α β₁ β₂ λ₀ gen gen' s s' ξ₀ ξ̄₀ u v ε₁ ε₂ ε₃ C`
(`MVFBSDE/AprioriEstimate.lean`), the displayed inequality written out term by term.

**Representation choices and readings.**

- *Where `C` is quantified in the first two clauses.* The sentence reads "for all `ε₁, ε₂, ε₃ > 0`
  [the display], where `C` is a constant depending only on `G, β₁, β₂, L`". Without the dependence
  (which is the clauses `…_uniform`), the constant is placed in the word order of the sentence,
  after the `ε`s: the weakest placement, so the clause under-claims. **These two clauses are
  weak**: every term is finite on `𝒮_N`, so whenever `∑ 𝔼|δΘ_i|²τ_N²` is positive a large `C`
  makes the inequality true; they say something only when `δΘ_i = 0` almost surely for all
  `i < N`. The content of the lemma is in the two `…_uniform` clauses.
- *What `C` may depend on (`…_uniform`).* Exactly `G` (hence `n`, `m`), `β₁`, `β₂`, `L`, as
  printed: not `α`, `T`, `d`, `N`, `λ₀`, the space, the generators, the data or the `ε`s. If this
  is too strong (for instance if `C` must depend on `T`), the clause is false as printed and is to
  be refuted, not changed.
- *Adaptedness.* (H.1) does not state it (`audit/FINDINGS.md`, item 1; `DESIGN.md`, item 10), and
  the proof uses it to drop cross terms with `ΔW_i` and `ΔM_i`. The printed clauses are expected
  to be false; the adapted clauses ask it of both generators, since the cross terms involve the
  coefficients of both at the second solution.
- *`[0, ∞]`.* Every term of the inequality is an expectation of a nonnegative quantity times a
  nonnegative coefficient, so both sides are sums in `[0, ∞]` of lower Lebesgue integrals; no
  integrability premise is needed and no junk value arises. The coefficients `min{1, α}`, `β₁`,
  `β₂`, `ε`, `1/(4ε)`, `1/(4ε) + τ_N`, `1/(4ε₃) + τ_N‖G‖²`, `τ_N`, `τ_N²` and `C` enter through
  `ENNReal.ofReal`; all are nonnegative under the hypotheses ((H.1)(1) gives `α, β₁, β₂ ≥ 0`), so
  `ofReal` loses nothing.
- *Grouping of expectations.* Each printed `𝔼[…]` is one integral of the printed sum, not a sum
  of integrals. The second generator is not assumed measurable ((H.1)(3) only), so its
  coefficients at the second solution need not be measurable in `ω`, and splitting a lower integral
  of a non-measurable sum could change its value.
- *`ξ₀, ξ̄₀ ∈ L²(𝓕_0; ℝ^m)`* is read as `ℝ^n` (a typo: they are initial values of `X`, as in
  Proposition 2.1; `DESIGN.md`, item 14). The hypothesis `ξ₀ ∈ L²(𝓕_0)` appears twice, in (H.1)(3)
  of the first generator and as printed in the lemma; the repetition is harmless.
- *(H.1)(3) of the second generator* is `CoeffIntegrability` (`audit/READINGS.md`, row 18); its
  part on the initial value is the lemma's own `ξ̄₀ ∈ L²(𝓕_0)`.
- *The system (2.3)* for the second tuple uses the `G, β₁, β₂` of the first generator's (H.1)(1),
  as the lemma's "the constants in (H.1)(1)" requires.
- *The driving martingale* `W` is quantified after `N` (`DESIGN.md`, item 6), and the sources by
  their grid values (`Sources.Admissible`).
- *`ĥ(t_i)` and `h̄(t_i)`* are the coefficients of `gen` and of `gen'` at
  `(t_i, Θ̄_i, ℙ_{Θ̄_i})`, `Θ̄_i = v.Θ i`, for `i < N` (the only indices used).
- *`‖G‖`* is the operator norm of `x ↦ Gx` from `ℝⁿ` to `ℝᵐ` with the Euclidean norms, written
  `‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)‖` (Mathlib's
  `Matrix.l2_opNorm_def`), the spectral norm of line 4707.
- *Standing conventions*: `0 < T`, `1 ≤ N`, a probability measure, `Ω : Type`, and the readings of
  `audit/READINGS.md` for (H.1), `𝒮_N` and (2.3).

**Witness.** None yet: the concrete setting is being built elsewhere. A witness of the clauses
must exhibit together: a probability space `(Ω, m0, P)` with a filtration `𝓕`, `T > 0`; dimensions
and a generator `gen` with `AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L`; a second generator with
`CoeffIntegrability P 𝓕 T gen'` (and, for the adapted clauses, `IsAdapted` of both); `N ≥ 1`,
`λ₀ ∈ [0, 1]`; two admissible source families; `ξ₀, ξ̄₀ ∈ L²(𝓕_0)`; a driving martingale `W`;
and `u, v` in `𝒮_N` solving (2.3) with `(λ₀, ξ₀, gen, s)` and `(λ₀, ξ̄₀, gen', s')`. For the
`…_uniform` clauses the hypotheses sit under `∃ C`; the witness is the same instance. A
non-degenerate instance: the coin walk `W` with `N ≥ 2`, `gen = gen'` the linear generator
(`b = -y`, `σ = -z`, `f = x`, `g = x`, constants 1), `λ₀ = 1`; `u = (W, W, 1, 0)` with
`ξ₀ = W_0`, sources `φ_i = Y_i`, `ψ_i = 2`, `γ_i = -X_i`, `η = 0` (then (2.3) holds identically);
`v = 0` with zero sources and `ξ̄₀ = 0`. Then `δX_N = W_N` is not almost surely `0`.
