## Lemma A.2 (`MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_uniform` and its adapted companion): the author's account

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

**The two clauses.**

| clause | proposition | content |
|---|---|---|
| as printed | `lemma_stab_a_priori_exp_uniform` | `∀ n m G β₁ β₂ L, ∃ C > 0`, then everything else, `α` included |
| with adapted coefficients | `lemma_stab_a_priori_exp_adapted_uniform` | the same, with `gen.IsAdapted 𝓕 T` and `gen'.IsAdapted 𝓕 T` |

The conclusion of each is `StabAprioriEstimate P T N G α β₁ β₂ λ₀ gen gen' s s' ξ₀ ξ̄₀ u v ε₁ ε₂ ε₃ C`
(`MVFBSDE/AprioriEstimate.lean`), the displayed inequality written out term by term.

**Representation choices and readings.**

- *Where `C` is quantified* (READINGS row 40). The sentence reads "for all `ε₁, ε₂, ε₃ > 0`
  [the display], where `C` is a constant depending only on `G, β₁, β₂, L`". That sentence is part
  of the lemma and introduces the constant only with its dependence, so the printed lemma is the
  uniform statement, and it is the clause "as printed". An earlier version also had two clauses
  "as printed" and "with adapted coefficients" with `∃ C` after the solutions and the `ε`s, and
  kept the uniform statement as a separate "dependence" clause. That was a translation error of
  ours: a reviewer showed the weak clauses nearly vacuous (every term is finite on `𝒮_N`, so a
  large `C` covers any pair of solutions that differ before `N`), and no reading of the paper
  places the constant there. They are removed; the names `…_uniform` are kept so that the
  earlier review of the uniform clause stays attached to its statement (now stale, since the
  statement changed: see the next item).
- *The second generator is measurable* in both clauses (READINGS row 35). The paper asks it
  only (H.1)(3), but the printed expectations of its coefficients at the second solution are
  defined only for random variables: the specification is incomplete, and the hypothesis makes
  those expectations defined. It is not the correction of a false claim; without it the Lean
  would read a non-measurable integrand through a lower integral, a value the paper never
  assigns (a reviewer's point about Proposition 2.1, which applies here unchanged).
- *What `C` may depend on.* Exactly `G` (hence `n`, `m`), `β₁`, `β₂`, `L`, as
  printed: not `α`, `T`, `d`, `N`, `λ₀`, the space, the generators, the data or the `ε`s. If this
  is too strong (for instance if `C` must depend on `T`), the clause is false as printed and is to
  be refuted, not changed.
- *Adaptedness.* (H.1) does not state it (`audit/FINDINGS.md`, item 1; `DESIGN.md`, item 10), and
  the proof uses it to drop cross terms with `ΔW_i` and `ΔM_i`. The printed clause is expected to
  be false; the adapted clause asks it of both generators, since the cross terms involve the
  coefficients of both at the second solution.
- *`[0, ∞]`.* Every term of the inequality is an expectation of a nonnegative quantity times a
  nonnegative coefficient, so both sides are sums in `[0, ∞]` of lower Lebesgue integrals; no
  integrability premise is needed and no junk value arises. The coefficients `min{1, α}`, `β₁`,
  `β₂`, `ε`, `1/(4ε)`, `1/(4ε) + τ_N`, `1/(4ε₃) + τ_N‖G‖²`, `τ_N`, `τ_N²` and `C` enter through
  `ENNReal.ofReal`; all are nonnegative under the hypotheses ((H.1)(1) gives `α, β₁, β₂ ≥ 0`), so
  `ofReal` loses nothing.
- *Grouping of expectations.* Each printed `𝔼[…]` is one integral of the printed sum, not a sum
  of integrals, as printed. With every integrand measurable, splitting would give the same value.
- *`ξ₀, ξ̄₀ ∈ L²(𝓕_0; ℝ^m)`* is read as `ℝ^n` (a typo: they are initial values of `X`, as in
  Proposition 2.1; `DESIGN.md`, item 14). The hypothesis `ξ₀ ∈ L²(𝓕_0)` appears twice, in (H.1)(3) of the first generator and as printed in the lemma;
  the repetition is harmless.
- *(H.1)(3) of the second generator* is `CoeffIntegrability` (`audit/READINGS.md`, row 18); its
  part on the initial value is the lemma's own `ξ̄₀ ∈ L²(𝓕_0)`. Its measurability is above.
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

**Witness.** `MVFBSDE.Acceptance.lemma_stab_a_priori_exp_uniform_hypotheses` and its companion:
on the coin space with `T = 1`, `n = m = d = 1`, both generators the linear generator (measurable
and adapted); for every `N ≥ 1` and `λ₀ ∈ [0, 1]` the coin walk, `u = linSol` (zero sources,
initial value `coinInit`, not almost surely zero) and `v = walkTuple` (sources `walkSources`,
initial value `W_0`), `ε₁ = ε₂ = ε₃ = 1`, `α = 1`.
