## The coupling bound (`MVFBSDE.PaperSpec.w2_coupling_bound`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.

**What the paper prints** (arXiv v3, the notation paragraph of Section 1, lines 827–831, without
proof): for every dimension `n` and all `μ₁, μ₂ ∈ 𝒫₂(ℝⁿ)`, the squared 2-Wasserstein distance
`𝒲₂(μ₁, μ₂)²` is at most `𝔼|X₁ - X₂|²` whenever `X₁` and `X₂` are `n`-dimensional random vectors
with laws `μ₁` and `μ₂`.

**What the proposition says.** For every `n`, every `μ₁, μ₂ ∈ P2 (Vec n)`, every probability
space `(Ω, P)` with `Ω : Type`, and all measurable `X₁, X₂ : Ω → Vec n` with `law P X₁ = μ₁` and
`law P X₂ = μ₂`: `wasserstein2 μ₁ μ₂ ^ 2 ≤ meanSq P (X₁ - X₂)`, in `[0, ∞]`.

**Representation choices.**

- *One probability space.* The paper does not say so, but `𝔼|X₁ - X₂|²` only makes sense for two
  random vectors on a common space; the proposition quantifies one `(Ω, P)` for both.
- *`[0, ∞]`.* `wasserstein2` is the infimum in `[0, ∞]` (`audit/READINGS.md`, row 8), and `meanSq`
  the lower Lebesgue integral of `‖X₁ - X₂‖²`. No junk value: `meanSq` is the true second moment,
  possibly `∞` (it is finite here because `μ₁, μ₂ ∈ 𝒫₂`, but the proposition does not need it),
  and the infimum is over a nonempty set (the joint law is a coupling).
- *Random vectors are measurable* functions into `ℝⁿ` with its Borel σ-algebra, the standard
  meaning of the word. The proof uses only almost-everywhere measurability.
- *Universe.* `Ω : Type` rather than an arbitrary universe: a restriction, so the proposition
  says no more than the paper.
- *Hypotheses kept as printed.* `μᵢ ∈ 𝒫₂` is printed and kept, though the bound holds for all
  probability laws.

**Proof.** The law of `ω ↦ (X₁ ω, X₂ ω)` is a coupling of `μ₁` and `μ₂`, and its transport cost
is `meanSq P (X₁ - X₂)` (`MVFBSDE.wasserstein2_law_sq_le` in `MVFBSDE/Coupling.lean`, which also
holds the forms for the real distance under square integrability and `𝒲₂(ℙ_X, δ₀)² = 𝔼|X|²`).

**What the witness shows.** `w2_coupling_bound_hypotheses`: under the fair coin on `Bool`, the
indicator of `true` in `ℝ¹` and the zero vector are measurable, have laws in `𝒫₂(ℝ¹)`, and are
different random vectors, so the hypotheses hold together at an instance where the bound is not
`0 ≤ 0`.

## No solution triple without the representation property (`MVFBSDE.PaperSpec.intro_no_triple_solution`)

**What the paper prints** (arXiv v3, Introduction, l. 700–703, in the list of difficulties, no
proof): since discrete-time martingales in general lack the predictable representation property,
the associated discrete MV-FBSDEs are not well-posed in terms of a solution triple `(X, Y, Z)`;
the paper therefore adds the orthogonal martingale `M`.

**Reading (mine).** "Not well-posed in terms of a triple", qualified by "in general", is read as
an existence-of-counterexample claim about existence: there are data of the paper's class for
which the scheme (2.1) has no solution of the form `(X, Y, Z, 0)`. Uniqueness is not at issue
(Corollary 2.2 gives it in `𝒮_N`). "The associated MV-FBSDEs" is read as the forward Euler
scheme (2.1) of Section 2 driven by the martingale, the one the next sentence augments with `M`.

**What the proposition says.** There exist positive `n, m, d`, `T > 0`, `N ≥ 1`, a probability
space that is complete, a filtration that is right-continuous and contains the null sets, a
driving martingale `W` that lacks the representation property (a grid martingale `U` in `ℝ^m`
with no adapted square-integrable `Z` such that `ΔU_i = Z_i ΔW_i`; the form of
`rmk21_no_prp`), an initial value `ξ₀` and a generator satisfying (H.1) with some constants,
adapted to the filtration (`Generator.IsAdapted`, not part of (H.1) as printed) and measurable
jointly in all arguments, such that no `(X, Y, Z)` is a solution triple of (2.1)
(`IsSolutionTriple`, i.e. `(X, Y, Z, 0)` in `𝒮_N` solving (2.1)).

**Choices.** Every condition added beyond (H.1) (completeness, usual conditions, adaptedness,
joint measurability, the failure of the representation property) is a further conjunct of an
existential, so it makes the proposition stronger, not weaker: the counterexample lies in the
paper's class (READINGS row 42) and in the narrower class where the Section 2 theorems are
proved. As an existential it needs no witness.

**Proof** (`MVFBSDE/Acceptance/IntroductionClaims.lean`): two fair coins, `T = N = 1`,
`W_1 = (ε₁, ε₂)` (`Examples/TwoCoins.lean`, whose `U_1 = ε₁ ε₂` has no representation),
`n = m = 1`, `d = 2`, `ξ₀ = 0`, `b = −y`, `σ = −z`, `f = x`, `g(ω, x) = x + ε₁(ω) ε₂(ω)`
((H.1) with `G = 1`, `α = β₁ = β₂ = L = 1`). The σ-algebra at time 0 is trivial, so
`X_0, Y_0, Z_0` are constants, and the three equations give
`ε₁ ε₂ = 2(Y_0 − X_0) + 2 Z_0 (ε₁, ε₂)` at all four outcomes, which is impossible. Whether
the scheme with `M` is solvable at this instance is not claimed (Theorem 2.5 needs `N ≥ N₀`).
The paper gives no example; the inventory's scope note suggested a three-point increment with a
non-affine terminal function, and the two-coin instance is of the same kind.
