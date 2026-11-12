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
