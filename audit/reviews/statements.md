# Statement reviews

## Lemma A.1 (`MVFBSDE.PaperSpec.lemma_gronwall`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.

**What the paper prints** (arXiv v3, Lemma A.1, recalled from the literature without proof): two
sequences `y_n`, `g_n` of nonnegative reals indexed by `n = 0, 1, 2, …` and a constant `c ≥ 0`;
if `y_n` is at most `c` plus the sum over `k = 0, …, n-1` of `g_k y_k`, for every `n ≥ 0`, then
for every `n ≥ 0` the maximum of `y_1, …, y_n` is at most `c` times the exponential of the sum
over `k = 0, …, n-1` of `g_k`.

**What the proposition says.** For all `y g : ℕ → ℝ` and `c : ℝ` with `y`, `g` nonnegative and
`c ≥ 0`, if `y n ≤ c + ∑ k ∈ range n, g k * y k` for every `n`, then for every `n` and every
`k ∈ Icc 1 n`, `y k ≤ c * exp (∑ j ∈ range n, g j)`.

**Representation choices.**

- *Index set.* The paper's `ℕ ∪ {0}` is Lean's `ℕ`; `range n` is `{0, …, n-1}`, the paper's
  summation range. At `n = 0` both sums are empty and equal `0`, which is the paper's convention
  too (not a junk value): the hypothesis at `n = 0` says `y 0 ≤ c`, and the exponential factor
  at `n = 0` is `1`.
- *The maximum.* The printed `max_{k=1,…,n} y_k ≤ B` is read as `∀ k ∈ Icc 1 n, y k ≤ B`. For
  `n ≥ 1` the range is nonempty and finite, and a maximum of finitely many reals is at most `B`
  exactly when each of them is, so the two say the same. For `n = 0` the printed maximum is over
  an empty range and is not defined; the proposition then asserts nothing (the quantifier over
  `k` is empty). No value of an empty maximum is used, so no junk value decides the claim. The
  other readings of the empty maximum (as `-∞`, or as `0`) also make the `n = 0` case true, since
  `c ≥ 0`, so this choice cannot hide a false printed case; it is the weakest of them at `n = 0`.
- *Index `0` in the conclusion.* The printed maximum starts at `k = 1`, so `y 0` is not bounded
  by the conclusion; the proposition follows the print and does not add `k = 0` (the bound for
  `k = 0` is the hypothesis at `n = 0` anyway).
- *Infinite sequences.* The lemma is printed for sequences indexed by all of `ℕ`, and so is the
  proposition. The paper later applies it to finite and to reversed sequences (inventory
  `eq:deltaX_stab`, `eq:deltaYZ_stab`); that re-indexing belongs to those applications, not here.
- *Hypotheses kept as printed.* The nonnegativity of `y` is printed and is in the proposition,
  although the proof does not use it.

**What the witness shows.** `lemma_gronwall_hypotheses` takes `y n = 2 ^ n`, `g n = 1`, `c = 1`:
the sequences are nonzero and `y` unbounded, and the recursive hypothesis holds with equality at
every `n` (`1 + ∑_{k<n} 2^k = 2^n`), so the hypotheses are satisfiable together far from a
degenerate case. Its statement is the conjunction of the proposition's four hypotheses with
these values substituted by hand.

**Proof route.** With `S m = c + ∑_{j<m} g j * y j` one has `S (m+1) ≤ (1 + g m) * S m`; Mathlib's
`discrete_gronwall` gives `S k ≤ c * exp (∑_{j<k} g j)`, then `y k ≤ S k` and monotonicity of the
sum in `k ≤ n`.
