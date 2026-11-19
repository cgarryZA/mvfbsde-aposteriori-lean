> Status after these notes were written: the clause for some output is proved
> (`MVFBSDE.Acceptance.lq_true_error_output_57`, `MVFBSDEContinuous/Acceptance/Rule57Some*.lean`)
> and the reading for every output is refuted (`lq_true_error_every_output_57_false`). Where the
> text below says "open" or "argued, not proved", read it with this in mind.

# The rate comparison (5.5) under the parameter rule (5.7)

Claim `RSZ:eq:TrueError`, clause "with the parameter rule (5.7) of the experiments", spec
`MVFBSDE.PaperSpec.lq_true_error_output_57` (`MVFBSDEContinuous/PaperSpec/Section5Rule57.lean`).
Status: **open**. It is neither proved nor refuted in Lean. This note says what is proved, what
the numerics show, and what is still missing for a proof. Everything below is about arXiv v3
(Section 5.1, the comparison (5.5) and the rule (5.7)).

## 1. The statement

For every set of model parameters, every solution of (5.1), every `l ∈ {3, 4, 5}` and every
`P ≥ 1`: for almost every realisation `dW` of the samples of all levels, there is a constant
`C`, which may depend on `dW`, such that at every level `j ≥ 2` **some** output `(a, b)` of the
algorithm (`IsOutput57`: `P` Picard updates, any choice of least-squares minimisers, initial
guess `1/K`) satisfies `|lhs − rhs| ≤ C/N_j²` (`LqRateBound`, written as two inequalities).

Two features of the quantifiers decide everything below:

* `∃ a b`: only one choice of minimisers is needed at each level.
* the weight of a cell that holds no point of the last forward pass is not fixed by any
  least-squares problem (Section 6).

## 2. Exact reduction (proved in Lean)

Write `A_i`, `B_i` for the `i`-th terms of the maxima on the left and on the right of (5.5)
(`lqTrueTerm`, `lqRefTerm`), and `Z` for the control sum `∑ 𝔼|σ η_{t_i} − Ẑ_i|² τ` (`lqZSum`).

* `lqTrueErr_eq`, `lqRefErr_eq`: `lhs = max_i A_i + Z`, `rhs = max_i B_i + Z`. The control sums
  are the same on both sides, so `D := lhs − rhs = max_i A_i − max_i B_i`, and the control
  weights `b` play no part.
* `lqTrueTerm_sub_lqRefTerm` (the cancellation identity): with `e_i = X_{t_i} − X^MS_i`,
  `a_i = X^MS_i − X̂_i`, `b_i = η_{t_i} X^MS_i + ξ_{t_i} − Ŷ_i` square integrable,

  `A_i − B_i = 𝔼[2 e_i a_i + (1 + η_{t_i}²) e_i² + 2 η_{t_i} e_i b_i]`.

  So `A_i − B_i` is affine in the numerical solution, through the two cross terms.
* `lqTrueTerm_zero`: `A_0 = B_0` for every numerical solution (`X̂_0 = X^MS_0 = x_0 = X_0`,
  `Y_0 = η_0 x_0 + ξ_0`).
* `lqTrueErr_eq_lqRefErr_of_common_max`, `lqTrueErr_eq_lqRefErr_of_zero_max`: if both maxima are
  attained at one index where the two terms are equal (for instance at `i = 0`), then
  `lhs = rhs` exactly.
* `output_57_of_common_max`: the conclusion of `lq_true_error_output_57`, with `C = 0`, for
  samples at every level of which some output has its two maxima at such a common index.
* `lqTrueTerm_sub_lqRefTerm_update` (the lever): changing only the time-`t_i` field `ŷ_i` to
  `ŷ'_i` changes `A_i − B_i` by `−2 η_{t_i} 𝔼[e_i (ŷ'_i(X̂_i) − ŷ_i(X̂_i))]`.

`|D| ≤ max_i |A_i − B_i|` always, and `D = A_{i*} − B_{i*}` when both maxima sit at `i*`.

## 3. The size of `A_i − B_i`

`X` and `X^MS` are Gaussian linear functionals of `W`. The output `X̂`, `Ŷ` depends on the grid
increments `ΔW_j` only, so `𝔼[e_i a_i] = 𝔼[𝔼(e_i | 𝒢) a_i]`, with `𝒢` the σ-algebra of the
grid increments, and `𝔼(e_i | 𝒢) = m_i + ∑_{j<i} k_{ij} ΔW_j` explicitly. Here `m_i` is the
Euler error of the mean and
`k_{ij} = σ(τ⁻¹∫_{t_j}^{t_{j+1}} Φ(t_i, r) dr − ∏_{k=j+1}^{i−1}(1 − η_{t_k} τ/c_α))`. To first
order, with `μ(t, x) = −(η_t x + ξ_t)/c_α` the drift and `Φ` its propagator,

`𝔼(e_i | 𝒢) = (τ/2)[μ(t_i, X_{t_i}) − Φ(t_i, 0) μ(0, x_0) − ∫_0^{t_i} Φ(t_i, r) ∂_xμ(r) μ(r, X_r) dr] + O(τ²)`.

(Check: for `x' = λx` the bracket is `λ² t x(t)`, the Euler error `(τ/2) λ² t x(t)`.) So
`A_i − B_i = τ d_N(t_i) + O(τ²)`, where `d_N(t)` is the correlation of an affine functional of the
path with `a + η b`. It is of order one when the output has an error floor, that is when `a`,
`b` do not tend to zero. Under (5.7) the output has a floor:

* the two unbounded outer cells `(−∞, 0)` and `[2, ∞)` carry a constant field where the exact
  field `η_t x + ξ_t` is affine (`rate55/floor.py`: about `3·10⁻³` in the squared error);
* with `P` fixed and the initial guess `1/K → 0`, the Picard error does not vanish as `N → ∞`.

So `D ≈ τ d(t*)` with `t*` the place of the maxima, unless something else intervenes. The
experiments' levels `j ≤ 9` (`N ≤ 32`) do not see it, because the maxima sit elsewhere (§4).

## 4. Numerics: outputs with bounded free weights

The scripts compute `D` without Monte Carlo in the expectations of (5.5). `exact.py` builds the
ideal output, the `Λ → ∞` limit of the algorithm (each regression replaced by the conditional
mean of its target given the cell, under the law of the previous forward pass; zero weight in
cells of zero mass, only at `i = 0`). It then evaluates `A_i`, `B_i` by propagating the law of
`X̂` and the signed measures `𝔼[ΔW_j; X̂_i ∈ dx]` on a grid aligned with the cells, using the
explicit Gaussian structure of `X` and `X^MS`. `mc_output.py` trains the actual algorithm with
Gaussian samples, `Λ_j` of (5.7), the minimum-norm minimiser (weight 0 in cells without samples),
and evaluates it the same way. `crosscheck.py` checks the evaluator against the independent
Monte Carlo evaluator `rate55/sim.py`. At `j = 5`, `P = 5`, with 4·10⁶ paths, `A_i − B_i`
agrees to 3 digits at every `i`, and `D = −6.5659·10⁻³` (exact) against `−6.562(12)·10⁻³` (MC).
`B_i` carries a small upward bias from the grid, about `N dx²/12`, which matters only for
locating the maximum and is below `10⁻⁴` for `N ≥ 64`. The parameters are the paper's:
`x_0 = 1, T = 1, c_α = 10/3, σ = 0.7, c_x = 2, h̄ = 2, c_g = 0.3`.

Ideal output, `P = 5` (`python3 exact.py 9 5`, `python3 run_tail.py 5 16 10 … 16`):

| j | N | K | N·D | N²·D | argmax (A, B) | max B |
|---|---|---|---|---|---|---|
| 5 | 8 | 4 | −0.0525 | −0.420 | 2, 2 | 0.134 |
| 7 | 16 | 8 | −0.0234 | −0.375 | 2, 2 | 0.0368 |
| 9 | 32 | 16 | −0.0094 | −0.300 | 3, 3 | 0.0089 |
| 10 | 45 | 23 | −0.00065 | −0.029 | 26, 26 | 0.0056 |
| 11 | 64 | 32 | −0.00092 | −0.059 | 39, 39 | 0.0053 |
| 12 | 91 | 46 | −0.00117 | −0.106 | 57, 57 | 0.0051 |
| 13 | 128 | 64 | −0.00143 | −0.183 | 81, 81 | 0.0051 |
| 14 | 181 | 91 | −0.00164 | −0.297 | 115, 115 | 0.0051 |
| 15 | 256 | 128 | −0.00183 | −0.468 | 163, 162 | 0.0052 |
| 16 | 362 | 182 | −0.00195 | −0.705 | 230, 230 | 0.0053 |

Up to `N = 32` both maxima sit at `i = 2, 3`, at times tending to `0`. There the error is the
resolution error of the interior cells (`max B ≈ 9/N²`) and `A_i − B_i` is `O(N⁻²)`
(`e_i = O(τ^{3/2})` for small `i`). So `N²·D` stays bounded over the paper's range `j ≤ 9`. This
is the "cancellation" seen in `rate55/run1.py`. From `N = 45` on, `9/N²` falls below the floor
of §3, and the maxima move to `t ≈ 0.6`, where the floor of the outer cells peaks. There `|N·D|`
increases over `N = 45, …, 362`, to `0.0020`, with no sign of tending to zero, so `N²·|D|` grows
at least linearly. Changing the
grid (`msub = 8, 16, 32`) changes `D` by at most 3 %.

Trained outputs, `l = 3`, `P = 5`, minimum-norm minimisers (`python3 mc_output.py 3 5 seed j …`):

| seed | j = 11 (N = 64) | j = 12 (N = 91) | j = 13 (N = 128) |
|---|---|---|---|
| 1 | N²D = −0.084 | −0.113 | – |
| 2 | −0.024 | −0.083 | −0.168 |

They track the ideal output (the Monte Carlo error of the weights enters `D` at order `N⁻²`), with
the maxima at the same interior times.

Dependence on `P` (ideal output, `j = 11, 12, 13`):

* `P = 1, 2`: `D = 0` exactly. The Picard error at `t = 0` is large (`B_0 ≈ 0.7` for `P = 1`,
  `0.035` for `P = 2`), so both maxima sit at `i = 0`, where `A_0 = B_0`. This is the case of
  `lqTrueErr_eq_lqRefErr_of_zero_max`.
* `P = 3`: `N·D = −0.00059, −0.00075, −0.00099`; `P = 20`: `−0.00093, −0.00118, −0.00145`, as
  for `P = 5`.

**Finding 1 (numerical, not proved).** For outputs whose weights on cells without samples are
bounded (the minimum-norm minimiser, or the ideal output), the comparison (5.5) under (5.7) fails
for `P ≥ 3` at the paper's parameters: `N²·|lhs − rhs| ≈ 0.002·N` (0.70 at `N = 362`).
For `P ∈ {1, 2}` it holds with
`lhs = rhs`, because the error at `t = 0` dominates both sides. The claim's `O(N⁻²)` therefore
does not come from (5.5) itself. Over the paper's levels it comes from where the maxima happen to
sit.

## 5. Why a refutation fails: the free weights

`isOutput57_update` (Lean): in an output, the final weight of a cell `k` at time `t_i` that holds
no point of the last forward pass at `t_i` can be replaced by any real number, and the result is
again an output. More generally, `isOutput57_of_agree`: any final weights giving the same fields
at the points of the last forward pass. The statement asks for **some** output at each level, so
these weights may be chosen with the exact solution in view.

They always exist at `t_1`. The `Λ_j` sample points `x_0 − u τ/c_α + σ ΔW^λ_0` of the last
forward pass at `t_1` lie within `σ max_λ|ΔW^λ_0|` of one point. Because `τ_j → 0` geometrically
and `Λ_j` grows only geometrically, `∑_j Λ_j ℙ(|ΔW| > ε) < ∞` for every `ε > 0`. By the first
Borel–Cantelli lemma, for almost every `dW` and all large `j` the cluster has width at most
`2σε`. Then all but a few of the `K_j` cells are empty at `t_1`, for every choice of the earlier
weights. Under the Brownian motion of (5.1), `X̂_1 = x_0 − ŷ_0(x_0) τ/c_α + σ W_{t_1}` falls in
each of these cells with positive probability.

The lever. Let `c₁, c₂` be two empty cells at `t_1` with weights `M = (M₁, M₂)`. Then:

1. `A_1 − B_1 = α₀ + α₁·M` exactly, with `α₁_c = −2 η_{t_1} 𝔼[e_1 1_c(X̂_1)]`
   (`lqTrueTerm_sub_lqRefTerm_update`). `X̂_1` does not depend on `ŷ_1`.
2. `A_1, B_1 ≥ ½ ∑_c M_c² ℙ(X̂_1 ∈ c) − const`, while for `i ≥ 2`,
   `A_i, B_i ≤ const + κ(τ/c_α)² ∑_c M_c² ℙ(X̂_1 ∈ c)` with an absolute constant `κ`.
   The weight `M_c` moves `X̂_2` by `−M_c τ/c_α` on `{X̂_1 ∈ c}`, and the later fields are
   bounded. So for `κ(τ/c_α)² < ½` and large `|M|`, both maxima sit at `i = 1`.
3. If `α₁ ≠ 0`, choose `M` on the line `α₁·M = −α₀`, as large as needed (the line is
   unbounded in `ℝ²`). Then both maxima sit at `i = 1` with `A_1 = B_1`, so `lhs = rhs`
   (`lqTrueErr_eq_lqRefErr_of_common_max`), and `LqRateBound` holds with `C = 0`.

`lever.py 5 5` does this at `N = 8`: with `(M₁, M₂) ≈ (−367, 13)` on the outer cells, both
maxima move to `i = 1` and `D = 0` to rounding. The weights needed grow like `1/(τ² ℙ(X̂_1 ∈ c))`,
astronomically large for large `N`.

Nondegeneracy, `α₁ ≠ 0`. For an interval `J`,

`𝔼[e_1 1_J(W_{t_1})] = A_j ℙ(W_{t_1} ∈ J) + B_j 𝔼[W_{t_1} 1_J(W_{t_1})]`.

This follows from `X_r = x_0 − c_α⁻¹∫_0^r(η_u X_u + ξ_u) du + σ W_r` (decoupling), Fubini, and
the bridge identity `𝔼[W_r f(W_τ)] = (r/τ) 𝔼[W_τ f(W_τ)]`, `r ≤ τ`. Then `r ↦ 𝔼[X_r 1_J]`
solves a linear Volterra equation with forcing `ℙ(J)` and `(r/τ) 𝔼[W_τ 1_J]`. The coefficient is
`B_j = −c_α⁻¹ ∫_0^τ η_r φ_b(r) dr`, where `φ_b(r) = σr/τ − c_α⁻¹∫_0^r η φ_b`. So
`B_j ≈ −σ η_0 τ/(2c_α) ≠ 0` (or `≈ σ c_x τ²/(3c_α)` if `η_0 = 0`), for every parameter set for
which (5.1) has a solution (`η` has no pole there). Two disjoint intervals have different
conditional means of `W_{t_1}`, so the vectors `(ℙ(J), 𝔼[W 1_J])` are independent, and
`(A_j, B_j) ≠ 0` forces `α₁_c ≠ 0` for one of the two cells. It also needs `η_{t_1} ≠ 0`, which
holds for all large `j`.

**Finding 2 (argued, not proved in Lean).** `lq_true_error_output_57` is most likely **true**.
For almost every `dW`, at all large levels, some output has `lhs = rhs` exactly, obtained by
giving cells without samples at `t_1` huge weights tuned to the exact solution. The finitely many
remaining levels are absorbed in the realisation-dependent `C`. This truth has nothing to do with
the rate of (5.5): it is the selection freedom that `PaperSpec.lq_true_error_hybrid` rules out by
asking for every output (see its docstring, "The minimisers").

## 6. What is missing for a Lean proof of `lq_true_error_output_57`

The Lean results in Section 2 and Section 5 (`isOutput57_update`, the lever identity,
`lqTrueErr_eq_lqRefErr_of_common_max`) are the deterministic core. Still needed:

* **G1, existence of outputs.** For every `dW`, `IsOutput57` has a witness: the cell means of the
  targets, built by backward recursion within each Picard step. This needs the partition lemma
  for `indicatorBasis 0 2 K` (each `x` in exactly one cell) and the least-squares property of
  cell means. It is needed at the finitely many exceptional levels.
* **G2, empty cells.** Almost surely, for all large `j`, two cells are empty at `t_1` in the last
  forward pass. This needs a Gaussian tail bound (`mgf_gaussianReal`, Chernoff), the marginals of
  `Measure.infinitePi` and `Measure.pi`, and the first Borel–Cantelli lemma.
* **G3, nondegeneracy** (the hardest). The formula for `𝔼[e_1 1_J(W_{t_1})]` in Section 5. It
  needs the bridge identity for the Brownian motion of `BrownianSetting` (for instance by
  exchangeability of `n` equal increments and `L²`-continuity), Fubini in the forward equation,
  uniqueness for the linear Volterra equation, and `B_j ≠ 0` from bounds on `lqEta` near
  `t = 0`.
* **G4, the maxima at `i = 1`.** The growth bounds of item 2 of the lever, for the recursion
  `hybridX` with bounded fields after `t_1`.
* **G5, integrability.** `MemLp 2` of `e_i`, `a_i`, `b_i`, used by the identity. `X_{t_1}` is
  square integrable (strong bound or `InM2` plus the forward equation), `X̂_1` and `X^MS_1` are
  affine in `W_{t_1}`, and the fields are bounded.

A refutation is not possible if Finding 2 is right. A refutation of the reading that asks for
every minimiser, or for the minimum-norm one, would follow Finding 1 at `P ≥ 3`. Those readings
are different statements, and stating them is for the owner.

## Files

* `exact.py`: the ideal output and the deterministic evaluation of both sides of (5.5).
* `run_tail.py`: the table rows and term profiles for chosen levels (`run_tail.py P msub j…`).
* `mc_output.py`: outputs trained with Gaussian samples, evaluated deterministically.
* `crosscheck.py`: `exact.py` against `rate55/sim.py`.
* `lever.py`: the free-weight lever at one level.

All need `numpy` and `scipy`. Runtimes are seconds, except `j ≥ 14` in `run_tail.py`, which
takes minutes.
