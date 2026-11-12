# Inventory digest: Introduction and notation (excerpt)

The modelling notes and risks of the reader of the Introduction; the table of entries was lost.

## 2. Modelling notes (what a Lean formalisation of this part must define)

The definitions below are my restatements. Every choice the paper leaves open is listed.

- **Setting** (732–740). Fix `T > 0`, a complete probability space, and a complete right-continuous
  filtration on `[0,T]`. Open: whether `F_0` is trivial (no: `xi_0` is random, and the filtration also
  carries the simulated sample paths); whether `F_T = F`. Section 4 instead takes the augmented
  filtration of `W` and an independent `F_0`. These agree only if the simulation information sits in
  `F_0`, and the paper does not say where it sits. Recommendation: use an abstract filtration with
  `F_0` arbitrary, and add the Section 4 restriction as a hypothesis only where it is needed.
- **Index sets and grid** (748–759). `Ncal = {0..N}`, `Ncal_{<N} = {0..N-1}`, `t_i = i T/N`. Take
  `N ≥ 1` (or `PNat`), because Lean's `ℕ` includes 0. The intro's estimator (1.2) is written on a
  general grid with steps `Δ_i`, but every theorem uses `pi_N`. Formalise (1.2) on `pi_N` (or on a
  general grid, specialised), and say which.
- **`E_i`** (760–763) is conditional expectation given `F_{t_i}`: componentwise on vectors, and an
  a.e. class. **`Δ U_i = U_{t_{i+1}} - U_{t_i}`** and **`U_i = U_{t_i}`** (764–774). The same
  symbols are also used for different things: `Δ_i` is a step length in (1.2); `X_1, X_2` are two
  random vectors (line 829) and `Θ_1, Θ_2` two inputs in (H.1).
- **Inner products and norms** (782–795). On matrices the inner product is `tr(z_1^* z_2)`, which
  gives the Frobenius norm. On triples it is the sum of the three inner products, so the norm is the
  L² product norm. **Mathlib's defaults differ**: products carry the sup norm, and matrices have no
  canonical norm instance. Use `EuclideanSpace`/`WithLp 2` and the Frobenius norm, or identify the
  triple with `R^{n+m+md}`. Every Lipschitz constant depends on this choice.
- **`L²(G; R^n)`** (802–805) is the space of G-measurable square-integrable random variables. Open:
  functions or a.e. classes. (H.1) evaluates `b` at elements of `L²`, so it needs representatives.
  The parameter `n'` at line 798 is never used.
- **`M²(0,T; R^n)`** (806–808) is the space of F-adapted square-integrable processes.
  "Square-integrable" is **undefined**: it could mean `E∫|U|²dt < ∞`, `sup_t E|U_t|² < ∞`, or
  `E|U_t|² < ∞` for each t. No joint measurability is required either. For grid processes (Section 2)
  the readings agree. For the continuous solution of (1.1) they differ, and Remark 4.1, `ERR` and
  `R_pi` (a max over `t`) need at least `sup_t E|X_t|²`, `sup_t E|Y_t|² < ∞` and progressive `Z`.
- **`P_2(R^n)` and `W_2`** (809–820): finite second moment, and the inf over couplings. **Mathlib
  has no Wasserstein distance**, so it must be defined. Also needed: a measurable structure on `P_2`
  (the generator must be measurable in `μ`, and the paper never names a σ-algebra), and the
  identification of laws on `R^n × R^m × R^{m×d}` with `P_2(R^{n+m+md})`.
- **The continuous MV-FBSDE (1.1)** (346–380). The solution concept is not fixed here; Section 4
  uses `M²`. Open: equality for each t a.s. versus indistinguishable; the version of `Z` that the
  marginal law `Law(Z_s)` uses. Typo: the generator is listed as `(b,σ,g,h)`, but the equation uses
  `f`.
- **The estimator (1.2)** (495–533). It is a definition, and Theorem 4.2 and Section 5 use it.
  Requirements left implicit: the approximation lives on the same probability space as `xi_0` and
  `W`, and it is square integrable, so that `Law(Θ̂_{t_j}) ∈ P_2`. The notation mixes the index
  `Ẑ_j` with times (`Ŷ_T`). Section 3 asserts that (3.1) reduces to (1.2) when `M̂ = 0`. That holds on
  `pi_N`, with `Δ_j = τ_N`.
- **W₂ coupling bound** (827–831) is a formal lemma: `W_2(μ_1,μ_2)² ≤ E|X_1-X_2|²` when `X_1, X_2`
  are on a common space. No proof is given; the joint law is a coupling. Sections 2–4 use it
  everywhere.

## 3. Dependency order (edges `A -> B`: B uses A)
## 4. Risks

1. **Places where the intro claims more than the theorems** (each is its own formal entry):
   - The abstract and lines 557–565 omit "for N large enough" for the upper bound (Theorem 3.2).
   - Line 576 omits the term `ω̄(τ_N)²` and hypothesis (H.2) of Theorem 4.2.
   - Lines 482–486 claim coverage of "arbitrary approximations of Brownian increments" for the
     continuous problem. Theorem 4.2 assumes `W` is Brownian, so this is not covered.

   Decide whether to formalise these as stated (they are false or unproved as stated, at least
   literally) or to record them as informal claims, cross-referenced to the theorems.
2. **Definition of `M²`**: the meaning of "square-integrable" is a real choice, and it affects
   Section 4.
3. **Norms**: the L² product norm and the Frobenius norm are not Mathlib's defaults. A silent
   sup-norm would change every constant, though not the truth of the statements.
4. **`W_2`**: Mathlib has no Wasserstein distance, so this is the main piece of infrastructure.
   Measurability in the measure argument is never specified.
5. **The filtration and simulation randomness** (736–740) interact with Section 5. With training
   samples in `F_0`, the law in the estimator is the unconditional one, while the experiments use the
   conditional one.
6. **Footnote on non-uniform grids** (776–778): an unproved, unspecific claim. I recommend recording
   it as out of scope.
7. **Typo `h` for `f`** in the generator list (lines 378, 383).
