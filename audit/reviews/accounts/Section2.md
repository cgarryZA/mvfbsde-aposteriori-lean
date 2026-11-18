## Section 2 (`MVFBSDE/PaperSpec/Section2.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers refer to `mft_fbsde_revision.tex` (arXiv v3). Every statement is a closed
proposition built on the definitions of `MVFBSDE/Setting.lean` to `Estimator.lean` and the
readings of `audit/READINGS.md`. Proofs and witnesses are listed in the sections at the end.

### Choices common to the section

- **Order of quantifiers.** The printed order: dimensions and `T`, the probability space and
  filtration, (where printed) the initial value, the generator and the constants of (H.1);
  then the constants of the statement (`N₀`, `C`, `c₀`); then `N`, the driver `W` (after `N`,
  DESIGN 6) and the rest. The constants of (H.1) are universally quantified with (H.1) as a
  hypothesis (READINGS row 19); since none of them occurs in a conclusion except through the
  family (2.3), whose `G, β₁, β₂` are "given in (H.1)", this is the printed "let ... be the
  constants in (H.1)(1)".
- **Positivity.** `0 < n`, `0 < m`, `0 < d` (as in Section 3: (H.1) takes `n, m, d ∈ ℕ`)
  and `1 ≤ N` (also `1 ≤ N₀`), because the paper's `ℕ` starts at 1; `0 < T` and `IsProbabilityMeasure P` explicitly. `Ω : Type`.
- **(H.1) when the initial value is quantified later.** Proposition 2.1 and Corollary 2.2
  assume (H.1) of the generator and quantify the initial value `ξ₀ ∈ L²(𝓕_0)` afterwards. Their
  hypothesis on the generator is (H.1) without its clause on `ξ₀`: `IsMeasurable`,
  `MonotonicityH1`, `LipschitzH1` and `CoeffIntegrability`, with `MemL2At P (𝓕 0) ξ₀` where the
  statement names `ξ₀`. This is equivalent to `∃ ξ, AssumptionH1 … ξ …` (take `ξ = 0`). Where
  the initial value is that of (2.1) and is not quantified again (Proposition 2.4, Theorem 2.5,
  the sentence on `λ = 1`), the hypothesis is `AssumptionH1 P 𝓕 T ξ₀ gen …` with `ξ₀` fixed
  first.
- **"Admits a unique solution in `𝒮_N`"**: existence of a tuple in `𝒮_N` solving the system,
  and any two such tuples agree almost surely at every index (`Tuple.AEEq`, READINGS row 23).
  "At most one" is the second half alone.
- **Sources** "(φ, ψ, γ) ∈ ℳ², η ∈ L²(𝓕_T)" are `Sources.Admissible`; `λ` is `lam`.
- **Adaptedness.** (H.1) as printed does not make the coefficients adapted (FINDINGS 1). Every
  result whose proof uses it has a clause "as printed" without it and one "with adapted
  coefficients" (`Generator.IsAdapted 𝓕 T`, `corrects`). In Proposition 2.1 both generators
  are made adapted in the corrected clause, since the proof expands the perturbation terms of
  the second one too. Lemma 2.3 and the sentence on `λ = 1` do not involve the coefficients'
  measurability and have no such pair. Why Proposition 2.1 as printed fails: a diffusion
  coefficient `L x s_i(ω)` on the `i`-th step, with `s_i` the sign of the next increment of `W`,
  makes `σ ΔW_i = L√τ x`, so two solutions with different initial values separate by a factor
  `(1 + L√τ)^N`, unbounded in `N`. In Lean this is a refutation in the formal class only
  (`Acceptance.stab_exp`, `Section2Refutations.lean`: the coin filtration is neither complete
  nor right-continuous), with no `refute` mark.
- **Squared quantities** are in `[0, ∞]` (`meanSq`, `errorSq`), `τ_N` enters as
  `ENNReal.ofReal (stepSize T N)` and `C` as `ENNReal.ofReal C` (READINGS rows 28–29).

### Proposition 2.1 (journal 2.4): `stab_exp`, `stab_exp_adapted`, `stab_exp_journal`

**Printed.** Under (H.1) for `(b, σ, f, g)` with constants `G, β₁, β₂`, there are `N₀` and
`C > 0` such that for every `N ≥ N₀` and `λ₀ ∈ [0, 1]`: if `(X, Y, Z, M) ∈ 𝒮_N` solves (2.3)
with `λ₀`, the generator, some sources and `ξ₀`, and `(X̄, Ȳ, Z̄, M̄) ∈ 𝒮_N` solves (2.3) with
`λ₀`, a second generator satisfying (H.1)(3), other sources and `ξ̄₀`, then the squared error
between them is at most `C` times: `𝔼|ξ₀ − ξ̄₀|²`, plus the squared `L²` norm of
`λ₀(g − ḡ)(X̄_N, ℙ_{X̄_N}) + η − η̄`, plus `τ_N` times the sum over steps of the squared norms of
`λ₀(f − f̄) + γ_i − γ̄_i`, of the drift term, and of `λ₀(σ − σ̄) + ψ_i − ψ̄_i`, all coefficients
at `(t_i, Θ̄_i, ℙ_{Θ̄_i})`.

**The drift term.** arXiv v3 opens a parenthesis after `λ₀` and does not close it (l. 1268).
`stab_exp` reads it as `λ₀(b − b̄) + φ_i − φ̄_i`, the form of the other three terms and of the
proof (Lemma A.2); `stab_exp_journal` takes the journal's closing, `λ₀(b − b̄ + φ_i − φ̄_i)`.
The journal printing is false at `λ₀ = 0` (FINDINGS 2): two systems differing only in `φ` have a
positive left side and a zero right side. `stab_exp_journal` keeps the rest of the printed
statement, without adaptedness, and is a clause to be refuted (it gets a `refute`, never an
`accept`). Its refutation `Acceptance.stab_exp_journal` (`Section2.lean`) does not lean on
non-adapted or non-measurable coefficients: at `λ₀ = 0` it takes the same adapted linear
generator for both systems and sources differing only in `φ`. It lies on the coin space, which
is not complete, so it is a refutation in the formal class and carries no `refute` mark yet.

**The second generator is measurable** (READINGS row 35). The paper asks the second generator
only "(H.1)(3)", but the bound takes expectations of its coefficients at `Θ̄_i`, which are
defined only for random variables; and "generator" refers to (H.1) (l. 863), whose preamble
makes the coefficients measurable. The printed specification is incomplete, and the hypothesis
makes the printed expectations defined; it does not correct a false claim. A reviewer observed
that without it the Lean statement, whose right side is a sum of lower integrals, fails through
a non-measurable second drift and diffusion (a Bernstein set) that leave every right-hand term
zero; that concerns the encoding, not Proposition 2.1, which is not shown false by it. All three
clauses now assume `gen'.IsMeasurable T`; for `stab_exp_adapted` this is implied by
`gen'.IsAdapted` and is kept so that the clause differs from `stab_exp` by adaptedness alone.

**Representation.** The second system's data are primed (`u'`, `gen'`, `s'`, `ξ₀'`). Its
initial value lies in `L²(𝓕_0; ℝ^n)`; the printed `ℝ^m` is a typo (DESIGN 14), since `X̄_0` is
in `ℝ^n`. The second generator is asked `IsMeasurable` (above) and `CoeffIntegrability` (item
(3) of (H.1) for the coefficients; its `ξ` clause concerns the initial value, quantified
separately). The left side
is `errorSq P T N u u'` (READINGS row 29); `Θ̄_i` is `u'.Θ i` and its law `law P (u'.Θ i)`. Each
system is given by `InSN` and `SolvesLambda` with the same `lam`, `G`, `β₁`, `β₂` and `W`.

**Witness needs.** A concrete space with a driving martingale for each `N ≥ 1`; a generator
satisfying `IsMeasurable`, `MonotonicityH1` (with constants meeting `MonotonicityConstants`),
`LipschitzH1`, `CoeffIntegrability` (and `IsAdapted` for the adapted clause); `λ₀ ∈ [0, 1]`;
two tuples in `𝒮_N` solving (2.3) for admissible sources and `L²(𝓕_0)` initial values, the
second for a generator with `CoeffIntegrability` (and `IsAdapted`), not both trivial. The linear
generator (`Examples/LinearGenerator.lean`) at `λ₀ = 0` with zero sources and two initial values
needs solutions of the linear system, i.e. Lemma 2.3 at that instance.

### Corollary 2.2 (journal 2.5): `uniqueness_bwd_imp`, `uniqueness_bwd_imp_adapted`

**Printed.** Under (H.1) there is `N₀` such that for every `N ≥ N₀`, `λ₀ ∈ [0, 1]`, sources and
`ξ₀ ∈ L²(𝓕_0; ℝ^n)`, (2.3) with `λ₀` has at most one solution in `𝒮_N`. **Lean**: two tuples
in `𝒮_N` solving (2.3) with the same data agree almost surely at every index. Whether the
printed statement fails without adaptedness is not known to me; the pair of clauses follows the
rule for results whose proof (here through Proposition 2.1) uses it. **Witness needs**: as for
Proposition 2.1 with one generator, plus a solution of (2.3) to compare.

### Lemma 2.3 (journal 2.6): `linear_existence`

**Printed.** For `β₁, β₂ ≥ 0`, a full-rank `G ∈ ℝ^{m×n}` and `ξ₀ ∈ L²(𝓕_0; ℝ^n)`, for every
`N` and all sources, (2.3) with `λ = 0` has a solution in `𝒮_N`. **Lean**: as printed, full
rank as `G.rank = min m n` (READINGS row 14). (2.3) is defined with a generator, multiplied by
`λ = 0`; the proposition quantifies over every generator after the sources (at `λ = 0` the
equations do not depend on it, so this is the printed claim). No (H.1) and no constraint between
`m` and `n` is assumed, as printed. **Witness needs**: a space with a driving martingale,
`β₁, β₂ ≥ 0`, a full-rank `G`, `ξ₀ ∈ L²(𝓕_0)` and admissible sources (zero sources and a
nonzero `ξ₀` would do); no generator condition.

### Proposition 2.4 (journal 2.7): `moc_bwd_imp`, `moc_bwd_imp_adapted`, `moc_bwd_imp_dependence`, `moc_bwd_imp_dependence_adapted`

**Printed.** Under (H.1), with `N₀` "the natural number in Proposition 2.1" and `N ≥ N₀`: if
for some `λ₀ ∈ [0, 1)` (2.3) is uniquely solvable in `𝒮_N` for all sources, then there is
`c₀ ∈ (0, 1)`, depending only on `T, L, G, α, β₁, β₂`, such that (2.3) is uniquely solvable for
all sources at every `λ ∈ [λ₀, λ₀ + c₀] ∩ [0, 1]`. The initial value is that of (2.1), not
quantified again.

**The threshold.** The proposition asserts `∃ N₀` after the generator, not that every
threshold serving Proposition 2.1 serves here. This under-claims: the identification of the two
thresholds is lost. Stating it would require restating Proposition 2.1's conclusion inside, and
for a generator for which Proposition 2.1 has no threshold (one that is not adapted, under the
expected refutation) the strong reading would be vacuously true. Recorded as READINGS row 37; that `N₀`
(here and in Propositions 2.1, Corollary 2.2, Theorem 2.5) is chosen before the driving
martingale, uniformly over the drivers on `π_N`, is row 38.

The strong reading is stated outside the inventory's printed clauses
(`MVFBSDE/PaperSpec/Section2Inherited.lean`): `StabilityFrom P 𝓕 T gen G β₁ β₂ N₀ C` is the
body of `stab_exp` after its two existentials (`stab_exp_iff`, by `Iff.rfl`), and
`moc_bwd_imp_inherited` is `moc_bwd_imp` for every `N₀` and `C` with `StabilityFrom`. With
adapted coefficients it is proved and is a clause (`moc_bwd_imp_inherited_adapted`, with a
witness on the coin space). As printed it is neither proved nor refuted: its hypothesis fails
at the counterexample of `moc_bwd_imp_admissible` (`moc_bwd_imp_inherited_futureDrift`,
`MVFBSDEContinuous/Acceptance/PrintedRefutationsInherited.lean`: on the grids with `K²` steps
a second generator whose diffusion reads the sign of the current Brownian increment has a
deterministic solution growing like `(1 + 1/K)^i`, against the zero solution), so that
counterexample does not reach this reading. The same construction defeats the printed estimate
for the adapted `constDrift` (`stabilityFrom_fails_adapted`): Proposition 2.1 as printed fails
through its second generator alone, which the printed statement does not ask to be adapted. The reading is
settled on two classes (`MVFBSDEContinuous/Acceptance/InheritedVacuity.lean`). On a space with
"cheap" drivers on arbitrarily fine grids (`HasCheapDrivers`: a unit increment can be produced
from `ΔW_i` at a mean-square cost of order `τ^{-3/2}`; drivers with `|ΔW_i|² ≥ cτ`, such as
sign walks, are cheap, and every Brownian setting has them) `StabilityFrom` fails for every
generator with (H.1)(2) and (H.1)(3) (`not_stabilityFrom_of_hasCheapDrivers`,
`BrownianSetting.not_stabilityFrom`), so the clause holds vacuously; and for adapted generators
it is the proved correction (`moc_bwd_imp_inherited_of_adapted_or_cheap`; the dependence clause
on the cheap class only, `moc_bwd_imp_dependence_inherited_of_cheap`). The hypothesis is not
unsatisfiable in general: on a space carrying no driving martingale `StabilityFrom` holds
(`exists_stabilityFrom`, the one-point space), where the conclusion is vacuous too. Open: a
generator that is not adapted on a space that carries a driver for the given grid and has no
cheap drivers with one constant on arbitrarily fine grids (drivers on finitely many grids only,
or drivers whose increments vanish with high probability); and, for the dependence clause, every
instance without cheap drivers. A threshold for stability against the same generator only,
which the continuation argument uses, is not examined.

With adapted coefficients, the paper's reading is `moc_bwd_imp_dependence_inherited_adapted`
(`MVFBSDE/PaperSpec/Section2Justified.lean`): after the constants `n, m, T, G, α, β₁, β₂, L`
there are `C > 0` and `c₀ ∈ (0, 1)`, before the dimension `d`, the space and the generator,
such that (a) the adapted estimate of Proposition 2.1 holds for every instance from some
threshold with the constant `C` (`UniformStabilityAdapted`; `stab_exp_dependence_adapted` is
this for Proposition 2.1 alone), and (b) for every instance, every threshold `N₀` from which
that estimate holds with `C`, and every `N ≥ N₀`, the continuation step of length `c₀` holds.
The threshold is chosen for each instance, as the paper does not say that Proposition 2.1's
`N₀` is uniform. It implies `moc_bwd_imp_dependence_adapted`
(`moc_bwd_imp_dependence_adapted_of_inherited`). Not reviewed.

**Constants.** `moc_bwd_imp` has `c₀` where printed: after `N`, `W` and `λ₀`. The dependence
clause states the printed "depending only on" in the uniform order: `c₀` chosen from
`n, m, T, G, α, β₁, β₂, L` before `d`, the space, `ξ₀`, the generator, `N₀`, `N`, `W` and
`λ₀`. The dimension `d` is not among the printed dependencies and comes after `c₀`; `n, m` are
fixed by `G`. Each has its adapted clause.

**Witness needs**: (H.1) with `ξ₀` (`AssumptionH1`) on a space with driving martingales, (and
`IsAdapted`); a `λ₀ ∈ [0, 1)` at which (2.3) is uniquely solvable for all sources (`λ₀ = 0`
needs Lemma 2.3 and Corollary 2.2 at the instance).

### Theorem 2.5 (journal 2.8): `wp_bwd_imp`, `wp_bwd_imp_adapted`

**Printed.** Under (H.1), for all sufficiently large `N`, (2.1) has a unique solution in `𝒮_N`.
**Lean**: `∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ W` driving: existence of an `IsSolution` and almost sure
equality of any two. As printed it is false (FINDINGS 1: a drift looking at the sign of `W_T`);
`Acceptance.wp_bwd_imp` refutes it in the formal class only (`Section2Refutations.lean`, no
`refute` mark). **Witness needs**: `AssumptionH1` (and `IsAdapted`) on a space with driving
martingales for every `N`.

### The sentence after (2.3): `lambda_one_implies`

**Printed** (l. 1163): well-posedness of (2.3) at `λ = 1` implies that of (2.1). **Lean**: for
each `N ≥ 1` and `W`, if (2.3) at `λ = 1` is uniquely solvable for all admissible sources, then
(2.1) is uniquely solvable. Reading (mine): "well-posedness of (2.3)" is unique solvability for
all sources, as the continuation argument uses it; the zero sources give (2.1). (H.1) is kept
as the context assumes it, although the implication does not use it. **Witness needs**:
`AssumptionH1` and a `W`; the premise (unique solvability at `λ = 1`) is the content of
Theorem 2.5's proof, so a witness of the whole premise needs a solved instance.

### Remark 2.1: `rmk21_no_prp`

**Printed** (l. 888–896): discrete martingales such as `(W_i)` in general lack the predictable
representation property: for a martingale `U`, a process `Z` with `ΔU_i = Z_i ΔW_i` and
`Z_i ∈ L²(𝓕_{t_i})` may not exist. **Lean**: an existential, there are positive dimensions `m, d`,
`T > 0`, `N ≥ 1`, a probability space with a filtration, a driving martingale `W` and an adapted
square-integrable grid martingale `U` in `ℝ^m` with no adapted square-integrable `Z` in
`ℝ^{m×d}` representing its increments almost surely. The printed `Z_i ∈ L²(𝓕_{t_i}; ℝ^m)` has
the wrong dimension; `Z_i ΔW_i ∈ ℝ^m` needs `Z_i ∈ ℝ^{m×d}`. "In general" for martingales with
jumps is read as this existence; the claim about general jump martingales is informal. The
existential needs no witness; its proof is the inventory's three-point example.

### Remark 2.1: `rmk21_prp_M_zero`, `rmk21_bernoulli_prp`, `rmk21_bernoulli_prp_dim_one`

**Printed** (l. 903–911): when `W` has the predictable representation property, for example
Bernoulli processes with independent increments, and the filtration is the augmented filtration
generated by `W` and an independent initial σ-algebra, then `M = 0`, by the uniqueness of the
Kunita–Watanabe decomposition.

**`rmk21_prp_M_zero`.** The property is the one the remark defines: every adapted
square-integrable `ℝ^m`-valued grid martingale has such a `Z`. The filtration hypothesis is
read at grid times (processes are their grid values, READINGS row 6): there is `𝓖 ≤ m0`
independent of `σ(W_0, …, W_N)` with `𝓕_{t_i} = 𝓖 ∨ σ(W_0, …, W_i) ∨ 𝒩` for every `i`, `𝒩`
the σ-algebra generated by the `m0`-measurable `P`-null sets ("augmented"; `m0` is not assumed
complete, READINGS row 1). Conclusion: the `M` of every tuple in `𝒮_N` is `0` almost surely at
every index. Reading (mine): the remark's `M` is the component of Definition 2.1, so the
conclusion is stated for every tuple of `𝒮_N`, which covers solutions of (2.1) and (2.3). The
proof needs only the representation property and strong orthogonality; the filtration
hypothesis is kept as printed.

**The Bernoulli example** (READINGS row 36). "Bernoulli processes with independent
increments" is read as: for each step `i` and coordinate `k` there are two reals `a, b` with
`ΔW_i^k ∈ {a, b}` almost surely; each increment is independent of `σ(W_0, …, W_i)`; the
filtration is as above; conclusion: the representation property. No symmetry and no common law
is asked: the covariance condition already makes each coordinate centred with variance `τ_N`,
and an asymmetric two-valued walk is a Bernoulli process too (an earlier version asked
`±√τ_N`, which a reviewer rightly found narrower than the text). The values may depend on `i`
and `k`. `rmk21_bernoulli_prp` is for every `d ≥ 1` and is false for `d ≥ 2`, refuted in the
paper's class at `d = 2` (`Acceptance.rmk21_bernoulli_prp`, `Examples/TwoCoins.lean`; two
independent coordinates give four values per step, and the product of the centred coordinates
is a martingale increment not of the form `Z ΔW`); `rmk21_bernoulli_prp_dim_one` is `d = 1`,
where it holds (a centred two-valued increment spans, with the constants, every function of
itself). The other reading, a two-valued vector increment, makes the hypothesis unsatisfiable
for `d ≥ 2` (its conditional covariance has rank at most one, not `τ_N I_d`), so the clause
would be vacuous there; the coordinatewise reading is the one under which the sentence says
something for every `d`, and a refutation of the printed clause says that it uses it.

**Witness needs**: a space with a driving martingale having the representation property and the
generated filtration, e.g. the coin walk (`Examples/Coin.lean`) with `𝓖` trivial; for the generation
hypothesis the coin filtration must be replaced by the one generated by the walk's coins at grid
times (the coin filtration also holds the coins off the grid).

### Warnings from `machinechecked check`

- `paper-reference`: the docstrings give the journal's numbers beside arXiv v3's, as the
  repository's rules ask; the check reads them as numbers of arXiv v3 (absent, or of another
  kind). The docstring of `stab_exp` cites the journal's Proposition 2.4, which in arXiv v3 is a
  different statement; it is not flagged.

`ENNReal.toReal` inside `LipschitzH1` (answered by `wasserstein2_lt_top`, READINGS row 9) and
the Bochner integrals inside `MonotonicityH1` (READINGS row 16) reach every proposition through
the definitions. The only division is `τ_N = T / N`, with `1 ≤ N`; there is no real supremum
or `toReal` in the statements, and the suprema in `errorSq` and of σ-algebras are in complete
lattices.

### Refutations and the proof of `rmk21_no_prp` (`MVFBSDE/Acceptance/Section2.lean`)

- `stab_exp_journal` is refuted (`Acceptance.stab_exp_journal`). Coin space, `T = 1`, the
  linear generator with `G = I_1`, `α = β₁ = β₂ = L = 1` (measurable, adapted), `λ₀ = 0`, the
  same generator for both systems, initial values `0`. First solution: `linSol` with zero
  sources (identically zero). Second: `driftTuple` (`Examples/DriftSource.lean`, deterministic:
  `X_i = 0` for `i < N`, `X_N = Y_i = e₁`, `Z = M = 0`) with `driftSources` (only `φ` nonzero).
  The journal's right side has every term multiplied by `λ₀ = 0` or a difference of equal
  sources, so it is `0`; the left side is at least `𝔼|Y_0 − Ȳ_0|² = 1`. This holds for every
  `N ≥ 1` and every `C` with the coin walk as the driving martingale, so it refutes also the
  weaker reading with `N₀`, `C` chosen after `W` (READINGS row 38). It says nothing about
  `stab_exp`: there the drift term keeps `φ_i − φ̄_i` outside the factor `λ₀`. The coin space
  is not complete and `coinFiltration` is not right-continuous, so the instance is outside the
  paper's usual conditions; the clause is therefore not marked refuted. A finite space cannot
  replace it: `Ω` and `𝓕` are chosen before `N₀`, and a driving martingale on `π_N` needs at
  least `2^N` atoms in `𝓕_{t_N}`. An instance in the class needs a complete space and a
  right-continuous filtration with information arriving densely in `[0, T]` (for example the
  augmentation `𝓕_t = ⋂_{u>t} σ(coins of index < u) ∨ 𝒩` of the completed coin space, with
  coin `t_{j+1}` driving step `j`).
- `rmk21_bernoulli_prp` is refuted (`Acceptance.rmk21_bernoulli_prp`) in dimension `d = 2`
  (the space is complete, the filtration right-continuous and contains the null sets),
  `m = 1`, `T = N = 1`, on two fair coins (`Examples/TwoCoins.lean`): `W_0 = 0`,
  `W_1 = (ε₁, ε₂)`; the filtration is trivial at `t_0` and everything at `t_1`, which is the one
  generated by `W`, `𝓖 = ⊥` and the (empty) null sets. Each coordinate of `ΔW_0` takes two
  values, `ΔW_0` is independent of `W_0`, and `E[ΔW_0 ΔW_0^*] = I_2`. The martingale
  `U_1 = ε₁ ε₂` would need a constant `Z_0 = (z₁, z₂)` with `ε₁ ε₂ = z₁ ε₁ + z₂ ε₂` at all four
  outcomes; `(+,+)` and `(−,−)` give `z₁ + z₂ = 1 = −(z₁ + z₂)`. It is a counterexample to
  the reading with independent two-valued coordinates in dimension `d ≥ 2`, at `d = 2`; it says
  nothing against the scalar example or against "the representation property gives `M = 0`".
- `rmk21_no_prp` is proved (`Acceptance.rmk21_no_prp`) by the same two-coin instance.

### Proofs of Corollary 2.2, the sentence on `λ = 1` and Theorem 2.5 (`MVFBSDE/Acceptance/Section2WellPosedness.lean`)

What the printed arguments leave out, classified, and how the formal proofs supply it. No typo,
gap or false step was found in these three arguments.

- **Corollary 2.2** (`uniqueness_bwd_imp_adapted`; the printed proof is the sentence at
  l. 1285–1288: take the barred data equal to the unbarred ones in Proposition 2.1). *Routine
  justification omitted*: the left side of Proposition 2.1 controls the martingale component only
  at the last index (`𝔼|M_N − M̄_N|²`), so it gives `M_N = M̄_N`, not `M_i = M̄_i` for `i < N`; the
  formal proof recovers the earlier indices from the martingale property,
  `M_i = 𝔼[M_{i+1} | 𝓕_{t_i}]`, by backward induction (`ae_eq_of_isGridMartingale_last`).
  Equality of `Z_i` uses `τ_N > 0`. Only the adapted clause is proved, since it goes through
  Proposition 2.1 with adapted coefficients.
- **The sentence on `λ = 1`** (`lambda_one_implies`, "clear" at l. 1163). *Routine
  justification omitted*: with `λ = 1` and the zero sources the `(1 − λ)` terms vanish and (2.3)
  is (2.1) (`solvesLambda_one_zero_iff`); the zero sources are admissible (*integrability
  justified explicitly*, `zero_sources_admissible`). Neither (H.1) nor adaptedness is used, so the
  printed clause is proved as it stands.
- **Theorem 2.5** (`wp_bwd_imp_adapted`; the printed proof is the sentence at l. 1477–1479
  combining Corollary 2.2, Lemma 2.3 and Proposition 2.4). *Routine justifications omitted*:
  (1) the finitely many continuation steps need one step length for every `λ₀`; the statement of
  Proposition 2.4 chooses `c₀` after `λ₀` (`moc_bwd_imp`), so the iteration rests on its "depending
  only on `T, L, G, α, β₁, β₂`" (the dependence clause, and the lead-in at l. 1353–1358), not on
  its main conclusion. The formal proof uses the continuation step with
  `c₀ = contLength C K`, fixed before `λ₀` (`uniquelySolvable_of_assumptionH1`), and steps
  `λ₀ ↦ λ₀ + c` with `c ≤ c₀` and `λ₀ = max(λ − c₀, 0)`, `⌈1/c₀⌉` times. (2) The thresholds of
  Corollary 2.2 and Proposition 2.4 are both that of Proposition 2.1, so one `N₀` serves; the
  formal proof takes it from Proposition 2.1. (3) Lemma 2.3 needs `β₁, β₂ ≥ 0` (and a full-rank
  `G`), which (H.1)(1) supplies; the uniqueness at `λ = 0` is Corollary 2.2. (4) The last step
  is the sentence on `λ = 1`. The proof goes through Proposition 2.1 with adapted coefficients,
  so only the adapted clause is proved; the printed clause has a refutation,
  `Acceptance.wp_bwd_imp : ¬ PaperSpec.wp_bwd_imp` (`Section2Refutations.lean`), in the formal
  class only, so the inventory gives it no `refute` mark.

**Witnesses** (coin space of `Section2.lean`, `T = 1`, the linear generator, `G = I_1`,
`α = β₁ = β₂ = L = 1`, initial value `coinInit`). `lambda_one_implies_hypotheses`: (H.1), and for
every `N` past some `N₀` the coin walk is a driving martingale and (2.3) at `λ = 1` is uniquely
solvable for all admissible sources. `moc_bwd_imp_hypotheses` (also for the dependence clause):
the same with unique solvability at every `λ₀ ∈ [0, 1)`; `moc_bwd_imp_adapted_hypotheses` adds the
adaptedness of the linear generator. Each holds for all large `N`, so for every threshold the
statements may choose; the unique solvability comes from the proof of Theorem 2.5 with adapted
coefficients at this instance (`coin_uniquelySolvable`), not from a hand-made solution.

### Proofs of Remark 2.1's representation claims (`MVFBSDE/Acceptance/Remark21.lean`)

- `rmk21_prp_M_zero` is proved as printed. With `ΔM_i = Z_i ΔW_i` from the representation
  property, the one-step identity (`integral_inner_step`, with `𝔼_i[ΔM_i] = 0` and strong
  orthogonality `𝔼_i[ΔM_i ΔW_i^*] = 0`) gives `𝔼|ΔM_i|² = 𝔼⟨Z_i ΔW_i, ΔM_i⟩ = 0`, and `M_0 = 0`
  closes the induction. The remark justifies `M = 0` by the uniqueness of the Kunita–Watanabe
  decomposition; the formal argument is that uniqueness in its one-step form. The filtration
  hypothesis and the independence of `𝓖` are not used: the printed claim holds without them.
  Classification of the printed argument: a correct sketch, routine steps omitted.
- `rmk21_bernoulli_prp_dim_one` is proved as stated. The remark gives no argument for the
  example. The formal proof: `Z_i = τ_N⁻¹ 𝔼_i[ΔU_i ΔW_i]` (`zPart`), and the remainder
  `R = ΔU_i − Z_i ΔW_i` has `𝔼_i[R] = 0`, `𝔼_i[R ΔW_i] = 0`. The filtration hypothesis gives
  `𝓕_{t_{i+1}} ≤ 𝓕_{t_i} ∨ σ(ΔW_i)` (`W_{i+1} = W_i + ΔW_i`); on the π-system of sets
  `A ∩ {ΔW_i ∈ B}`, `A ∈ 𝓕_{t_i}`, the indicator of `{ΔW_i ∈ B}` is almost surely affine in
  `ΔW_i` (two values), so `∫_S R = 0` for each such `S`, then for all of `𝓕_{t_{i+1}}` (Dynkin),
  and `R = 0` since `R` is `𝓕_{t_{i+1}}`-measurable. Not used: the independence of the
  increments from the past and of `𝓖` from `W` (hypotheses of the statement as printed, kept).
  So the scalar example holds under weaker hypotheses than printed; nothing in the statement
  is changed.

### Refutations in the paper's class (`MVFBSDEContinuous/Acceptance/PrintedRefutations.lean`)

Author's account, not a review. The clauses `stab_exp`, `stab_exp_journal`,
`uniqueness_bwd_imp`, `moc_bwd_imp`, `moc_bwd_imp_dependence` and `wp_bwd_imp` carry `refute`
marks naming the `*_admissible` theorems of this module. Each fixes the space, the filtration
and the generator before its threshold, so the counterexample uses **one** setting for every
`N`: the completed Wiener space of `exists_complete_setting`, with the augmented Brownian
filtration `S.filtration` (complete space; every `𝔽_t` contains the null sets; right-continuous;
equal to the completed natural filtration, `Filtration/Blumenthal.lean`). The generators are
measurable jointly in `(ω, t, θ, μ)`, satisfy all of (H.1) (monotonicity included) and are not
adapted; these facts are one theorem, `printed_refutations_setting`. Dimensions are `1`, `T = 1`.

- **How one coefficient serves every `N`.** `c(·, t)` cannot read the increment of the current
  step on every grid `π_N`: a grid time of `π_N` is one of `π_{kN}` for every `k`, whose step
  tends to `0`, and `𝔽` is right-continuous. It can on the prime grids: `j/p` with `p` prime,
  `0 < j < p` determines `(p, j)` (`isPrimeCell_unique`), and `S.primeSign w` takes at `j/p` the
  value `w(p, j) · sgn⁺(B_{(j+1)/p} − B_{j/p})`, and `0` elsewhere (in particular at `t = 0`,
  where Blumenthal's law forbids reading the future). It is jointly measurable because it is
  constant off a countable set of times. The driving martingale on `π_p` is the sign walk
  `ΔW_i = √τ_p sgn⁺(B_{t_{i+1}} − B_{t_i})`, a driving martingale for `𝔽` on every grid
  (`isDrivingMartingale_signWalk`; it uses that a centred Gaussian has no atom and is
  symmetric). The statements quantify over every driving martingale after `N`, so choosing it is
  allowed. A threshold statement fails as soon as some `N ≥ N₀` fails, and primes are unbounded.
- **Proposition 2.1, both printings** (`stab_exp_admissible`, `stab_exp_journal_admissible`):
  `futureGrowth` (`b = 0`, `σ = −z + c x`, `f = x`, `g = x`, weight `1`; (H.1) with `G = I_1`,
  `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`), `λ₀ = 1`, the same generator and zero sources in both
  systems, initial values `0` and `1`. The zero tuple and `shiftTuple p` (`X_i = (1 + √τ_p)^{i−1}`,
  deterministic) solve; the squared error is at least `p − 2`, the right side is `C`. The drift
  terms of both printings vanish, so the journal's parenthesis plays no role here; the earlier
  refutation of the journal printing at `λ₀ = 0` (coin space) stays in the formal class.
- **Corollary 2.2** (`uniqueness_bwd_imp_admissible`): `futureCoupling` (`b = −y`,
  `σ = −z + c y`, `f = x`, `g = x`, (H.1) with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2`, `L = 2`),
  `λ₀ = 1`, zero sources, `ξ₀ = 0`. On `π_p`, `p ≥ 64`, with weights `w(p, j) = designW p j ∈
  [0, 1]`, the zero tuple and the deterministic `designTuple p` both solve (2.1) and differ at
  `t_p` (`X_p ≥ 1/2`). The design: `X_j` linear in `j` for `j ≥ 1` with slope `κ τ`,
  `κ = 2(1 + 2τ − τ²)/((1 − τ)(3 − 2τ))` chosen so that `Y_p = X_p`, and `w_j = √τ (κ + Y_j)/Y_j`
  so that `X_{j+1} − X_j = (−τ + w_j √τ) Y_j`. This settles the question left open above: without
  adaptedness, uniqueness fails too, not only existence. It also refutes the uniqueness half of
  Theorem 2.5.
- **Theorem 2.5** (`wp_bwd_imp_admissible`) and **Proposition 2.4, both clauses**
  (`moc_bwd_imp_admissible`, `moc_bwd_imp_dependence_admissible`): `futureDrift`
  (`b = −y + sgn⁺(B_1 − B_{1/2}) x`, `σ = −z`, `f = x`, `g = x`; (H.1) with `G = I_1`, `α = 1`,
  `β₁ = β₂ = 1/2`, `L = 2`), initial value `1`, the Brownian grid as driving martingale (no prime
  grids needed; the sign read lies inside `[0, T]`). For `N ≥ 2` and `λ ∈ (0, 1]`, (2.3) with
  zero sources has no solution in `𝒮_N`: the first forward step would make
  `λ τ sgn⁺(B_1 − B_{1/2})` measurable for `𝔽_{t_1}`, `t_1 ≤ 1/2`, which an independent fair
  sign cannot be (`not_aeEq_incSign`). At `λ = 0` the system does not involve the generator and
  is uniquely solvable for all sources and all large `N` (Lemma 2.3, and Corollary 2.2 for the
  adapted generator with `c ≡ 1`, `futureDrift_uniquelySolvable_zero`), so the hypothesis of
  Proposition 2.4 holds at `λ₀ = 0` and no `c₀ > 0` serves.

What the refutations do not use: the uniformity over driving martingales of the Lean statements
beyond choosing one martingale per `N` (READINGS row 38); Lean's values for undefined
expressions (every quantity involved is finite and every solution is exhibited). The reviewers
are AI models of the author's family; nothing here is a human review, and none of these
refutations has been reviewed yet.
