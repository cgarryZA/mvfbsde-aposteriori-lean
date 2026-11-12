# Proposition 2.4: the proof (unfinished: it waits for Proposition 2.1)

Proposition 2.4 of arXiv v3 (Proposition 2.7 of the journal version), `RSZ:prop:moc_bwd_imp`.
Kernel checked is not reviewed. Nothing here is accepted: the two theorems below are
implications from Proposition 2.1, which is not proved yet, so no clause has an `accept` field.

## Done

`MVFBSDE/Continuation.lean` proves the continuation step outright, from a stability hypothesis:

- `uniquelySolvable_add`: for an adapted generator with (H.1)(2) and (H.1)(3), `N ≥ 1`, if (2.3)
  at `λ₀` is uniquely solvable in `𝒮_N` for all admissible sources (`UniquelySolvable`) and
  stable under a change of sources with constant `C ≥ 0` (`SourceStable`: two solutions satisfy
  `errorSq ≤ C · sourceGap`, the right side of Proposition 2.1 for one generator and one initial
  value), then (2.3) at `λ₀ + c` is uniquely solvable whenever `C c² K ≤ 1/4`, with
  `K = contConstant T G β₁ β₂ L = (2β₁²|G|²_F + 2β₂²|G|²_F + 8L² + 2|G|²_F)(3T + 4)`
  (Frobenius norm; a function of `T, G, β₁, β₂, L` only, not of `d`).

`MVFBSDE/Acceptance/Section2Continuation.lean`:

- `moc_bwd_imp_adapted_of_stab_exp_adapted : PaperSpec.stab_exp_adapted →
  PaperSpec.moc_bwd_imp_adapted`, with `c₀ = contLength C K = 1/(2√(CK + 1)) ∈ (0, 1)`.
- `moc_bwd_imp_dependence_adapted_of_uniform : UniformSourceStability →
  PaperSpec.moc_bwd_imp_dependence_adapted`. `UniformSourceStability` (in `Continuation.lean`)
  is Proposition 2.1 for one generator with the constant `C` chosen from
  `n, m, T, G, α, β₁, β₂, L` before `d`, the space and the generator: the form the printed proof
  invokes ("`C > 0`, depending only on constants in (H.1)").

Both use only `propext`, `Classical.choice`, `Quot.sound`. The statements are unchanged.

## Remaining (exact goals)

1. `theorem moc_bwd_imp_adapted : PaperSpec.moc_bwd_imp_adapted :=
   moc_bwd_imp_adapted_of_stab_exp_adapted stab_exp_adapted` as soon as
   `MVFBSDE.Acceptance.stab_exp_adapted : PaperSpec.stab_exp_adapted` exists (another agent);
   then `"accept": "MVFBSDE.Acceptance.moc_bwd_imp_adapted"` on the clause
   "with adapted coefficients".
2. `UniformSourceStability`. `PaperSpec.stab_exp_adapted` does not give it (its `C` comes after
   the space and the generator). The proof of Proposition 2.1 should be written so that it
   yields a constant from `n, m, T, G, α, β₁, β₂, L` alone (Lemma A.2's constant already
   depends on `G, β₁, β₂, L` only) and its `N₀` after the generator; then
   `theorem moc_bwd_imp_dependence_adapted : PaperSpec.moc_bwd_imp_dependence_adapted :=
   moc_bwd_imp_dependence_adapted_of_uniform h` and `accept` on the clause "dependence of the
   constants, with adapted coefficients". Only the same-generator case is needed.
3. Witnesses for the four clauses (need a `λ₀` at which (2.3) is uniquely solvable at the
   instance: `λ₀ = 0` from Lemma 2.3 and Corollary 2.2).
4. The clauses "as printed" (without adaptedness) are not addressed (FINDINGS item 1).

## How the formal proof goes (my reading of the printed one)

The map `I(θ)` = the solution of (2.3) at `λ₀` with the sources `contSources c s̄ θ` does not
depend on the martingale component of its argument, so the iteration runs on the triples
`(x, y, z)` with the distance `tripleErrorSq` (the `S_N` norm without `m_N`). The contraction is
`tripleErrorSq(Iθ, Iθ') ≤ errorSq(Iθ, Iθ') ≤ C · sourceGap ≤ C c² K · tripleErrorSq(θ, θ') ≤
tripleErrorSq(θ, θ')/4`. The fixed point is reached by Picard iteration by hand, not by
Banach's theorem on a metric space of classes: the increments decay like `4^{-k}`, each
component converges in `L²` to an `𝓕_{t_i}`-measurable limit (`exists_memL2At_tendsto`, from
the closedness of the `𝓕_{t_i}`-measurable classes in `L²`), and `I(θ*)` is at distance `0`
from `θ*` by the quasi-triangle inequality. Every solution at `λ₀ + c` solves (2.3) at `λ₀`
with the sources perturbed at itself (`solvesLambda_contSources_iff`), which gives uniqueness.

| printed step | Lean |
|---|---|
| `sec2:p24-norm` | `tripleErrorSq`, `exists_memL2At_tendsto`, `ae_eq_of_tripleErrorSq_eq_zero` |
| `sec2:p24-sources` | `contSources`, `solvesLambda_contSources_iff` |
| `sec2:p24-welldefined` | `contSources_admissible`, `memLp_of_isLipschitzW2` |
| `sec2:p24-stab` | `SourceStable`, `sourceStable_of_stab_exp_adapted` |
| `sec2:p24-lip` | `sourceGap_contSources_le`, `contConstant` |
| `sec2:p24-contraction` | `contLength`, `mul_sq_contLength_le`, `key` in `uniquelySolvable_add` |
| `sec2:p24-fixedpoint` | `uniquelySolvable_add` |

## What the formal proof makes explicit (my reading)

1. *Typo* (`sec2:p24-sources`): `γ^c_i` is printed with `-β₂ G z_i`; it must be `-β₂ G x_i`
   (as printed the term is ill-typed unless `n = m` and `d = 1`; FINDINGS item 7). With `x_i`
   the fixed point solves (2.3) at `λ₀ + c`.
2. *Routine justification omitted* (`sec2:p24-norm`): `𝒮_N` is a Banach space only as a space of
   almost-sure classes, and its completeness is not argued. The formal proof needs only the
   completeness of the triples in `∏ L²(𝓕_{t_i})`, since the map ignores `m`.
3. *Routine justification omitted, given adaptedness* (`sec2:p24-welldefined`): the perturbed
   sources must be admissible. Square integrability of `b(t_i, θ_i, ℙ_{θ_i})` follows from
   (H.1)(2)–(3) and `𝒲₂(ℙ_{θ_i}, δ₀)² = 𝔼|θ_i|²`. Their `𝓕_{t_i}`-measurability needs adapted
   coefficients, which (H.1) as printed does not state: the known omission of FINDINGS item 1,
   not a new finding. The clauses proved here assume `Generator.IsAdapted`.
4. *Gap, for the dependence clause only* (`sec2:p24-stab`): the proof takes from
   Proposition 2.1 a constant "depending only on constants in (H.1)", but Proposition 2.1 as
   printed asserts only a constant chosen after the generator (FINDINGS item 13). So the
   printed proof establishes the claim on what `c₀` depends on only if the proof of
   Proposition 2.1 gives a uniform constant; it plausibly does (it is built from Lemma A.2,
   whose constant is uniform), but that is a claim about a proof, not a statement. The formal
   proof isolates it as `UniformSourceStability`. The clause `moc_bwd_imp_adapted` (`c₀` after
   `N`, `W`, `λ₀`) needs only the statement of Proposition 2.1.
5. *Routine justification omitted* (`sec2:p24-lip`): the second inequality holds with another
   constant (`c² K` times the first `C`, `K` from (H.1)(2), `G`, `β₁`, `β₂` and `T` through
   `N τ_N = T`); the printed text reuses the letter `C`.
6. *Routine justification omitted* (`sec2:p24-contraction`): `c₀ = 1/√(2C)` lies in `(0, 1)` only
   when `2C > 1`, which holds after enlarging `C`. The formal `c₀ = 1/(2√(CK + 1))`.
7. *Routine justification omitted* (`sec2:p24-fixedpoint`): uniqueness at `λ₀ + c` is not argued;
   every solution at `λ₀ + c` is a fixed point of the map, and two fixed points coincide by the
   contraction and the uniqueness at `λ₀`. The value `λ = λ₀` (`c = 0`) is the hypothesis.

No false step. Hypotheses the proof of the step does not use beyond what the stability
estimate needs: the monotonicity (H.1)(1), the rank of `G`, `α`, the measurability of the
generator and the driving property of `W` enter only through Proposition 2.1, and of
`λ₀ ∈ [0, 1)` only `λ₀ ∈ [0, 1]` is used, also there.
