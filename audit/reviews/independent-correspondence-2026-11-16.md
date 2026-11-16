# Independent paper-first correspondence review, 16 November 2026

Reviewed repository: `cgarryZA/mvfbsde-aposteriori-lean`, commit
`9a96877246c009127b281d6d18c0c4b2a416c4da`. Paper: Reisinger, Stockinger and Zhang,
arXiv:2007.07731v3; statement numbers below use that version.

## Assessment

The inspected core formalisation is substantially supported by this review. Six fresh
paper-first reviewers found no new blocking mathematical mismatch in their assigned core
definitions, statements and selected proof paths. They independently confirmed the endpoint
obstruction in Theorem 4.2 and the failure of the Cucker–Smale example to satisfy literal H.1.

An unqualified claim that the entire paper is fully checked remains premature. The inventory
is linked throughout, but the source-to-solution measurability transfer retains an explicit
premise, a separately stated literal continuation reading is open at positive parameters,
and several refutations depend on stated readings of the paper. Formal review obligations and
independent build evidence remain outstanding.

A faithful proof of a printed claim's negation counts as a completed mathematical disposition
of that claim. The concern here is whether the precise claim and its domain match the paper,
not whether a false printed formula has a positive proof.

## Method and coverage

Each reviewer began in a fresh context with only the original paper and an assigned scope.
Each saved an interpretation before receiving the repository location and pinned source.
The initial readings remained unchanged. Source comparison preceded consultation of prior
accounts where those accounts were consulted. The coordinating reviewer then reconciled
overlapping findings and checked the inventory, axiom report and CI state.

These are AI reviews, not human reviews. This is a supplemental source review, outside the
MachineChecked review/promotion protocol. No markers were written or promoted. No Lean build,
kernel replay or fresh `machinechecked check` was executed in this environment. The review
did not recursively re-audit every imported stochastic-calculus lemma or reproduce experiments.

| Review area | Main comparisons | Result and limit |
|---|---|---|
| Section 2 | H.1, scheme, stability, uniqueness, linear construction, continuation, driver and martingale readings | Corrected grid statements and principal proof paths supported; literal Proposition 2.4 has a remaining positive-parameter branch. |
| Section 3 and nonuniform estimates | Residuals, auxiliary tuple, both bounds, constant dependence, partition specialization | No new discrepancy in inspected results; nonuniform coverage is the Section 3 estimator bounds. |
| Continuous definitions and bridges | Brownian filtration, laws, M², Itô solution predicate, conditional averages, finite-horizon and representative transfers | Existing bridges resolve several former objections; the joint-law measurability interface still needs its source-side derivation. |
| Section 4 | Proposition 4.1, Theorem 4.2, Corollary 4.3, Remark 4.3, constant dependence, counterexamples | Main inspected constructions preserve solution membership and quantifier order; literal and adapted statements remain distinct. |
| Appendix and Remark 4.1 | A.2/A.3 estimates, epsilon dependence, regularity, A.3 counterexample | No epsilon-order defect found; A.3 counterexample requires the grid-martingale reading. |
| Section 5 | Models, explicit fields and domains, hybrid recursion, regression, rate comparison, reduction and terminal losses | No new substantive mismatch with the qualified account; the rate counterexample is proved below not to be a positive-sample Picard output. |

The inspection is strongest at statement interfaces, definitions, counterexample admissibility,
quantifier order and principal proof constructions. It is not a line-by-line certification of
every supporting proof. Literature and empirical scope exclusions do not become formal theorems
through this review.

## Mechanical evidence at the pin

The [inventory] contains 46 formal claim groups with 106 clauses. Every such clause has an
acceptance or refutation link. This is complete linkage of the inventoried targets; it does
not establish semantic completeness of every sentence or plausible reading of the paper.

The [axiom report][axioms] contains 205 linked rows: 62 acceptance, 44 refutation and 99 witness
rows, covering 197 distinct declarations. Its name set covers the current inventory links and
reports only `propext`, `Classical.choice` and `Quot.sound`. Its header identifies
`9fddc42614292e8e48b0942d180a4716c0ecb802` with uncommitted Lean changes. The report should be
regenerated from the final clean revision for an independently reproducible release record.

A textual scan of the 11 Lean files changed since `8bec3a43` found no explicit `sorry`,
`admit`, custom `axiom`, `native_decide`, `implemented_by` or `unsafe` occurrence.
This is a limited source scan, not a replacement for transitive axiom checking or compilation.

The [plan] reports MachineChecked's statuses as 20 “formal: accepted”, 22 “refuted as printed;
corrected statement proved”, one “a printed variant refuted; corrected statement proved”, two
“refuted as printed”, and one “formal: proved, review pending”. It reports 311 review obligations:
260 definitions and 51 propositions. Those are review units, not 311 missing mathematical proofs.
The recorded promoted reviews are by AI models of the author's family, not human reviewers.

[CI run 43880835477](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/actions/runs/43880835477)
at the reviewed pin has a failed paper-guard job with no executed steps and a skipped
MachineChecked job, also with no steps. It supplies no independent build result; it does not
show a Lean compilation failure.

## 1. Finish the source-to-solution measurability bridge

**Status:** known formal correspondence obligation, narrowed by the present review.
Tracked by [#14](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/14).

The core [generator predicates][generator] give measurability at fixed time and law, and
adaptedness at fixed law. The newer [`IsMeasurableLawσ` predicate][sigma] asks for joint
measurability on the P² law domain and adapted joint measurability in state and law. The
[modification theorem][modification] and [M² estimate wrappers][sigmawrappers] still assume it.

That is not a demonstrated substantive extra restriction on the paper's intended adapted
class. The paper's measurability preamble is genuinely joint. In finite dimensions, state
times P² with W₂ is separable. Lipschitz continuity in state and law, adapted sections and a
countable dense set give the standard route to joint adapted measurability. Completion and
ambient joint measurability handle the common exceptional sample-point null set.

The formal work still needs to connect those facts: encode the paper-facing joint measurability
with its P² Borel structure; identify that sigma-field with the measure-evaluation sigma-field
used by the implementation; derive the required adapted joint measurability or prove a
suitable null-set modification and invariance lemma.

**Recommended next step:** prove that bridge before redesigning all Section 4 statements.
It is a standard mathematical route, but the missing topology/measurability infrastructure may
take substantial Lean work. Raw section measurability alone should not be silently substituted
for the paper's joint premise.

Other former domain objections are already addressed. The [H.2 integrability bridge][integrability]
relates product-M² and pointwise coefficient integrability. The [finite-horizon Itô transfer][finitehorizon]
constructs adapted approximations and identifies the integral; [finite-horizon estimates][horizonbounds]
then transfer actual solutions. Continuous paths and an S² norm should not be imposed merely
because the paper says M².

## 2. Keep literal Proposition 2.4 visibly open where it is open

**Status:** known coverage decision, not a newly discovered incorrect Lean theorem.
Relevant to [#7](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/7) and the
grid/full-time reading discussion in [#9](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/9).

The [literal proposition][literal] uses the full-time solution-space interpretation.
The [zero-parameter result][zeropremise] rules out its all-forcing solvability premise at
λ₀ = 0. The [subsequent equivalence][positivebranch] reduces the remaining implication to
0 < λ₀ < 1. Its positive branch invokes the positive-parameter implication as an assumption;
it does not discharge that implication.

A false premise at zero makes that branch vacuously true. It neither refutes nor proves the
remaining positive-parameter continuation assertion. The corrected grid theorem and its
separate literal-H.1 refutation remain valid results for their declared grid interpretation.

**Action:** either settle the positive branch, or explicitly delimit the formalisation's
chosen interpretation and list this literal alternative as unresolved. A broad completion
claim must not use “no inventoried claim open” to erase an already identified open alternative
that was left out of the inventory. This does not require formalising every imaginable reading.

## 3. Preserve the precise scope of Lemma A.3

**Status:** supported refutation under a declared reading; one stale account paragraph.

The [A.3 specification][a3spec] puts ∀ epsilon > 0 before ∃ C. The later problem/grid
quantifiers allow the refutation to choose its generator for the challenged grid. The feared
epsilon/constant quantifier-order mismatch was not found.

The [counterexample martingale][a3mart] sums centered absolute Brownian increments. Symmetry
provides conditional orthogonality to the Brownian increments. The actual discrete equations,
exact solution and error estimates are connected in the source; the [final refutation][a3refute]
is not merely a contradiction between assigned error numbers.

It uses a nonadapted generator and a nonzero **grid** martingale. On the Brownian filtration,
a full-time square-integrable martingale strongly orthogonal to W is constant. Therefore this
witness does not refute the alternate full-time-martingale interpretation of S_N. Its scope
should accompany “refuted as printed” summaries, rather than appear only in a distant reading
ledger. The adapted grid result is separately proved by a valid alternative route.

The [Appendix A.3 account][a3account] still says neither proof nor refutation exists. Update
that paragraph to reference the existing refutation and these two qualifications. This is
documentation staleness, not a defect in the Lean theorem.

## 4. Equation (5.5): the displayed-family refutation does not settle algorithm outputs

**Status:** known scope qualification with new supporting mathematical evidence.

The [rate specification][ratespec] quantifies arbitrary deterministic indicator weights for
each N. Its [bounded counterexample][ratecounter] belongs to the displayed approximation
construction (5.3), on a genuine interval. The proof handles arbitrarily large N and the maximum
over grid points. The cross-term obstruction is real: squared reference error O(N⁻²) leaves
a mixed term of scale O(N⁻¹ sqrt(rhs)) unless the approximation's own error has an extra rate.

The [findings account][rateaccount] and [reading row 69][ratereading] already distinguish this
from actual Picard/regression outputs. The following strengthens that qualification for the
particular counterexample, without alleging a new formalisation defect.

Take its parameters x₀ = T = cα = 1, cₓ = 4, h̄ = 3, c_g = 2, and final fields yhatᵢ = −5,
zhatᵢ = 0 for i < N. Let N ≥ 2, sample size Λ ≥ 1 and number of Picard iterations P ≥ 1.
At the last iteration every training path starts at Xhat₀ = 1 and the updated yhat₁ field
is identically −5. The [paper-matching regression definition][hybrid] therefore gives every
i = 0 regression target the value

    −5 + (4 − 15)/N = −5 − 11/N.

The proposed yhat₀ = −5 has least-squares loss Λ(11/N)² > 0. Changing the coefficient of the
indicator bin containing x = 1 to −5 − 11/N gives loss zero. The counterexample's three-bin
basis on [0,2] permits that competitor. Hence the proposed fields cannot be the output of any
such positive-sample, positive-iteration Picard regression.

**Consequence:** the counterexample settles the broad approximation-family reading. It does
not settle (5.5) restricted to algorithm outputs or invalidate the experimental rates. The
algorithm-output statement remains unproved and unrefuted by this counterexample. The new
nonmembership calculation is mathematical review evidence, not a newly compiled Lean lemma.

A small documentation improvement is to replace “not shown to be an output” by “this particular
family cannot be a positive-sample output”, with the calculation above. The existing broad-family
Lean theorem need not change.

## Other checks and scope qualifications

- **Discrete proofs:** the [Section 2][section2] and [Section 3][section3] statements preserve
  the joint laws, cumulative residuals, maxima outside expectations, rectangular-rank regimes
  and parameter dependence. The [stability constants][stability] and [continuation construction][continuation]
  provide actual proof routes, rather than assuming the target estimate or nonlinear existence.
- **Single-driver Corollary 2.2:** a focused follow-up checked the [final construction][single]:
  one Brownian driver and one law-dependent generator precede N₀; the prime grid is chosen
  afterward. Joint measurability includes the law argument, H.1 is checked on arbitrary coupled
  L² variables, and zero plus a deterministic nonzero tuple are actual solutions. Their M and
  MW* vanish on the entire interval, so the full-time martingale reading is satisfied. No new gap
  was found in this construction. Other imported foundations were inspected at their interfaces.
- **Section 4 endpoint finding:** the [error definitions][error] match the printed endpoint
  ranges. The [complete-Brownian counterexample][endpoint] violates estimator ≤ C times ERR
  even for deterministic adapted coefficients. The reviewers found the endpoint mechanism
  from the paper before seeing the source. This does not refute the repaired grid-error bounds.
- **New continuous counterexamples:** the [Proposition 4.1 refutation][p41] fixes one generator
  before C and N₀, supplies genuine exact/discrete solutions and handles fine grids. Inspected
  Section 4 refutations use M = 0, so the A.3 martingale qualification does not invalidate them.
  The [separate dependence proofs][dependence] retain the dimension-uniform order of constants.
  Refuting a conjunction of bounds must not be described as refuting every conjunct individually.
- **Nonuniform grids:** [positive partition estimates][nonuniform] and [printed refutations][nonuniformprinted]
  cover the Section 3 bounds. They do not by themselves establish nonuniform analogues of all
  Section 2–4 results. The [nonuniform account][nonuniformaccount] declares this restricted scope.
- **Cucker–Smale:** the [literal H.1 refutation][cs] is independently supported by bounded test
  variables. Constant diffusion and z-independent coefficients force β₁ = 0; the terminal map
  vanishes on deterministic states, forcing α = 0, contrary to α + β₁ > 0. This does not establish
  nonexistence or invalidate conditional efficiency under Lipschitz assumptions.
- **Section 5 poles:** [definedness and conditional solution arguments][poles] distinguish an
  undefined ratio/integral representation from a wrong equality between well-defined quantities.
  A counterexample using a totalised Lean integral alone would be insufficient. The intended
  terminal-cost domain remains a reading qualification.
- **Literature and numerics:** the cited regularity result excluded as literature and the
  empirical claims were not re-established here. No new error is alleged in those excluded targets.

## Completion criterion and next actions

For the declared scope, completion should mean faithful statements with checked proofs or
checked negations, justified representation bridges, current correspondence reviews and a
reproducible build/axiom record. It need not mean proving false formulas or copying every
printed proof step into Lean.

The next useful work is focused:

1. Prove the joint-law measurability bridge under the paper-facing hypotheses.
2. Settle or explicitly delimit the positive-parameter literal continuation alternative.
3. Keep the A.3, algorithm-output and nonuniform qualifications adjacent to status claims.
4. Complete the formal review queue and regenerate build/axiom evidence from a clean pin.

No new core Lean repair is justified by the inspected evidence. This review supports the
formalisation's substantial mathematical progress while preserving these concrete limits.


## Later changes inspected at 52e14e2

Main advanced to `52e14e29ee43a6154f1e40043857e5fc3e800542` while this report was being
prepared. The six paper-first reviews above remain pinned to `9a96877`; this paragraph records
a separate coordinating review of the subsequent diff.

The three later commits add finite-horizon witnesses and 13 inventory clauses, consolidate
the duplicated Remark 4.1 proofs, and import a positive-parameter literal-continuation result
for an affine subclass. The latest inventory has **119 clauses in the same 46 formal groups**,
all with acceptance or refutation links. Its axiom report covers all linked names: **231 rows,
223 distinct declarations**, all reported within the same three-axiom trust base. Its header
still records a revision with uncommitted Lean inputs.

The latest plan reports **545 review obligations (481 definitions, 64 propositions)**, and
18 “formal: accepted” plus three “formal: proved, review pending”; the refutation-group counts
are unchanged. The increase is newly linked material awaiting review, not new mathematical
counterexamples or failed proofs.

[`PrintedGapsPositive.lean`](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedGapsPositive.lean)
now proves that the literal continuation premise is impossible at every lambda for adapted
generators whose terminal function is affine in the state, with its random part confined to
the additive origin term. Its continuation implication is therefore vacuously true for that
class. The theorem explicitly retains those hypotheses: it does not settle nonadapted
generators or general nonlinear terminal functions. Section 2 above remains an open general
scope question, now narrowed by this subclass result.

The new finite-horizon clauses and witnesses correct the earlier absence of those inventory
links. Their addition does not discharge the joint-law measurability obligation. This late
inspection checked the diff, declaration interfaces and inventory/axiom linkage; it is not a
fresh blind review or a build of the new proof files.

[inventory]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/audit/claims.json
[axioms]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/audit/axioms.md
[plan]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/PLAN.md
[section2]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/PaperSpec/Section2.lean
[section3]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/PaperSpec/Section3.lean
[stability]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/StabilityTheorem.lean#L269-L315
[continuation]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/Continuation.lean#L819-L998
[generator]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/Generator.lean#L53-L77
[sigma]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Bridges/ProgressiveSigma.lean#L48-L61
[modification]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Bridges/ProgressiveSigma.lean#L625-L634
[sigmawrappers]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Bridges/ProgressiveSigma.lean#L757-L815
[integrability]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Bridges/IntegrabilityReading.lean#L71-L101
[finitehorizon]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Horizon/ItoTransfer.lean#L101-L189
[horizonbounds]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/Section4Horizon.lean#L81-L180
[literal]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/PaperSpec/PrintedGaps.lean#L75-L116
[zeropremise]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/PrintedGaps.lean#L545-L560
[positivebranch]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/PrintedGaps.lean#L565-L617
[error]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Error.lean#L35-L85
[endpoint]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/Section4Refutations.lean#L223-L278
[p41]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/Proposition41Printed.lean#L691-L751
[dependence]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/Section4Dependence.lean#L109-L187
[a3spec]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/PaperSpec/AppendixA3.lean#L58-L61
[a3mart]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/LemmaA3Printed.lean#L774-L815
[a3refute]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/LemmaA3Printed.lean#L1444-L1502
[a3account]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/audit/reviews/accounts/AppendixA3.md#L46-L49
[nonuniform]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDE/Acceptance/NonUniform.lean#L36-L80
[nonuniformprinted]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/PrintedGaps.lean#L47-L91
[nonuniformaccount]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/audit/reviews/accounts/NonUniform.md
[hybrid]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Examples5/Hybrid.lean#L72-L115
[ratespec]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/PaperSpec/Section5.lean#L190-L224
[ratecounter]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/Section5RateBounded.lean#L721-L794
[rateaccount]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/audit/FINDINGS.md#L227-L232
[ratereading]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/audit/READINGS.md#L79
[cs]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Examples5/CuckerSmale.lean#L171-L235
[poles]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/Section5Poles.lean#L40-L136
[single]: https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/9a96877246c009127b281d6d18c0c4b2a416c4da/MVFBSDEContinuous/Acceptance/UniquenessSingleSetting.lean#L95-L153
