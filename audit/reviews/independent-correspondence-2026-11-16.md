# Independent correspondence and refutation review, 16 November 2026

Reviewed repository: `cgarryZA/mvfbsde-aposteriori-lean`, latest audited commit
`52e14e29ee43a6154f1e40043857e5fc3e800542`. Statement numbers refer to
Reisinger, Stockinger and Zhang, arXiv:2007.07731v3, except where the journal is named.

## Assessment

The development contains substantial mathematical work, including valid negative results.
The inspected counterexamples generally withstand checks of their actual equations, usual
probability settings, joint measurability, integrability, quantifier order and fixed-model
requirements. This review found no reason to discard those mathematical constructions.

That does not justify treating every unqualified **“refuted as printed”** label as a settled
refutation of the strongest reasonable reading of the paper. The principal conclusions are:

- Withdraw the unqualified paper-refutation label for **(5.5)**. The linked counterexample
  refutes an arbitrary-approximation extension; it cannot be an output of the Picard/regression
  algorithm in the surrounding passage. That algorithm-output reading remains unresolved.
- Qualify the two **Proposition 2.4 continuation** labels pending a bridge to the stability
  threshold inherited from Proposition 2.1. Their standalone grid negations are supported.
- Most remaining negative results concern **one omitted coefficient-adaptedness condition**.
  They are valid under the explicit hypothesis list, but do not defeat the conventional
  adapted-generator interpretation. Their scope should travel with each verdict.
- The **Theorem 4.2 endpoint inequality** and **Cucker–Smale H.1 claim** withstand the
  paper-favouring readings tested here. The journal additionally has a locally repairable
  drift-source parenthesis error, whose mechanism must be distinguished from its linked proofs.

Many qualifications already appear in README, FINDINGS and the review accounts. The problem
is partly that bare inventory labels and completion summaries lose them. This review does
not allege that the repository has concealed its interpretive choices.

## Method, coverage and limits

An initial six-reviewer pass examined the core formalisation at `9a96877`, followed by a
coordinating review of subsequent changes. A second, fresh six-reviewer pass at `52e14e2`
examined **every current refutation link: 44 links across 25 claim groups**. Its assignments
were stability/uniqueness (9), existence/continuation/PRP (5), discrete estimators (13),
continuous estimates (11), appendix (2), and examples (4).

In the second pass each reviewer began with the original PDF and a scope, without prior
conversation, source, inventory or audit conclusions. Each saved its paper reading before
receiving the repository and locked revision. Those initial readings remained unchanged.
Source comparisons preceded consultation of prior explanatory accounts. The coordinating
reviewer reconciled recommendations and checked that all 44 exact specification/negation
pairs were represented once, with none omitted or duplicated.

This is **paper-first supplemental AI review**, not human review or an official MachineChecked
blind promotion. Once source comparison began, declaration names, docstrings and assigned
clause descriptions revealed the formalisation's chosen readings. These are not six votes
on every individual clause: each reviewer had a separate scope, with coordinating checks.
No Lean build, kernel replay or fresh `machinechecked check` was run in this environment.
Imported libraries were inspected at relevant interfaces, not recursively re-audited.
Experiments were not reproduced. No proof, statement or status marker is changed by this report.

The independent readings distinguished explicit hypotheses from conventional adaptedness,
the grid martingale problem from a full-time step-process reading, ordinary defined integrals
from Lean totalisation, and algorithm outputs from arbitrary arrays. The initial paper reading
of (5.5) already selected the algorithm domain before the counterexample was disclosed.
The endpoint mechanism was also identified directly from the paper before source inspection.

The journal comparison used the version of record, DOI `10.1093/imanum/drad060`, from
[Oxford's repository](https://ora.ox.ac.uk/objects/uuid%3A486b4aed-af89-43ad-868e-9dd96111f37b/files/rf1881n15v).
Its SHA-256 is `7d7a166e038219fc69245aa527be1061e8b315ea52cdccbb79a27a7a1a5657cf`;
the supplied arXiv PDF's is `7af4298f0227cdf8829955d5cf0b8b09ceab04a7d1af100fe9eb8d59d361ec1f`.
No copy of either paper is added to the repository.

## 1. (5.5): a counterexample outside the algorithm-output domain

**Action:** [#18](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/18).
Preserve the broad-family Lean theorem, but withdraw its unqualified attribution to the
locally stated algorithm-output claim.

The paper's pp. 19–20 introduce the rate comparison in the Picard/regression procedure.
`PaperSpec.lq_true_error` instead quantifies arbitrary deterministic indicator weights for
each N. The repository already defines `IsPicardUpdate` and `IsPicardIteration`, but the
rate specification does not require them. FINDINGS and READINGS acknowledge the broader
reading. The latest independent paper-first reading gives the local algorithm context priority.

The broad-family counterexample is mathematically real. It uses a proper interval [0,2],
a genuine Brownian solution, fixed bounded fields and arbitrarily large N; its mixed error
term is genuinely of order N⁻¹. It does not rely on a degenerate interval or an undefined value.
The problem is its membership in the paper's locally described output class.

Take its parameters x₀=T=cα=1, cₓ=4, h̄=3, c_g=2, and final fields yhatᵢ=−5,
zhatᵢ=0 for i<N. Let N≥2, sample size Λ≥1 and number of Picard iterations P≥1.
At the last iteration every training path starts at Xhat₀=1. Since the updated yhat₁ field
is identically −5, every time-zero regression target is

    −5 + (4 + 3(−5))/N = −5 − 11/N.

The proposed yhat₀=−5 has least-squares loss Λ(11/N)²>0. Changing the coefficient of the
indicator bin containing 1 to the target gives loss zero. The counterexample's basis permits
that competitor. Hence these particular fields cannot be the output of the specified exact
regression update, for any initial guess, training paths or positive final iteration.

This nonmembership calculation is mathematical review evidence, not a newly compiled Lean
lemma. It does not establish the algorithm-output rate as true. That proposition needs its
own faithful statement and proof or admissible counterexample. The general mixed-term bound
and the wider-family negation remain useful results.

## 2. Proposition 2.4: retain the inherited threshold property

**Action:** [#19](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/19).
Qualify both the continuation and its constant-dependence refutation.

The printed proposition selects N₀ from Proposition 2.1. `PaperSpec.moc_bwd_imp` and
`moc_bwd_imp_dependence` replace that reference by a fresh existential threshold. The account
expressly records the choice. A reading that requires an actual stability threshold for the
same generator carries a property not automatically retained by that replacement.

The counterexample is not a vacuity trick. Its proof establishes existence and uniqueness
for **every forcing** at λ₀=0, for all sufficiently large grids. It then shows that no positive
continuation step works for the fixed future-drift generator. The all-source base uses the
linear existence theorem and adapted comparison-generator uniqueness for the λ=0 equation.

What is missing from this proof path is the full Proposition 2.1 stability property for that
counterexample generator. The comparison generator's uniqueness threshold is not that
property. Either prove the inherited stability property for the witness and connect it to
the refutation, or label the negative result as the standalone/fresh-threshold reading.
Nothing here proves that the particular future-drift generator actually lacks stability.

This is distinct from the full-time solution-space alternative in [#9](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/9).
In that alternative, failure of the all-forcing premise at λ₀=0 makes the zero branch vacuously
true, not a refutation of continuation. `PrintedGapsPositive.lean` now also eliminates that
premise at every λ for an **adapted affine-terminal subclass**. It does not settle arbitrary
nonlinear terminal functions or nonadapted positive-parameter cases.

## 3. Literal omissions and conventional readings

**Action:** [#20](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/20).
Carry these qualifications into clause names, exported verdicts and completion summaries.

**Adaptedness.** The written coefficient assumptions do not explicitly impose adaptedness at
every state/law argument, although the proofs use it. The refutations exploit that omission.
They establish the insufficiency of an exhaustive literal hypothesis list. They do not
refute the intended theorems under the conventional adapted-generator interpretation, for
which the development supplies positive results. Count this once as an omitted assumption,
not as many independent estimator or well-posedness failures.

The source review found the major admissibility repairs substantive: completed usual
settings, genuinely jointly measurable fields, actual solutions, arbitrary-coupling H.1,
fixed generators before thresholds, full-time driver extensions, and separate fixed-Brownian
constructions. In particular the single-driver uniqueness example does not wrongly assume
independence of its arbitrary H.1 test states. Its mean-law terms are estimated for all coupled
L² inputs; the two deterministic candidate tuples satisfy the actual equations. Its defect
relative to the intended model is precisely anticipation.

**A.3.** Its negation additionally uses a nonzero **grid martingale**, formed from centered
absolute Brownian increments. It does not belong to the literal full-time Brownian S_N class.
The ε/constant order and model dependence in the uniform specification were checked; no
quantifier-order defect was established. A.2 uses M=0 and has no additional martingale issue.
The stale A.3 account paragraph saying neither proof nor refutation exists should be updated.

**Bernoulli.** The negative example concerns independent two-valued coordinates in dimension
two. It leaves the ordinary scalar Bernoulli example and PRP⇒M=0 intact. The dimensional
reading should appear in the label itself.

**Scalar example and poles.** The c_g=0 H.1 counterexample identifies an omitted strict
positivity requirement in the displayed scalar parameter list. The positive-terminal-penalty
model and experimental c_g=0.3 survive. The mean-Y example at c_g=−4 supplies a genuine
solution, but its ratio has a nonremovable pole and the printed integral is undefined.
It is not an equality between well-defined quantities giving a wrong finite answer. That
definedness result concerns the unrestricted negative-cost extension, outside the strongest
positive-cost reading. The inspected negative results did not use a totalised integral alone.

**Nonuniform and conjunction scope.** The two partition refutations cover the Section 3
bounds by uniform specialization; they do not dispose of every possible Section 2–4 analogue.
A negation of a package of inequalities need only defeat one conjunct. Neither a package
negation nor a constant-dependence consequence should be counted as another independent defect.

## 4. Findings that survive the stronger readings

**Theorem 4.2 endpoint bound.** ERR ignores terminal X/Y array values, whereas the estimator
uses them. The actual counterexample lies in the usual Brownian setting, with deterministic
adapted coefficients and a genuine exact solution. An admissible approximation can have
ERR=Rπ=0 but positive residual. Thus the reverse bound of the estimator by ERR fails at the
printed generality of every S_N⁰ triple. This survives adding adaptedness and the intended
grid convention. The theorem-package and constant-package negations are consequences of this
one failed inequality, not independent failures of all their conjuncts. Bounds using ERRπ
and suitable restrictions to algorithm outputs are separate, recoverable statements.

**Cucker–Smale.** At β=0 the literal H.1 claim fails for every admissible full-rank G, using
legitimate deterministic state and Z variations. The independent check also examined the
uncentered reduced velocity system; simply dropping positions does not recover H.1.
H.2 and global Lipschitz properties survive. This does not prove that the model lacks a
solution or that its experiments are inaccurate. Conditional efficiency under Theorem 3.1
does not require the failed monotonicity premise.

**Journal source parenthesis.** The journal's Proposition 2.4 (arXiv Proposition 2.1) puts the
drift-source difference inside the λ factor. Its own scheme and appendix put that source
outside. This is a genuine, local typesetting failure with an elementary adapted witness:
on ordinary augmented Brownian space, take T=G=α=β₁=L=1, β₂=0, b=−y, σ=−z, f=0, g=x,
λ=0, and zero data except drift source φ=1 versus zero. For every N the solutions are
(X_i=t_i/2,Y_i=1/2,Z=M=0) and zero. The printed RHS is zero while the stability LHS is 1/2.
Moving the parenthesis repairs this example.

However, **all three currently linked journal admissible negations use λ=1**, identical
generators and zero sources. Their mechanism is anticipation, not the parenthesis. The
separate λ=0 `Acceptance.stab_exp_journal` uses the wider formal coin setting. No paper-class
λ=0 endpoint performing the deterministic transfer was found in the inspected paths.
Do not attribute the specific typo mechanism to a different linked proof. The mathematical
witness above is independently checked review evidence, not a new Lean certification.

## 5. Remaining completion obligations

The earlier core review remains relevant. The joint-law measurability transfer in
[#14](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/issues/14) still assumes
`IsMeasurableLawσ` in its M² wrappers. The natural bridge uses the paper's joint measurability,
separability of the finite-dimensional state/P² domain, Lipschitz continuity and adapted
sections. The required Borel/evaluation sigma-field and null-set identifications must be
connected formally. This is not evidence of a substantive restriction beyond the intended
adapted model, but raw section measurability cannot silently replace the printed joint premise.

Finite-horizon solution transfers, integrability bridges, witnesses and the consolidated
Remark 4.1 proofs address former objections. Their existence does not discharge that joint-law
bridge. The positive-parameter full-time continuation alternative remains limited as above.

At the latest pin the inventory has **119 clauses in 46 formal groups**, all linked to a
proof or negation. The committed axiom record has **231 rows: 75 acceptance, 44 refutation,
112 witness**, covering **223 distinct declarations**, reporting only `propext`,
`Classical.choice` and `Quot.sound`. Its header still refers to a revision with uncommitted
Lean inputs. This is inspected repository evidence, not an independently regenerated report.

PLAN reports 18 accepted groups, 22 refuted with a correction proved, one printed variant
refuted with a correction proved, two refuted, and three proved/review pending. It reports
545 review obligations (481 definitions, 64 propositions). Those are review units, not 545
missing proofs. The reviewed CI records contain no executed build steps and supply no
independent successful build; they do not establish a Lean compilation failure.

For an unqualified completion claim, faithful scope and checked proofs/negations need to be
accompanied by the representation bridges, current correspondence reviews and reproducible
clean-revision build/axiom evidence. Complete inventory linkage alone cannot settle a locally
intended reading excluded from that inventory.

## 6. Complete refutation-link disposition

The following table covers every refutation link at the pin. Specification names have prefix
`MVFBSDE.PaperSpec.`; negation names have prefix `MVFBSDE.Acceptance.`. Links point to the
reviewed specification and proof source. The action concerns **paper attribution**, not
whether to delete the negative theorem:

- **Keep:** the stated negative finding survives the strongest relevant conventional reading
  tested here, with its exact mathematical scope retained.
- **Qualify:** the negation is supported in its declared literal/alternative domain; the label
  must identify that domain or the unresolved bridge.
- **Withdraw:** withdraw the unqualified paper-refutation attribution; retain the wider-domain
  Lean theorem and separately settle the locally intended claim.

These are 44 links, not 44 independent paper errors. Three Keep rows share the endpoint
mechanism. The table uses one action vocabulary across reviewers; “keep the literal theorem
but add the adaptedness qualification” is consistently classified as Qualify.

| Specification suffix | Linked negation suffix | Action and scope |
|---|---|---|
| [stab_exp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L41) | [stab_exp_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L410) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [stab_exp_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L438) | [stab_exp_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L110) | **Qualify.** Nonadapted coefficients; full-time driver/solution-space bridge checked. |
| [stab_exp_journal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L116) | [stab_exp_journal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L434) | **Qualify.** Nonadapted coefficients; linked proof at lambda=1 does not isolate the parenthesis typo. |
| [stab_exp_journal_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L482) | [stab_exp_journal_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L139) | **Qualify.** Nonadapted coefficients; linked proof at lambda=1 does not isolate the parenthesis typo. |
| [stab_exp_single](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L603) | [stab_exp_single_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsSingle.lean#L320) | **Qualify.** Nonadapted coefficients; one fixed Brownian driver and actual admissible tuples. |
| [stab_exp_journal_single](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L646) | [stab_exp_journal_single_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsSingle.lean#L348) | **Qualify.** Nonadapted coefficients; linked proof at lambda=1 does not isolate the parenthesis typo. |
| [uniqueness_bwd_imp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L153) | [uniqueness_bwd_imp_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L569) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [uniqueness_bwd_imp_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L526) | [uniqueness_bwd_imp_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L170) | **Qualify.** Nonadapted coefficients; full-time driver/solution-space bridge checked. |
| [uniqueness_bwd_imp_single](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2Single.lean#L27) | [uniqueness_bwd_imp_single_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/UniquenessSingle.lean#L638) | **Qualify.** Nonadapted coefficients; one fixed Brownian driver and actual admissible tuples. |
| [rmk21_bernoulli_prp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L397) | [rmk21_bernoulli_prp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/Acceptance/Section2.lean#L347) | **Qualify.** Independent two-valued coordinates, d=2; scalar example unaffected. |
| [moc_bwd_imp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L210) | [moc_bwd_imp_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L475) | **Qualify.** Grid reading, nonadapted coefficients, fresh threshold; inherited stability bridge pending. |
| [moc_bwd_imp_dependence](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L262) | [moc_bwd_imp_dependence_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L493) | **Qualify.** Same continuation mechanism and threshold qualification. |
| [wp_bwd_imp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L315) | [wp_bwd_imp_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L460) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [wp_bwd_imp_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section2.lean#L552) | [wp_bwd_imp_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L376) | **Qualify.** Nonadapted coefficients; full-time driver/solution-space bridge checked. |
| [nonuniform_error_efficient](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/PrintedGaps.lean#L40) | [nonuniform_error_efficient_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedGaps.lean#L83) | **Qualify.** Nonadapted coefficients; Section 3 partition bound only. |
| [nonuniform_error_reliable](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/PrintedGaps.lean#L56) | [nonuniform_error_reliable_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedGaps.lean#L90) | **Qualify.** Nonadapted coefficients; Section 3 partition bound only. |
| [estimator_equivalent_to_error](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L132) | [estimator_equivalent_to_error_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L387) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [estimator_equivalent_to_error_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L267) | [estimator_equivalent_to_error_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L87) | **Qualify.** Nonadapted coefficients; full-time driver/solution-space bridge checked. |
| [estimator_equivalent_to_error_single](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L400) | [estimator_equivalent_to_error_single_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsSingle.lean#L152) | **Qualify.** Nonadapted coefficients; one fixed Brownian driver and actual admissible tuples. |
| [error_efficient_discrete_exp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L41) | [error_efficient_discrete_exp_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/Acceptance/Section3.lean#L216) | **Qualify.** Measurable Lipschitz coefficients without adaptedness; genuine finite-coin example. |
| [auxiliary_inSN](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L162) | [auxiliary_inSN](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/Acceptance/Section3.lean#L195) | **Qualify.** Missing coefficient adaptedness; reconstructed process need not be adapted. |
| [error_reliable_discrete_exp](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L68) | [error_reliable_discrete_exp_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L357) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [error_reliable_discrete_exp_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L221) | [error_reliable_discrete_exp_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L45) | **Qualify.** Nonadapted coefficients; full-time driver/solution-space bridge checked. |
| [error_reliable_discrete_exp_single](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L356) | [error_reliable_discrete_exp_single_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsSingle.lean#L110) | **Qualify.** Nonadapted coefficients; one fixed Brownian driver and actual admissible tuples. |
| [constant_dependence](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L98) | [constant_dependence_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutations.lean#L371) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [constant_dependence_literal](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L243) | [constant_dependence_literal_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsLiteral.lean#L66) | **Qualify.** Nonadapted coefficients; full-time driver/solution-space bridge checked. |
| [constant_dependence_single](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/Section3.lean#L377) | [constant_dependence_single_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/PrintedRefutationsSingle.lean#L131) | **Qualify.** Nonadapted coefficients; one fixed Brownian driver and actual admissible tuples. |
| [time_error_constant_dependence](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L459) | [time_error_constant_dependence_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Proposition41Printed.lean#L741) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [a_posterior_conts_constant_dependence](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L500) | [a_posterior_conts_constant_dependence](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Dependence.lean#L192) | **Keep.** Endpoint inequality defeats the package; no independent dimension defect. |
| [deep_bsde_constant_dependence](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L561) | [deep_bsde_constant_dependence_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Printed.lean#L1070) | **Qualify.** Same nonadapted Euler trial mechanism; not a separate constant defect. |
| [time_error](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L45) | [time_error_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Proposition41Printed.lean#L729) | **Qualify.** Explicit hypothesis list without all-input coefficient adaptedness. |
| [a_posterior_conts](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L81) | [a_posterior_conts](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Refutations.lean#L268) | **Keep.** Endpoint inequality defeats one of four conjuncts. |
| [efficient_T](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L137) | [efficient_T_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Printed.lean#L636) | **Qualify.** Nonadapted coefficients; this is the ERR-by-estimator direction. |
| [reliable_T](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L176) | [reliable_T](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Refutations.lean#L254) | **Keep.** Estimator bounded by ERR fails for free terminal array values, even with adapted coefficients. |
| [a_posterior_conts_errGrid](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L215) | [a_posterior_conts_errGrid_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Printed.lean#L654) | **Qualify.** Nonadapted coefficients; attacks error-by-residual conjunct. |
| [deep_bsde](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L264) | [deep_bsde_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Printed.lean#L1050) | **Qualify.** Actual Euler trial output, but coefficients read future increments. |
| [rmk43_euler](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L349) | [rmk43_euler_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4Printed.lean#L1095) | **Qualify.** Actual Euler trial; nonadapted generator convention remains decisive. |
| [rmk43_loss](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section4.lean#L401) | [rmk43_loss_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section4PrintedLoss.lean#L392) | **Qualify.** Fixed nonadapted generator and actual solution; intended adapted result unaffected. |
| [lemma_stab_a_priori_exp_uniform](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDE/PaperSpec/AppendixA.lean#L33) | [lemma_stab_a_priori_exp_uniform_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/LemmaA2Printed.lean#L73) | **Qualify.** Nonadapted coefficients, M=0; epsilon/constant order supported. |
| [a_prior_time_error](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/AppendixA3.lean#L58) | [a_prior_time_error_admissible](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/LemmaA3Printed.lean#L1444) | **Qualify.** Nonadapted coefficients and grid M; not full-time Brownian S_N. |
| [lq_H1](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section5.lean#L53) | [lq_H1](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section5.lean#L37) | **Qualify.** Omitted c_g>0 in parameter list; positive-cost model unaffected. |
| [lq_mean_Y_defined](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section5.lean#L151) | [lq_mean_Y_defined_neg_cg](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section5Poles.lean#L108) | **Qualify.** Undefined negative-cost representation with a real solution; not a wrong finite value. |
| [lq_true_error](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section5.lean#L199) | [lq_true_error_bounded_proper](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section5RateBounded.lean#L786) | **Withdraw.** Wider arbitrary-weight family; counterexample cannot be a positive Picard output. |
| [cs_linear_H1_H2](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/PaperSpec/Section5.lean#L301) | [cs_linear_H1_H2](https://github.com/cgarryZA/mvfbsde-aposteriori-lean/blob/52e14e29ee43a6154f1e40043857e5fc3e800542/MVFBSDEContinuous/Acceptance/Section5.lean#L165) | **Keep.** H.1 fails for every admissible G at beta=0; H.2 and conditional efficiency survive. |

## Review trace

The second pass's six initial paper-reading records were fixed before source access. Their
SHA-256 values below identify those unchanged working records; hashes alone are not a
machine-checked blindness certificate. The substantive readings and reconciled conclusions
are recorded above instead of adding six repetitive audit bundles to the repository.

| Paper-first scope | Initial reading SHA-256 |
|---|---|
| Stability | `953e8a5872adfb8b3df74a5d77d1a6a0b81cb24c8a900b4a4f20a81e943f8de6` |
| Existence | `bd5f169b81f718942000893f4c7ddc75fbcdf2fbed7ac58ce8596ff381e6620d` |
| Estimator | `bd9f5a97dd3e8604e41bafce6ff16d30309d50b99dbd2903812e876c31f7ee6e` |
| Continuous | `7a6bbc3405358cc1ddfe3b6dcc047c6324b5942b75c078c6d9cfdca64745c5a0` |
| Appendix | `f87d7e585b94f1608481b65110c5b9d3be4096515cd86587fc623c734ebea126` |
| Examples | `2188be3b0efec6d2d2baa317c7c7d256652bc10536fc711f27d64d650bc98932` |

The changes requested by this report are tracked in #18, #19 and #20; existing #7, #9 and #14
cover the broader completion, solution-space and measurability questions. No automatic
MachineChecked promotion is inferred from this supplemental review.
