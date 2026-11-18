# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs, in Lean

A Lean 4 + Mathlib formalisation, in progress, of

> C. Reisinger, W. Stockinger and Y. Zhang, *A posteriori error estimates for fully coupled
> McKean–Vlasov forward-backward SDEs*, IMA Journal of Numerical Analysis 44 (2024), 2323–2369,
> [doi:10.1093/imanum/drad060](https://doi.org/10.1093/imanum/drad060),
> [arXiv:2007.07731](https://arxiv.org/abs/2007.07731).

## Where the formalisation stands

The paper's statements are stated in Lean as printed, under `MVFBSDE.PaperSpec`: the
discrete part (Sections 2–3, Appendix A.1) on Mathlib alone, Sections 4–5 and Appendix A.2 in
the library `MVFBSDEContinuous` on LevyStochCalc's Brownian motion and Itô integral. Where a
printed statement is false it is refuted beside a corrected statement. The claim inventory
(`audit/claims.json`) lists 302 claims of arXiv v3: its numbered statements, definitions and
standing settings, the claims of its running text, and 122 steps of its proofs.

`machinechecked check` is the record. On `main` it reports, for the 90 claims in scope:

| Status (`machinechecked check`'s words) | Claims |
|---|---|
| formal: accepted | 13 |
| formal: proved, review pending | 9 |
| formal: open as printed; corrected statement proved, review pending | 15 |
| formal: open; some clauses proved | 3 |
| refuted as printed; corrected statement proved | 5 |
| refuted as printed; corrected statement proved; other clauses open | 1 |
| a printed variant refuted; corrected statement proved | 1 |
| a printed variant refuted; corrected statement proved; other clauses open | 1 |
| definition: reviewed | 39 |
| definition: review pending | 3 |

"Open as printed; corrected statement proved" is how `machinechecked check` reads a claim whose
printed list of hypotheses omits a standing assumption of the paper: the paper's claim is the
corrected clause. "Accepted" and "reviewed" refer to reviews by AI models of the author's
family, not to a human review.

and 212 claims out of scope (124 proof steps, 30 expository, 29 part of another claim, 15
citations of the literature, 14 empirical). `audit/verify/coverage-audit.json` checks the
entries out of scope against the paper and lists the assertions no clause covers: existence
and uniqueness of the solution of (1.1) and the rate of the path regularity, both taken from
the literature, and the accuracy of approximations built from increments that are not
Brownian.

Every clause of the inventory has a proof or a refutation in Lean, under the reading the clause
records. "Refuted as printed" means refuted under that reading, and the readings fall into four
groups (the inventory lists beside each refutation what it does not cover, and `machinechecked
check` prints it):

- *One omission, many statements.* (H.1) does not say that the coefficients are adapted.
  Adaptedness is taken as a standing assumption of the paper (issue #20), so the paper's claim
  is the clause "with adapted coefficients", which is proved. The refutations with jointly
  measurable coefficients that are not adapted are kept and recorded as outside the paper's
  assumptions: they show that the printed list of hypotheses is not sufficient, and are not
  failures of the estimates. `machinechecked check` reads these claims "open as printed;
  corrected statement proved", since it does not identify the corrected clause with the printed
  one.
- *Formulas that fail as printed with adapted coefficients too.* The bound of the estimator by
  `ERR` in Theorem 4.2, for arbitrary admissible approximations: an endpoint term, with
  deterministic adapted coefficients; the other inequalities are proved. The counterexample is an
  arbitrary admissible approximation; whether the bound holds when the approximation is
  restricted (to outputs of the Euler scheme, say) is not formalised. And the claim that the
  Cucker–Smale example with `β = 0` satisfies (H.1): this concerns that claim only, not the
  model, its solvability or the experiments.
- *Examples read in a wider domain than the one intended.* The Bernoulli example of Remark 2.1
  in dimension two (the scalar example is proved), (H.1) for the first example at `c_g = 0`
  (proved for `c_g > 0`), the mean formula where its expression is undefined for `c_g < 0`
  (proved for `c_g ≥ 0`).
- *The rate comparison (5.5).* The paper asserts it without proof, before the parameter choices
  (5.7) of the experiments. Its reading is disputed (any approximation of the form (5.3), or
  the outputs of the algorithm as run; issue #18) and it is reported as open, not as refuted. With
  `K`, `Λ`, `P` free it is refuted in three readings, all with `K = 3` cells (arbitrary weights
  of the form (5.3); outputs on one realisation of the samples; outputs on an open set of
  realisations of Gaussian samples, whatever minimisers are selected); these are recorded as
  outside the choices (5.7). With (5.7) it is stated (`lq_true_error_output_57`, almost every
  realisation) and neither proved nor refuted: for `c_g ≥ 0` it follows from a rate `C/N²` for
  the output's own error (`output_57_of_errorRate`), a rate the simulations contradict (the
  error has a floor from the two unbounded outer cells), while simulations of the comparison
  itself suggest it holds by a cancellation of cross terms (`audit/verify/rate55/`). Nothing
  here says anything about the reported experiments.

The existence claims are refuted as printed inside the paper's assumptions: Definition 2.1
asks the martingale conditions on all of `[0, T]`, and with that space Lemma 2.3 and Theorem 2.5
(with adapted coefficients) have no solution in a setting that meets every standing assumption
(`Acceptance/Section2Original.lean`). Their corrections ask the conditions at the grid times and
are proved. Every refutation's counterexample is shown to sit on a complete space with a
complete right-continuous filtration (`Acceptance/RefutationSettings.lean`,
`audit/verify/refutation-settings.json`), and the order of quantifiers of every refuted
proposition is compared with the printed one in `audit/verify/quantifier-survey.json`.

Two more claims are open as printed for a reason other than adaptedness (independent blind
reviews of 18 November, issues #16 and #19). Proposition 2.4: its refutation uses a fresh
threshold and the grid solution space, with a generator for which the estimate of Proposition
2.1 holds from no threshold; the paper's claim is proved with adapted coefficients, with the
threshold and the constant of Proposition 2.1 and a continuation length depending only on the
constants (`moc_bwd_imp_dependence_inherited_adapted`). The mean formula of Section 5.1: its
refutation is at `c_g = −4`, and (H.1) for the example forces `c_g > 0`
(`lqGenerator_monotone_cg_pos`); under (H.1) the formula is proved (`lq_mean_Y_defined_H1`).

Readings that are not clauses of the inventory and are open: Proposition 2.4 with the solution
space in continuous time, outside a class of generators that are affine perturbations of an
adapted one (`audit/reviews/accounts/LiteralReadings.md`); and
Proposition 2.4 as printed with the threshold inherited from Proposition 2.1 (issue #19):
with adapted coefficients it is proved; as printed its hypothesis, the estimate of Proposition
2.1 from some threshold, fails for the counterexample's generator and also for an adapted one
(the printed estimate lets the second generator be non-adapted), and on every Brownian setting
(more generally wherever a unit increment can be made cheaply from the driver's increments on
arbitrarily fine grids) for every generator, so the reading holds vacuously there; it is
neither proved nor refuted for non-adapted generators on spaces without such drivers. The last two settled (14 November, issue
#15) bound exact solutions of the scheme only. Proposition 4.1 is refuted as printed with a
generator whose anticipating term is switched on by the Euler error of a deterministic drift, on
the grids where the scheme still has an adapted solution
(`Acceptance/Proposition41Printed.lean`). Lemma A.3, whose constant comes before the generator
and the grid, is refuted with a generator made for one grid and an explicit solution of the
scheme with a nonzero martingale component (`Acceptance/LemmaA3Printed.lean`). Both are checked
numerically in `audit/verify/proposition41-printed-refutation.md`; neither has been reviewed
yet. The printed clauses that omit
adaptedness are refuted on a complete probability space carrying a Brownian motion, its augmented
filtration, and jointly measurable coefficients that are not adapted: in Sections 2–3 with one
driver per grid, a martingale on `[0, T]`, and also with one driver for every grid (READINGS row 78, issue #8); in Section 4 and Appendix
A.2 with one generator fixed before the constants, satisfying (H.1) and (H.2), and the Brownian
driver (`audit/verify/section4-printed-refutations.md`, an adversarial check with a Monte Carlo).
They refute the printed text read literally: (H.1) never states adaptedness, and read with
adaptedness as a standing convention the paper's results are the proved corrections. A faithful
review of a correction says "narrower", a verdict MachineChecked cannot promote yet
(MachineChecked #639). The two "refuted as printed" are Proposition 2.1 (both printings, arXiv's
and the journal's, are refuted; its correction is recorded against arXiv's only) and Theorem 2.5,
whose literal clause (solutions in the continuous-time solution space) is refuted with no
correction, because existence there is in doubt even with adapted coefficients (issue #9). The
mean of `Y` in Section 5.1 is refuted with its definedness made explicit (the integral of `η̄`
diverges at a pole) and proved for `c_g ≥ 0` and where `η̄` has no pole. The claims "proved, review pending" are the Introduction's no-triple claim (its
statement uses the definition of adaptedness, whose review waits on MachineChecked #639) and the
two claims of Remark 4.1, whose clauses on a finite horizon `[0, T]` are not reviewed yet (their
clauses for the all-times setting are). The
footnote on non-uniform grids (Theorems 3.1 and 3.2 on any partition) is refuted as printed and
proved with adapted coefficients; neither clause is reviewed. Every printed proof step has a verdict promoted through MachineChecked's review
protocol (blind AI reviewers of the author's family), besides an earlier non-blind reading
(`audit/reviews/proof-steps/`).
`PLAN.md` lists what remains.

**Who reviews.** Statements are written by an AI author and reviewed by AI reviewers of the same
model family, each in a separate session that reads the paper and locks its reading before
MachineChecked shows it the Lean. MachineChecked refuses such a review by default and the
maintainer accepts it explicitly (`review promote --accept-same-family`). "Accepted" in this
repository therefore means: proved in Lean, and judged faithful to the paper by such a
reviewer. No human has reviewed a statement.

**What the audit found** ([`audit/FINDINGS.md`](audit/FINDINGS.md); each finding is stated as a
formula false under its literal quantifiers, an intended result recoverable by a convention, or
a claim about an algorithm's outputs):

- **One omitted assumption.** (H.1) asks the coefficients to be adapted only at one point; the
  proofs use adaptedness everywhere. This one omission affects Theorems 2.5, 3.1 and 3.2,
  Proposition 2.4 and Section 4. With adaptedness added, every affected result is proved in Lean.
- **Theorem 4.2's endpoint mismatch** (journal: Theorem 4.3). The error `ERR` never sees the
  approximation's terminal values, while the estimator does, so the bound of the estimator by
  `ERR` fails for arbitrary triples of `S_N^0`. The same bound with the grid error `ERR_π`
  holds, and so does the bound by `ERR` for approximations that follow the Euler recursions
  (the hybrid scheme, the deep BSDE recursion), by an argument not yet in Lean.
- **The rate in (5.5).** The remainder `O(N^{-2})` fails for an approximation of the displayed
  form (5.3) with fixed bounded weights; a relative remainder holds (proved for `c_g ≥ 0`).
  The counterexample is not shown to be an output of the paper's algorithm, and says nothing
  about the reported experiments.
- **Section 5's parameter conditions.** The first example satisfies (H.1) only if `c_g > 0`, which
  is not stated; the Cucker–Smale example at `β = 0` satisfies (H.2) but not (H.1).

Typos and routine justifications the paper leaves implicit are recorded with the proofs
(`audit/notes/*-proof.md`) and the statement author's accounts (`audit/reviews/accounts/`).
[`PLAN.md`](PLAN.md) is the plan of record: how the work is run, the settled decisions and what
is left.

## The two versions of the paper

The journal version is arXiv v3 after copy-editing (the journal's revision is dated 19 May 2023,
arXiv v3 7 June 2023). A comparison of the two, statement by statement and display by display,
found the same mathematics in both: the same hypotheses, conclusions, constants and proofs. They
differ in the numbers of twelve statements (`paper/README.md` has the map) and in typesetting,
which matters in one place: a parenthesis in the stability estimate of Proposition 2.1 (journal:
Proposition 2.4) is left open in arXiv v3 and closed in the wrong place in the journal.

MachineChecked reads arXiv v3, the version whose source can be read, so the audit on `main` is
an audit of both. The remote branch `arxiv-v3` is obsolete.

## Build and check

```sh
lake exe cache get && lake build
pipx install 'git+https://github.com/cgarryZA/MachineChecked@62eed6dcf2a363498e91bbf24e3da184e2ac1612'
# MachineChecked at the commit CI uses; needs TeX Live with latexmk
machinechecked check                            # every claim's status, for CI
machinechecked view                             # the paper beside the Lean, in a browser
```

[MachineChecked](https://github.com/cgarryZA/MachineChecked) reads `machinechecked.toml`,
downloads the paper's source from arXiv into `.machinechecked/` (ignored by Git), and assesses
each claim of the inventory:

- its **Lean statement**, a closed proposition under `MVFBSDE.PaperSpec`;
- its **proof**, a theorem under `MVFBSDE.Acceptance` whose type is exactly that proposition,
  from the three standard axioms;
- its **reviews** (`audit/reviews/`): whether the proposition, and each definition it depends
  on, says what the paper says. A proof is not a review, and a review by the statement's author
  is not independent.

`machinechecked check` fails on a violation: a statement of the paper missing from the
inventory, a passage that changed, a proof that is missing, uses `sorry` or a further axiom.
CI (`.github/workflows/ci.yml`) restores the last published build of `main`, rebuilds what
changed (`lake build --rehash`) and runs it; it does not build from scratch. A build from
scratch is `lake build` after `lake clean`, and `audit/axioms.md` records the axioms of every
declaration the inventory names (`tools/axiom_report.py`).

## The paper is not in this repository

The paper is third-party copyright and may not be redistributed: see
[`paper/README.md`](paper/README.md) for the rights, for where the tools get the paper from, for
the `paper-guard` job that fails CI if a copy is in Git while the repository is public, and for
the map between the statement numbers of arXiv v3 (used here) and of the journal.

## Licence

The Lean code and tools are under the Apache License 2.0 (`LICENSE`). The paper is not covered
by it.
