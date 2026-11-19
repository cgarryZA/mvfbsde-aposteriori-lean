# Plan

The plan of record for formalising the paper (`README.md`) and auditing the formalisation with
MachineChecked: what is being built, the settled decisions, the current state and what is left.
Read it at the start of a session; update it when a step is done. The record of what is
established is `machinechecked check`, never this file. The reviewers are AI models of the
author's family, promoted with `--accept-same-family`: "accepted" is not a human review.

## What is being built

- **The inventory**, `audit/claims.json`: 302 claims of arXiv v3 (numbered statements,
  definitions and settings, claims of the running text, 122 printed proof steps), each with its
  scope and clauses.
- **Statements**, one closed proposition per clause, under `MVFBSDE/PaperSpec/` (Sections 2–3,
  Appendix A.1, the Introduction's coupling bound; Mathlib only) and
  `MVFBSDEContinuous/PaperSpec/` (Sections 4–5; on LevyStochCalc). The statement author's
  accounts are under `audit/reviews/accounts/`, the readings they embody in `audit/READINGS.md`.
- **Proofs and refutations** under `MVFBSDE/Acceptance/` and `MVFBSDEContinuous/Acceptance/`,
  with a witness for each clause's hypotheses; the concrete settings (coin spaces, the Brownian
  setting, the explicit solutions of Section 5) under `MVFBSDE/Examples/` and
  `MVFBSDEContinuous/Examples5/`.
- **Reviews** through `machinechecked review`, promoted into `audit/reviews/` (below).
- **Findings** about the paper, `audit/FINDINGS.md`, framed as below.

## Current state (18 November 2026)

Conventions settled (issue #20): adaptedness of the coefficients is a standing assumption of
the paper. The refutations with non-adapted coefficients (37 links in 18 claims) are kept and
scoped `outside-standing-assumptions`; the clauses with adapted coefficients are the paper's
claims. 

`machinechecked check` on `main` on 19 November: 13 claims "formal: accepted", 10 "formal: proved,
review pending" (existence and uniqueness of the solution of (1.1) among them), 15 "formal: open
as printed; corrected statement proved, review pending", 2 "formal: open; some clauses
proved", 6 "refuted as printed; corrected statement proved" (Remark 4.1's cited rate among
them), 1 "refuted as printed; corrected statement proved; other clauses open", 1 "refuted as
printed; other clauses open" (the rate comparison (5.5)), 2 "a printed variant refuted" forms;
39 definitions "definition: reviewed", 3 "review pending"; 210 out of scope. LevyStochCalc is
pinned at `cf71949`, the tip of its `master`, which has the finite-horizon energy identities, the Brownian
martingale representation with independent initial information and the conditional cell
projection of the control process. The
reviews of 18 November are blind reviews by AI models of the author's family, none promoted
(`audit/reviews/pending/`); nine reports of 19 November on the newest statements are not
blind, and the statements added on 19 November (well-posedness as printed, Section 4 for the
solution, the deterministic counterexample of Remark 4.1, (5.5) under rule (5.7) for every
output) are not reviewed. Open: (5.5) under rule (5.7) for some output. Not covered: see the README. A clean clone of `57d67e1` builds and gives the same
axiom report (same machine, dependency packages reused); to be repeated on the final commit.

Finish plan (issue #7): (1) conventions settled, and the positive proofs reviewed under them;
(2) the remaining mathematics: (5.5) with (5.7), the composition of the finite-horizon and
`ℳ²` transfers (`audit/reviews/accounts/Transfers.md`); (3) the correspondence reviews and the
16 definition entries; (4) one pinned revision built and checked independently.

- **Sections 2–3 and Appendix A.1** (the discrete part): every claim is stated as printed;
  every result that needs adaptedness is proved with it, each constant with the dependence the
  paper prints; proved as printed: Lemmas 2.3, A.1, the λ = 1 sentence, the estimator
  identities, Remark 2.1 (its PRP claim, its non-PRP claim and the Bernoulli example in
  dimension one; `Acceptance/Remark21.lean`), the Introduction's coupling bound and its claim
  that without the PRP there is in general no solution triple
  (`Acceptance/IntroductionClaims.lean`). Every printed clause that omits adaptedness is refuted
  in the paper's class (item 7 below). Notes: `audit/notes/*-proof.md`.
- **Section 4 and Appendix A.2**: the Brownian setting on LevyStochCalc, its filtration
  identified with the paper's (`Filtration/Blumenthal.lean`). Proposition 4.1 (by the route
  through Theorem 3.2, FINDINGS item 6), Theorem 4.2 in its true forms, Corollary 4.3, Remark
  4.3 and the dimension-free constants of Remark 3.1 are proved with adapted coefficients;
  Remark 4.1 as printed. Theorem 4.2's bound by `ERR` is refuted as printed
  (`Acceptance/Section4Refutations.lean`).
- **Section 5**: proved as printed: (H.2) for the first example, the decoupling field and
  `Z = ση` for every `c_g` (where `η` has a pole, (5.1) has no solution:
  `Examples5/LQPole.lean`), Euler = Milstein, the estimator (5.6), the parameters, the
  Cucker–Smale claims at `β = 0` (`Y¹ = Z¹ = 0`, the Riccati form, the reduction and its
  converse, the terminal losses). Refuted as printed with a corrected statement proved: (H.1) for the first example
  (needs `c_g > 0`), (H.1) for Cucker–Smale at `β = 0` ((H.2) holds, (H.1) fails), the rate of
  (5.5) (`lq_true_error_bounded_proper`; corrected: `lq_true_error_relative`, remainder
  `C(N^{-1} rhs^{1/2} + N^{-2})` for `c_g ≥ 0`). The mean of `Y`: proved where `η̄` has no pole
  and for `c_g ≥ 0`; beyond the pole the printed formula has no value (`lq_mean_Y_neg_cg`
  refutes the Lean encoding only; no `refute` mark). With its definedness made part of the
  claim (`lq_mean_Y_defined`), the printed formula is refuted at `c_g = -4` by the
  non-integrability of `η̄` across its pole (`lq_mean_Y_defined_neg_cg`, refute mark; issue #16),
  and the two restricted clauses carry `corrects`. The totalised clause `lq_mean_Y` is retired from
  the inventory (owner's decision, 13 November); its Lean statement and `lq_mean_Y_neg_cg` stay as
  evidence about the encoding. Account: `audit/reviews/accounts/Section5.md`.
- **Reviews**: `machinechecked check` lists the reviews still owed (24 of statements and 46 of
  definitions on 13 November): all are of `Generator.IsAdapted` (and its constructor), the 22
  clauses that add it and the two restrictions of the mean of `Y`, whose verdict "narrower"
  cannot be promoted (below). Supplemental non-blind AI readings:
  `audit/reviews/second-reading-2026-11-12.md`, `section5-proof-review-2026-11-12.md`,
  `paper-presumed-correct-2026-11-13.md`, `rate-refutation-followup-2026-11-13.md`.

## What is left

1. **Promotion of the review reports.** The reports of the campaign of 18 November are under
   `audit/reviews/pending/exports/`, with their verdicts ("faithful to the correction",
   "narrower", "mismatched", "refutation not valid" included). MachineChecked #639 is closed and
   the installed version promotes a correction's verdict. The maintainer promotes the current,
   eligible reports with their actual verdicts; the reports of statements changed since
   (reviewer `be`, and `bd`'s `PaperSolution`) are superseded and stay as history. The other
   MachineChecked items are in the epic cgarryZA/mvfbsde-aposteriori-lean#6.
2. **Reviews of the refutations of 14 November.** Proposition 4.1 and its constant clause
   (`Acceptance/Proposition41Printed.lean`) and Lemma A.3 (`Acceptance/LemmaA3Printed.lean`)
   are refuted as printed; their accounts are in `audit/reviews/accounts/PrintedSection4.md`
   and a numerical check of each mechanism in `audit/verify/`. No reviewer has read them. The
   refutation of Lemma A.3 uses a generator that depends on the grid, which the order of its
   quantifiers allows; a reviewer should confirm that order against the paper.
3. **The footnote on non-uniform grids** (`RSZ:intro:footnote-nonuniform`): Theorems 3.1 and
   3.2 on a partition are proved with adapted coefficients and, as printed, refuted through the
   uniform ones (`PrintedGaps.lean`, 16 November; review owed).
4. **Translation bridges.** Each reading choice of `audit/READINGS.md` that can be proved
   equivalent to the paper's wording is proved so in Lean.
5. **Reviews of the statements added on 13 November** (Remark 2.1, the Introduction's
   no-triple claim, the Cucker–Smale converse, the paper-class refutations of item 7, and
   Remark 4.3's Euler clause after its threshold was dropped).
6. **The 122 printed proof steps** (`step:` units): each read once, non-blind
   (`audit/reviews/proof-steps/`); blind reviews through `machinechecked review` are running.
7. **Printed clauses that omit adaptedness.** All refuted in the paper's class (issue #15).
   Proposition 4.1 and its constant clause: `Proposition41Printed.lean`, with a gate on the
   field opened by the Euler error of a deterministic drift; Lemma A.3:
   `LemmaA3Printed.lean`, with a generator made for one grid (14 November; reviews owed). The
   others: Sections 2–3 with one driver per grid, a
   martingale on `[0, T]` (`PrintedRefutationsLiteral.lean`, issue #8), and with one process driving
   every grid, the Brownian motion (`PrintedRefutationsSingle.lean`, 15 November; Corollary 2.2 in
   `UniquenessSingle.lean`, 16 November, with a generator that depends on the law; reviews owed), Section 4 and Lemma A.2 with a generator that reads the current
   increment on shrinking windows (`Section4Printed*.lean`, `LemmaA2Printed.lean`; verified in
   `audit/verify/`). The literal continuous-time solution space (issue #9) is refuted for
   Lemma 2.3 and the λ = 0 solvability, which justifies the grid reading; Theorem 2.5's literal
   clause is refuted with no correction. The omitted adaptedness is one omission with several
   affected statements.
   Transfers merged on 14 November: progressive
   versions of `ℳ²` processes and the transfer of the paper's solutions with continuous `X, Y`
   (`Bridges/Progressive*.lean`, issue #14). Path continuity is no longer assumed
   (`Bridges/ProgressiveClosure.lean`, 16 November: an `ℳ²` solution has right-continuous
   modifications of `X, Y` that leave the error and the estimator unchanged); in place of
   `Generator.IsProgressiveσ` the transfer assumes the strictly weaker
   `Generator.IsMeasurableLawσ` (`Bridges/ProgressiveSigma.lean`): `σ` jointly measurable in all
   arguments at laws in `𝒫₂`, which is the paper's printed measurability, and adapted jointly
   in the law, which is derived from adaptedness at fixed laws and the Lipschitz condition
   (`Bridges/LawMeasurability.lean`, 16 November, by a countable approximation of `𝒫₂` in `W₂`
   with measurable indices). So the transfer's one hypothesis beyond the corrected statements
   is joint measurability of `σ`, and it may be taken with `𝒫₂` carrying the Borel σ-algebra
   of `W₂`, the paper's printed measurability (`Bridges/WassersteinBorel.lean`, 16 November:
   symmetry and the triangle inequality of `W₂` by gluing, and every `W₂`-open set of `𝒫₂` is
   measurable for the evaluation σ-algebra;
   `time_error_adapted.of_solvesMVFBSDEM2_isJointlyMeasurableLawσW2`). The hypothesis uses the
   product of the Borel σ-algebras, which is the Borel σ-algebra of the product by
   separability; that last identification is not formalised. It is needed because `SolvesMVFBSDE` asks the
   diffusion along the solution to be progressive at every point; stating Section 4 for
   `SolvesMVFBSDEM2` would remove it and is not done; Section 4 with adapted coefficients on a finite horizon, without an extension on the
   same space (`Horizon/`, `PaperSpec/Section4Horizon.lean`, issue #13; clauses of the inventory
   with witnesses since 16 November, reviews owed; the
   printed clauses and Lemma A.3 are not restated there; Remark 4.1 is, in
   `Section4HorizonRemark.lean`, 16 November); the `ℳ²` reading of
   (H.1)(3) and its relation to the pointwise one (`Bridges/IntegrabilityReading.lean`, issue
   #10).
8. **Smaller items.** Sixteen definition entries are "not yet stated". Three of them restate
   definitions that are already linked or reviewed elsewhere: (1.1) in the Introduction
   (`eq:fbsde_conts_intro`; `SolvesMVFBSDE`, linked from `sec4:continuous-mvfbsde`), the
   estimator (1.2) (`eq:error_estimator_intro`; `introEstimator`) and the grid tuple of Lemma
   A.3 (`appA2:grid-tuple`; `zBar`, linked from `eq:error_T_N`). Linking them voids the
   existing reviews of those definitions (the reviewers did not read the added passage, or
   its notation macros): when it was tried on 14 November, "formal: accepted" fell from 20 to
   9 for the three links and from 20 to 16 for the estimator alone, so all three were undone
   (MachineChecked #742). They should be linked together with a fresh review of each
   definition against all its passages, or scoped `part-of` the claim that carries it. The
   other thirteen have no Lean declaration that states them, and a link would claim a
   correspondence that is not there. Proposed scopes, for the owner to decide (a scope decision
   is reviewed):
   - Standing conventions, carried by binders and not by a declaration: the probability space
     and filtration (`notation-probability-space`), the filtration larger than that of the
     noise (`notation-filtration-content`), componentwise almost-sure relations
     (`notation-componentwise-as`), the index sets (`notation-index-sets`), "efficient" and
     "reliable" (`sec3:efficient-reliable-defs`). Proposed: `expository`, each with the READINGS
     row that records how Lean carries it.
   - Notation inside a printed proof: the interpolated coefficients and differences of the
     proofs of Lemma A.2 and Proposition 2.1 (`appA:lemA2:notation`, `appA:stab:setup`; the
     interpolation itself is inside `SolvesLambda`, already linked from (2.3)), the set-up of
     the proof of Proposition 4.1 (`appA2:time-error-setup`) and the remainder `Σ_i` of (A.21)
     (`eq:Sigma_i_conts`). Proposed: `proof-step`, read with the steps of their proofs.
   - Constructions of the printed proof of Lemma 2.3 in its two cases (`appA:linex:setup`,
     `eq:riccati_n>m`, `eq:dX_n>m`, `appA:linex:defs-m>n`). The Lean proof uses one construction
     for both cases (`LinearScheme.rr`, `Pm`, `Zs`, `Xs`, `Ys`, `Ms`), not the printed ones.
     Proposed: `proof-step`, with a note naming the Lean construction that replaces them.
   Also: a candidate corrected clause of Theorem 4.2 for approximations that follow
   the Euler recursions (below; not stated); scope reviews, the advisory warnings on passage
   bounds, Comparator replay, the release gate.

## Stretch goals: the claims out of scope

The 200 claims out of scope keep their scope in the inventory: the scope says what kind of
passage a claim is, and MachineChecked has no status for "in scope, optional" (a claim marked
`formal` without a clause is an obligation and fails the release gate). What could still be done
for each kind, after everything above:

- **Proof steps (122).** Each printed step as a Lean lemma linked to its claim, so that a step
  is checked and not only read. The 39 steps read as failing or having a gap come first.
- **Part of another claim (22).** Nothing to prove: each is carried by the claim it names. The
  stretch is a review that the named claim does carry it.
- **Literature (15).** Results of other papers. Only those the paper's own proofs use are
  candidates, first the existence and uniqueness of the solution of (1.1), which Section 4
  takes as a hypothesis. The others are beyond the paper as written.
- **Empirical (14).** The experiments of Section 5. Not statements Lean can prove; the stretch
  is a reproduction of the reported numbers by a script kept under `audit/verify/`.
- **Expository (27).** No checkable content.

## How the work is run

Everything goes through MachineChecked's full assessment (`machinechecked.toml`). For one claim:

1. **Statement.** An author agent writes a closed proposition under `PaperSpec/`, a witness and
   (when asked) the proof under `Acceptance/`, the claim's `clauses` in `audit/claims.json`, and
   its account under `audit/reviews/accounts/` (no marker). Brief:
   `tools/orchestration/briefs/STATEMENTS.md`.
2. **Review.** A reviewer agent in a separate session runs `machinechecked review`: `read`,
   `lock` (its reading of the paper), `show` (the Lean, only now), `decide`, `author`, `submit`,
   `export`. Brief: `tools/orchestration/briefs/REVIEW.md`. One built checkout can serve several
   reviewers at once, each under its own `MACHINECHECKED_REVIEWER`. A reviewer without Lean
   runs the same steps in a clone, against `review-snapshot/` (kept current by `machinechecked
   build`; the paper's text is left out and read from arXiv, checked against its digests).
3. **Promotion.** The maintainer runs `machinechecked review promote --accept-same-family --yes
   REPORT.json`. It archives the report under `audit/reviews/reports/` and writes the marker.
4. `machinechecked check` then gives the claim's status. Commit and push.

Rules learned on the way:

- **Push after every integration, and push every agent branch when its agent reports**
  (`git push origin wip/NAME`). Review exports and feedback files go into the repository or a
  pushed branch the moment they exist. Nothing of value stays only in a scratch directory.
- Agents work in their own worktrees (`tools/orchestration/mkwt NAME`), build through
  `tools/orchestration/lrun` (two build slots), and never touch `main`; the orchestrator
  squash-merges. Pull requests from the owner's reviewers (documentation, review reports) are
  merged without asking (owner's instruction, 12 November).
- **Review files.** Promotion writes a definition's marker into `audit/reviews/definitions.md`
  and a proposition's into `audit/reviews/RSZ.md`; neither may have a heading (MachineChecked
  0.1.25). Nobody edits them by hand. Promote each report once: a second `promote` of the same
  report writes every marker again. A report that cannot be promoted (a "narrower" verdict) is
  kept under `audit/reviews/pending/`, its content summarised in the account.
- **Blindness on promotion.** A definition used inside a statement is refused if its reviewer
  saw the statement first: review a new definition in its own pass, before its statements.
- **Hidden σ-algebras.** `review show` prints `StronglyMeasurable (U i)` and `Measurable f`
  without a σ-algebra passed as an argument (MachineChecked #607). Tell reviewers of such units,
  after they lock their reading, to read the definition's source as well, and to say in the
  report that they did.
- `decide … "faithful with representation choices"` and `narrower` need `--detail FILE`;
  `review lock` takes no `--json`; `broader` takes coverage `full` or `partial`.
- **Run `machinechecked check` alone.** It takes about fifteen minutes; with a Lean build beside
  it, or on a nearly full disk, the container has restarted. One at a time per machine.

## Framing of the findings

From `audit/reviews/paper-presumed-correct-2026-11-13.md`: each finding is stated as one of a
formula false under its literal quantifiers, an intended result recoverable by a convention, or
a claim about an algorithm's outputs. The main findings:

- **One omitted adaptedness assumption** in (H.1), with several affected statements (FINDINGS
  item 1); with it added, every affected result is proved.
- **Theorem 4.2's endpoint finding** is a mismatch between the displayed error `ERR` and the
  theorem's generality (every triple of `S_N^0`). For approximations that follow the forward
  Euler step with an exact terminal condition, or both Euler recursions (the hybrid scheme
  (5.3), the deep BSDE recursion (4.7)), `ERR_π ≤ C(ERR + ω̄(τ)²)` and the bound by `ERR` holds:
  a candidate corrected clause for that class, not yet stated in Lean.
- **(5.5)'s rate** fails for arbitrary approximations of the displayed form (5.3), not shown for
  outputs of the paper's algorithm; it says nothing about the reported experiments.
- **Section 5's parameter conditions**: `c_g > 0` for (H.1) in Section 5.1; (H.1) fails for
  Cucker–Smale at `β = 0`, where Theorem 3.1, which needs only (H.1)(2), still applies.

## Settled decisions

- **One audit, of arXiv v3's text.** The journal version is arXiv v3 after copy-editing
  (`audit/notes/versions.md`): same mathematics, twelve statements renumbered, one parenthesis.
  Docstrings give both numbers where they differ. The remote branch `arxiv-v3` is obsolete and
  to be deleted (the session's GitHub access could not delete it).
- **Readings of the paper** are those of `tools/orchestration/briefs/DESIGN.md` and
  `audit/READINGS.md`: processes are their grid values; `Z` has no terminal value; martingale
  means martingale on the grid; the driving martingale is quantified after `N`; squared `L²`
  quantities are in `[0, ∞]`; each item of (H.1) is its own predicate and adaptedness of the
  coefficients (`Generator.IsAdapted`) is kept apart from (H.1).
- **A false printed statement gets two clauses**: "as printed" (to be refuted) and the
  corrected one with `"corrects": "as printed"`. A clause restricting a claim believed true
  (the `c_g` ranges of Section 5.1) is named "restricted to …" and carries no `corrects`.
- **One standard for `refute`.** A `refute` mark only for a refutation in the paper's class
  (complete space, complete right-continuous filtration, jointly measurable coefficients); a
  refutation in Lean's wider class, or of the Lean encoding of an undefined expression, carries
  none. A refutation involving a pole must exhibit an admissible solution, not rest on Lean's
  values for undefined expressions.
- **Quantifier order**: the printed order (space, filtration and generator first; then the
  constants; then `N ≥ N₀`, the driver and the rest). A printed claim about what a constant
  depends on is a further clause in the uniform order. Every statement takes `0 < T`, `1 ≤ N`
  and a probability measure explicitly.
- **The introduction's and abstract's summaries** of the theorems are `part-of` those theorems.
- **Two libraries.** Sections 2–3 are Mathlib-only (`MVFBSDE`); Section 4, Section 5 and
  Appendix A.2 are in `MVFBSDEContinuous`, on LevyStochCalc's Brownian motion and `L²` Itô
  integral, and take the continuous solution as a hypothesis (the paper cites its existence).

## Open questions

- A definition that the paper does not print (`Generator.IsAdapted`, and any definition made
  for a corrected clause) has no passage to be reviewed against: its honest verdict against the
  paper is "narrower" or "faithful to the correction", which the current MachineChecked
  promotes with that verdict.
- Witness policy for statements of the form "for all large `N` and every driver": the concrete
  setting gives a driver for every `N`; say in each witness which quantified objects it covers.

## Build caches and a new session

Two Lean libraries, both default targets: `MVFBSDE` (discrete part, Mathlib only) and
`MVFBSDEContinuous` (on LevyStochCalc, pinned in `lakefile.toml`; it brings BrownianMotion and
MathFin into the manifest, but only imported modules are built). CI restores the nearest saved
build before `lake build`, and every push to `main` saves the build of both libraries and of
every dependency Mathlib's cache does not supply, and publishes it to the `build-cache` release
(`machinechecked cache`; the three newest are kept). The release is written by CI only. After
adding or changing a dependency, push to `main` so that CI publishes the new build.

The cloud environment's setup script installs TeX Live, `latexmk`, Poppler, `zstd`, elan and
MachineChecked 0.1.25. The SessionStart hook `.claude/hooks/session-start.sh` then installs what
is still missing, clones MachineChecked's sources to `/home/user/machinechecked` (the briefs read
its docs there), and restores Mathlib's cache and the saved build once per set of Lean inputs.
A session then needs only `lake build --rehash`.

`audit/axioms.md` lists the axioms of every `accept`, `refute` and `witness` declaration of the
inventory. Regenerate it after `tools/orchestration/lrun lake build` with
`tools/orchestration/lrun python3 tools/axiom_report.py`, which exits non-zero when a declaration
depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` or is not found.

## MachineChecked feedback

The MachineChecked issues that block or slow this audit, ranked:
cgarryZA/mvfbsde-aposteriori-lean#6 (an epic; the owner works from it). Keep it current when an
item is fixed or a new blocker appears.

Standing rule (`CLAUDE.md`): every bug, missing feature, and every check made by other means is
raised as an issue on MachineChecked's repository, generically. Each agent writes its items to
one file, `audit/notes/mc-feedback/<agent>.md`, committed with its branch (format in
`tools/orchestration/briefs/COMMON.md`). Whoever runs the session searches the open issues,
files each item or comments on an existing issue, records one line per item in
`audit/notes/mc-feedback/FILED.md`, and then deletes the agent's file: `FILED.md` is the record.
