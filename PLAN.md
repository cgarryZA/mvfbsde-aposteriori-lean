# Plan

The plan of record for formalising the paper (`README.md`) and auditing the formalisation with
MachineChecked. Read it at the start of a session; update it when a step is done. It holds
what is being built, the settled decisions, and what the next session must know. The record of
what is established is `machinechecked check`, never this file.

## Where things stand (12 November 2026, second session)

On `main` (`machinechecked check` is the record; reviewers are AI models of the author's family,
promoted with `--accept-same-family`, so "accepted" is not a human review):

- **Inventory**: `audit/claims.json`, 302 claims of arXiv v3; 46 to be stated and proved
  (`RSZ:sec3:efficiency-any-grid` is now `part-of` Theorem 3.1). No scope decision reviewed.
- **Definitions** of Sections 2–3 (`MVFBSDE/Basic.lean` to `Estimator.lean`, plus
  `SpectralNorm`, `IntroEstimator`, `AprioriEstimate`, `Coupling`): 73 of the 75 original units
  reviewed and promoted, and the new ones. Not promoted: `Generator.IsAdapted` and its
  constructor (verdict "narrower": see "Open questions", MachineChecked #639).
- **Concrete setting** `MVFBSDE/Examples/`: the coin walk (driving martingale for every
  `T > 0`, `N ≥ 1`), the linear generator ((H.1) with constants 1, adapted), a one-coin setting,
  and solutions of the linear scheme (`linSol`, `walkTuple`).
- **Statements**: Section 2 (`PaperSpec/Section2.lean`, 17 propositions), Section 3
  (`Section3.lean`, 13), the coupling bound (`Introduction.lean`), Lemma A.2 (four clauses in
  `AppendixA.lean`). Authors' accounts under `audit/reviews/accounts/`. Witnesses for all but
  Proposition 2.4 (four clauses) and `lambda_one_implies` (their premise needs the discrete
  BSDE solved; PLAN item 8).
- **Accepted**: Lemma A.1, the coupling bound, the estimator through the auxiliary processes,
  its reduction to the Introduction's estimator.
- **Reviewed and promoted statements** (no proof yet): Theorems 3.1, 3.2, Remark 3.1, the
  auxiliary processes in `S_N` (as printed), Proposition 2.4 and its dependence clause, Theorem
  2.5, Remark 2.1's PRP claims, the uniform clause of Lemma A.2.
- **Fixed after the first reviews and re-reviewed** (`53cdd41`, reviewer l, promoted): our
  translation errors in Lemma A.2 (now the uniform statement, as the lemma prints), the
  equivalence sentence (now for large `N`) and Remark 2.1's example (any two-valued
  coordinates); Proposition 2.1 asks measurability of the second generator so that its
  expectations are defined (a reading, not a correction). Corollary 2.2, Lemma 2.3 and the
  λ = 1 sentence are reviewed too. `stab_exp_journal` and `rmk21_bernoulli_prp` (general `d`)
  are refutation targets; their refutations must not use the uniformity over the driving
  martingale that the Lean statements add (READINGS row 38).
- **Theorem 3.1**: proved with adapted coefficients (`Efficiency.lean`), and refuted as printed
  in the paper's class (`Examples/FiniteCoin.lean`: finitely many coins, each revealed at the
  right endpoint of its interval; complete space, right-continuous filtration containing the
  null sets, a jointly measurable diffusion coefficient `x·ε_{j(t)}`, all proved). A finite
  space suffices because the printed constant comes before the space. The counterexample meets
  what Theorem 3.1 assumes ((H.1)(2) and measurability), not the full (H.1). The earlier
  coin-space refutation (`Examples/FutureCoin.lean`) is kept as a lemma.
- **Lemma A.2**: proved with adapted coefficients, the constant depending only on `G, β₁, β₂,
  L` (`Stability.lean`, `AprioriBound.lean`, `AprioriTheorem.lean`; `audit/notes/lemA2-proof.md`).
  The formal proof makes explicit two routine justifications the paper leaves implicit
  (integrability of the cross terms; integrability of the second generator's terms, handled by
  a case split, with no example of an undefined expectation known) and corrects two typos. None
  changes the statement. Next: Proposition 2.1 from it, then Theorem 3.2.
- **Lemma 2.3**: proved, accepted (`OrthDecomp.lean`, `RiccatiMatrix.lean`, `LinearScheme.lean`;
  `audit/notes/lem23-proof.md`). It is a statement about all generators at λ = 0, so needs no
  adaptedness. The Lean route is shorter than the printed one (no case split on `m` and `n`,
  no rank condition); the printed proof omits four routine justifications and has no gap.
  `OrthDecomp.lean` is the decomposition Proposition 2.4 needs.
- **Proposition 2.1** (with adapted coefficients) and **Proposition 2.4** (both clauses, with
  adapted coefficients): proved (`Stability*.lean`, `Continuation.lean`,
  `Acceptance/Section2Stability.lean`; `audit/notes/prop21-proof.md`, `prop24-proof.md`). The
  constants are explicit functions of `T, G, α, β₁, β₂, L`, not of `d` or the space, which
  closes the dependence clause of 2.4. The printed proofs: routine justifications omitted, two
  typos, and one uniformity used but not printed (Proposition 2.1 does not print the uniformity
  that 2.4's dependence claim uses). `K₁` does depend only on `T, L` as printed: (H.1) gives
  `β₂‖G‖ ≤ 2L` (an earlier note said otherwise; corrected).
- **Corollary 2.2, Theorem 2.5** (with adapted coefficients) and **the λ = 1 sentence** (as
  printed): proved (`Acceptance/Section2WellPosedness.lean`), with witnesses for the λ = 1
  sentence and all of Proposition 2.4. The printed proofs omit routine justifications only
  (Theorem 2.5's repetition uses that `c₀` is uniform in `λ₀`, which Proposition 2.4 states only
  in its dependence remark). With this, Section 2 is proved under the added adaptedness.
  `Section2Refutations.lean` proves `¬ PaperSpec.wp_bwd_imp` in the formal class only: no
  `refute` mark (item 9).
- **Theorem 3.2, Remark 3.1, the equivalence sentence, the auxiliary processes in `S_N`** (with
  adapted coefficients): proved (`Reliability*.lean`, `Acceptance/Section3Reliability.lean`;
  `audit/notes/thm32-proof.md`): Proposition 2.1 at `λ₀ = 1`, the auxiliary processes as the
  second system. The printed proofs: three typos and routine justifications omitted; no gap
  beyond the adaptedness already recorded. **With this, the discrete part (Sections 2–3,
  Appendix A.1) is proved in Lean under the added adaptedness**, every constant with the
  dependence the paper prints. What remains of it: reviews of the corrected clauses (#639), the
  refutations in the paper's class that need one space for all large `N` (item 9), the scalar
  Bernoulli example, the 122 printed proof steps (item 7).
- **Section 4**: definitions (`MVFBSDEContinuous/`, on LevyStochCalc) and statements reviewed
  and promoted; the Brownian grid increments are a driving martingale for the same filtration.
  Theorem 4.2's bound by `ERR` is refuted for every Brownian setting of the formal class, but
  carries no `refute` mark until the Lean filtration is identified with the paper's (READINGS
  row 59; FINDINGS item 3): one consistent standard for every `refute`. Non-vacuity of the
  Section 4 hypotheses is already shown by the zero solution of the linear generator; a nonzero
  solution is being added as a further test. Remark 4.1's printed justification is too brief
  for a general `M²` process, but the remark is about the solution, whose equations give more
  regularity: a routine justification left implicit, settled by its proof (both claims of
  Remark 4.1 proved as printed, `audit/notes/rmk41-proof.md`; they need neither adaptedness of
  the coefficients nor monotonicity).
  Proposition 4.1 is proved with adapted coefficients (FINDINGS item 6: by the route through
  Theorem 3.2, since the printed Lemma A.3 has gaps). Every Section 4 clause has a witness.
  Theorem 4.2 is proved with adapted coefficients in all its true forms: both bounds with
  `ERR_π`, the bound of `ERR` by the estimator, and the three under one constant
  (`Acceptance/Section4Estimates.lean`, `audit/notes/thm42-proof.md`). The printed step that
  concludes the bound by `ERR` is false (the terminal values are not in `ERR`); the rest of the
  printed proof holds, with two typos. Remark 3.1's "similar remarks" for
  Proposition 4.1, Theorem 4.2 and Corollary 4.3 (no explicit dependence of `C` on `m, n, d`)
  are six further clauses of `RSZ:rmk:constant_dependence`, as printed and with adapted
  coefficients, `C` chosen before the dimensions and before the modulus of (H.2) (READINGS 64).
  The adapted ones are proved (`Acceptance/Section4Dependence.lean`): the factor `d` of the
  earlier Lean constant of Proposition 4.1 (Cauchy–Schwarz across Brownian coordinates) is
  replaced by the matrix Itô isometry (`TimeError/ItoIso.lean`). Corollary 4.3 and Remark 4.3 are
  proved with adapted coefficients. The printed Theorem 4.2 clause implies the refuted
  `a_posterior_conts` (no `refute` mark, as above). The identification of the filtration is
  proved (`Filtration/Blumenthal.lean`), and Theorem 4.2's bound by `ERR` carries its `refute`
  mark. Besides reviews, Section 4 still owes: Lemma A.3 as printed (not settled by the
  alternative route to Proposition 4.1); the printed clauses of Corollary 4.3 and Remark 4.3
  without adaptedness (undecided).
- **Section 5** (`MVFBSDEContinuous/Examples5/`, `PaperSpec/Section5.lean`,
  `audit/reviews/accounts/Section5.md`; not reviewed): refuted as printed with corrected
  statements proved: the first example satisfies (H.1) only if `c_g > 0`, which the paper does
  not assume; the Cucker–Smale example at `β = 0` satisfies (H.2) but not (H.1)(1), for any
  constants. Proved: (H.2) for the first example, Euler = Milstein, the estimator formula (5.6),
  the parameters, the terminal-loss formulas (5.10), (5.12). Stated, not proved (need Itô's
  formula and uniqueness): the decoupling field, the mean of `Y`, `Z`, the true-error formula,
  `Y¹ = Z¹ = 0`, the Riccati form, the reduction. The true-error formula's `O(N^{-2})`
  is refuted in Lean (no `refute` mark, not reviewed; FINDINGS item 15): with a growing family
  (`lq_true_error`) and with the fixed family `ŷ ≡ -5`, `ẑ ≡ 0`, the margin at least `1/N`
  (`lq_true_error_bounded`; on the proper interval `[0, 2]`, `lq_true_error_bounded_proper`).
  `lq_true_error_relative` is reduced to a strong Euler bound (`Acceptance/Section5Relative.lean`),
  not proved: it needs the decoupling field for every solution (`audit/notes/sec5-proofs.md`). The reduced Cucker–Smale system is the author's
  derivation (the paper does not print it): a reviewer must check it. Equation numbers of
  Section 5 counted by hand; the inventory titles' (5.4) for the Cucker–Smale system is (5.8).
- **Second reading of the ledger** (`audit/reviews/second-reading-2026-11-12.md`, a non-blind
  AI review; PR cgarryZA/mvfbsde-aposteriori-lean#1): all 64 rows assessed; its amendments and
  qualifications are applied to READINGS and FINDINGS. Left open: expose Remark 4.3's Euler bound
  for every `N ≥ 1` (the Lean proof gives it; the inventory clause has a threshold).
- **Section 5.1, negative `c_g`**: the decoupling field, `Z = ση` and the mean of `Y` are proved
  wherever `η` (resp. `η̄`) has no pole on `[0, T]` (`Acceptance/Section5Poles.lean`). Beyond the
  poles, the displayed mean formula is not well-defined at parameters that admit a solution
  (`lq_mean_Y_neg_cg` refutes the Lean encoding, whose integral takes a value the paper's does
  not); recorded in the account, no `refute` mark. A refutation involving a pole must show an
  admissible solution, not rest on Lean's values for undefined expressions, and respect the
  paper's implicit parameter restrictions.
- **Every "with adapted coefficients" clause** (12) is reviewed "narrower", as a correction
  must be, and cannot be promoted (MachineChecked 0.1.25).
- **Findings**, **notes**: `audit/FINDINGS.md`, `audit/notes/`. Agents' MachineChecked feedback:
  `audit/notes/mc-feedback/`; `FILED.md` there maps each item to its issue (#619–#651).

## How the work is run

Everything goes through MachineChecked's full assessment (`machinechecked.toml`). For one claim:

1. **Statement.** An author agent writes a closed proposition under `MVFBSDE/PaperSpec/`, a
   witness and (when asked) the proof under `MVFBSDE/Acceptance/`, the claim's `clauses` in
   `audit/claims.json`, and its account under `audit/reviews/accounts/` (no marker).
   Brief: `tools/orchestration/briefs/STATEMENTS.md`.
2. **Review.** A reviewer agent in a separate session runs `machinechecked review`: `read`,
   `lock` (its reading of the paper), `show` (the Lean, only now), `decide`, `author`, `submit`,
   `export`. Brief: `briefs/REVIEW.md`. One built checkout can serve several reviewers at once,
   each under its own `MACHINECHECKED_REVIEWER`.
3. **Promotion.** The maintainer runs `machinechecked review promote --accept-same-family --yes
   REPORT.json`. It archives the report under `audit/reviews/reports/` and writes the marker.
4. `machinechecked check` then gives the claim's status. Commit and push.

Things that bit, and how to avoid them:

- **Push after every integration, and push every agent branch when its agent reports**
  (`git push origin wip/NAME`). Review exports and feedback files go into the repository or a
  pushed branch the moment they exist. Nothing of value stays only in a scratch directory.
- Agents work in their own worktrees (`tools/orchestration/mkwt NAME`), build through
  `tools/orchestration/lrun` (two build slots), and never touch `main`; the orchestrator
  squash-merges. Conflicts are confined to import lines of `MVFBSDE.lean`.
- **Review files.** Promotion writes a definition's marker into `definitions.md` and a
  proposition's into `RSZ.md`; neither may have a heading (MachineChecked 0.1.25). Promote each
  report once: a second `promote` of the same report writes every marker again.
- **Blindness on promotion.** A definition used inside a statement is refused if its reviewer
  saw the statement first: review a new definition in its own pass, before its statements.
- **Hidden σ-algebras.** `review show` prints `StronglyMeasurable (U i)` and `Measurable f`
  without a σ-algebra passed as an argument (`StronglyMeasurable[m]`, `Measurable[m]`). The
  reviewers of `MemL2At`, `IsGridMartingale` and `Generator.IsAdapted` could not see it; one
  judged the martingale "broader" on that ground, wrongly. Until MachineChecked shows such
  arguments, tell reviewers of those units, after they lock their reading, to read the
  definition's source as well, and say in the report that they did.
- `decide … "faithful with representation choices"` and `narrower` need `--detail FILE`;
  `review lock` takes no `--json`; `broader` takes coverage `full` or `partial`.
- **Reviewers are AI models of the author's family**; promotion needs `--accept-same-family`.
  The README says what "accepted" therefore means. The owner confirmed on 12 November that
  such reviews are to be accepted; keep saying so wherever a status is reported.
- **Disk and memory.** A Lean build and `machinechecked check` at once, on a nearly full disk,
  ended the container. Keep the disk well below full and run one of them at a time per
  checkout.
- MachineChecked needs TeX Live with `latexmk` and Poppler (the list in
  `.github/workflows/ci.yml`), `~/.elan/bin` on `PATH`, and `pipx install machinechecked==0.1.25`.

- **Pull requests from the owner's reviewers** (documentation, review reports) are merged by the
  session without asking (owner's instruction, 12 November).

- **Framing of the findings** (`audit/reviews/paper-presumed-correct-2026-11-13.md`): each finding
  is stated as one of a formula false under its literal quantifiers, an intended result
  recoverable by a convention, or a claim about an algorithm's outputs. Theorem 4.2's endpoint
  finding is a mismatch between the displayed error `ERR` and the theorem's generality (every
  triple of `S_N^0`); for approximations that follow the forward Euler step with an exact
  terminal condition, or both Euler recursions (the hybrid scheme (5.3), the deep BSDE
  recursion (4.7)), `ERR_π ≤ C(ERR + ω̄(τ)²)` and the bound by `ERR` holds. A candidate
  corrected clause of Theorem 4.2 for that class; not yet stated in Lean.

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
  corrected one with `"corrects": "as printed"`. The known cases are in `audit/FINDINGS.md`:
  every result that needs adapted coefficients; the journal's drift term in Proposition 2.1;
  the bound by `ERR` in Theorem 4.2; the claims of Section 5 that an example satisfies (H.1).
- **Quantifier order**: the printed order (space, filtration and generator first; then the
  constants; then `N ≥ N₀`, the driver and the rest). A printed claim about what a constant
  depends on is a further clause in the uniform order. Every statement takes `0 < T`, `1 ≤ N`
  and a probability measure explicitly.
- **The introduction's and abstract's summaries** of the theorems are `part-of` those theorems.
- **Sections 2–3 are Mathlib-only.** Section 4 will need LevyStochCalc's Brownian motion and
  `L²` Itô integral (`audit/notes/substrate.md`): put it in a separate Lean library so that the
  discrete part builds without it, take the continuous solution as a hypothesis (the paper
  cites its existence), and publish that library's build cache from CI (see "Build caches").

## Redo first (the lost wave)

Each of these took one agent between five and twenty minutes. Run them again in parallel, from
`main`; the choices below were made by the first authors and reviewers and can be given to the
new ones as decisions, except where marked.

1. **Concrete setting** (`MVFBSDE/Examples/`, no theorem of the paper). `CoinSpace = ℝ → Bool`
   with `Measure.infinitePi` of a fair coin; `coinFiltration t` generated by the coins of index
   `< t`; `coinSign s ω = ±1`; `coinWalk T N k = √τ_N · ∑_{j<k} coinSign t_j` in dimension 1.
   Proved: `isDrivingMartingale_coinWalk` for every `T > 0`, `N ≥ 1` (the squared increment is
   `τ_N` at every point, so the covariance condition needs no independence), `W_1` is not almost
   surely constant, a coin of index `t` is independent of `coinFiltration t`, each sign has mean
   0. `linearGenerator` (`n = m = d = k`, `b = −y`, `σ = −z`, `f = x`, `g = x`) satisfies
   `AssumptionH1` with all constants 1 on any filtered probability space and is adapted. Coins
   at times between grid points or after `T` are free for coefficients that look at the future
   (the counterexamples to the statements without adaptedness).
2. **Section 3 statements** (`PaperSpec/Section3.lean`). Theorem 3.1: `C` chosen from `T` and
   `L` before the dimensions, the space, the generator, `N`, the driver and the tuples; bound
   `estimator / ofReal C ≤ errorSq`; clauses as printed and with adapted coefficients.
   Theorem 3.2: `∃ C, ∃ N₀`, for every solution; both clauses. Remark 3.1: the constants of
   (H.1) and the norms of `G` first, then `C`; the threshold `N₀` after the generator, since the
   remark says nothing about it. The equivalence sentence: as printed for all `N` (expected
   false) and corrected for large `N` with adapted coefficients. "Any grid": no clause
   (`part-of` Theorem 3.1). The auxiliary processes lie in the solution space: as printed and
   with adapted coefficients. The estimator through the auxiliary processes, and its reduction
   to the Introduction's estimator (a new definition `introEstimator`, with its row for
   `audit/READINGS.md`): both were proved.
3. **Lemma A.2 and the coupling bound.** `wasserstein2 μ₁ μ₂ ^ 2 ≤ meanSq P (X₁ − X₂)` in
   `[0, ∞]`, proved (the joint law is a coupling), with a witness on `Bool`; companion lemmas
   for later proofs (the bound for laws in real numbers under square integrability; the
   distance to `δ₀` as a second moment). Lemma A.2: four clauses (as printed; with both
   generators adapted; and each with the constant's dependence in the uniform order), the whole
   inequality in `[0, ∞]` since every term is nonnegative, concluding a named definition of the
   estimate (needs its row in `audit/READINGS.md`); the printed `ℝ^m` of the initial values
   read as `ℝ^n`; `‖G‖` the spectral norm.
4. **Section 2 statements** (Propositions 2.1 and 2.4, Corollary 2.2, Lemma 2.3, Theorem 2.5,
   the sentence that well-posedness at `λ = 1` gives that of the scheme, the checkable claims of
   Remark 2.1). The first author finished; the report did not survive. Brief in the same form
   as for Section 3: Proposition 2.1 with the drift term as the proof has it, the journal's
   printing as its own clause, the second generator asked only item (3) of (H.1).
5. **Definition reviews**: 75 units (`machinechecked review status`), three reviewers by module.
   First verdicts: all faithful, faithful with representation choices, or broader, except
   `Generator.IsAdapted` (narrower than the paper, as it must be: see "Open questions") and the
   martingale units (the hidden σ-algebra above). Points the reviewers raised for the
   statements: `IsLipschitzW2` does not itself ask `L ≥ 0`; the definitions allow `λ` outside
   `[0, 1]` and any `G`, `β₁`, `β₂`; `AssumptionH1` does not ask `T > 0` or a probability
   measure; row 18 of `audit/READINGS.md` should say that reading `ℳ²` pointwise in time is not
   comparable with the integrated reading.

## Then

6. **Witnesses** for every stated proposition, on the concrete setting.
7. **Review the 122 printed proof steps** (`step:` units; the question is whether the printed
   step holds; no Lean needed). The suspect steps are in `audit/FINDINGS.md` and
   `audit/notes/`.
8. **Proofs of the discrete part**, in dependency order (`audit/notes/sec2.md`, `sec3.md`):
   conditional-expectation lemmas (`𝔼_i|Z ΔW_i|² = τ|Z|²`, the cross term with the orthogonal
   martingale, the one-step orthogonal decomposition); Theorem 3.1 (elementary); Lemma A.2,
   then Proposition 2.1 (the long energy estimate; five smallness conditions on the step fix
   `N₀`); Corollary 2.2; Lemma 2.3 (matrix recursions of Riccati type and the decomposition);
   Proposition 2.4 (completeness of the solution space, Banach's fixed point); Theorem 2.5;
   Theorem 3.2 (Proposition 2.1 at `λ₀ = 1`).
9. **Refutations** of the printed clauses: the theorems without adapted coefficients; the
   journal's drift term at `λ₀ = 0`. Each must lie in the paper's class (complete space,
   complete right-continuous filtration, jointly measurable coefficients). Where the printed
   statement fixes the space (and the filtration, the generator and everything else quantified
   before `∃ N₀`) before the threshold (Propositions 2.1, 2.4, Corollary 2.2, Theorems 2.5,
   3.2), one setting must serve arbitrarily large `N` with all of those held fixed; a finite
   space cannot (`N` orthogonal nonzero increments in `L²`). Which admissible setting to build
   is an implementation choice: a Brownian motion on its usual augmented filtration (if a
   library provides it), or the usual augmentation of a countable coin space (right-continuous
   by construction; the work is that the martingale and covariance properties survive the
   augmentation). Not urgent: until it exists these refutations hold in the formal class only
   and carry no `refute` mark. For the journal's drift term, first isolate the defect as a
   lemma: on any admissible setting and grid, the deterministic data of
   `Examples/DriftSource.lean` violate the printed bound at `λ₀ = 0`. The omitted adaptedness
   is one omission with several affected statements, not several findings. Done in the paper's class: the Bernoulli example of
   Remark 2.1 for `d = 2` (`Examples/TwoCoins.lean`).
10. **Section 4**: definitions (Brownian setting, the continuous equation, `ERR`, `ERR_π`,
    `R_π`), statements, the refutation of the bound by `ERR`, Proposition 4.1 through
    Theorem 3.2 (`audit/notes/verification-section4.md`), Theorem 4.2, Corollary 4.3.
11. **Section 5**: the formal claims about the examples (two are false as printed).
12. Scope reviews, the 46 advisory warnings on passage bounds, Comparator replay, the release
    gate.

## Open questions

- A definition that the paper does not print (`Generator.IsAdapted`, and any definition made
  for a corrected clause) has no passage to be reviewed against: its honest verdict against the
  paper is "narrower", which cannot be promoted. Decide how such a definition is reviewed
  (against the finding it answers), and raise it with MachineChecked.
- Witness policy for statements of the form "for all large `N` and every driver": the concrete
  setting gives a driver for every `N`; say in each witness which quantified objects it covers.

## Build caches and a new session

Two Lean libraries, both default targets: `MVFBSDE` (discrete part, Mathlib only) and
`MVFBSDEContinuous` (Section 4 and Appendix A.2, on LevyStochCalc, pinned in `lakefile.toml`;
it brings BrownianMotion and MathFin into the manifest, but only imported modules are built).
CI restores the nearest saved build before `lake build`, and every push to `main` saves the build
of both libraries and of every dependency Mathlib's cache does not supply, and publishes it to
the `build-cache` release (`machinechecked cache`; the three newest are kept). The release is
written by CI only.

The cloud environment's setup script installs, at every fresh container: TeX Live, `latexmk`
and Poppler (MachineChecked compiles the paper), `zstd`, elan and MachineChecked 0.1.25. The
SessionStart hook `.claude/hooks/session-start.sh` then, in the session (the release is private,
so the restore needs the session's GitHub credentials): installs what is still missing, clones
MachineChecked's sources to `/home/user/machinechecked`, and runs `lake exe cache get` and
`machinechecked cache restore` once per set of Lean inputs (about ten seconds). A session then
needs only `lake build --rehash`. If something is missing (another environment, a failed step), the same by hand:

```sh
apt-get update && apt-get install -y zstd latexmk poppler-utils texlive-latex-extra \
  texlive-fonts-recommended texlive-science texlive-pictures lmodern
pip install machinechecked==0.1.25
lake exe cache get
machinechecked cache restore cgarryZA/mvfbsde-aposteriori-lean
lake build --rehash
```

Without a restore the build from source of everything not in Mathlib's cache took under three
minutes on four cores (12 November). The agents' briefs expect MachineChecked's sources at
`/home/user/machinechecked` (`git clone https://github.com/cgarryZA/MachineChecked
/home/user/machinechecked`) and read LevyStochCalc's under `.lake/packages/LevyStochCalc`.
After adding or changing a dependency, push to `main` so that CI publishes the new build.

## MachineChecked feedback

The MachineChecked issues that block or slow this audit, ranked: cgarryZA/mvfbsde-aposteriori-lean#6
(an epic; the owner works from it). Keep it current when an item is fixed or a new blocker appears.

Standing rule (`CLAUDE.md`): every bug, missing feature, and every check made by other means is
raised as an issue on MachineChecked's repository, generically. Filed from this project so far:
#567 to #618, and comments on #124, #568, #577 and #578. Agents write their feedback to a file
in the repository's `audit/notes/` (pushed with their branch); whoever runs the session files
it before the session ends, after searching the open issues for one to add to.
