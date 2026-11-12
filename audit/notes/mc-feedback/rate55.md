## Record the instance behind a refutation and whether it depends on a reading
kind: enhancement
what: A `refute` clause names only the refuting theorem. Nothing in the inventory records the
concrete instance (parameters, space, family) the refutation uses, nor which recorded readings
(ledger rows) the counterexample depends on. Here the refutation holds for every value of a
reading-dependent object (any filtration making the driver Brownian), which had to be argued in
prose.
why: A reviewer deciding whether a refutation counts against the printed claim needs to know
whether it leans on a contested reading; today that is buried in an account file.
done when: a refute clause can carry `instance` (theorem name of the instance/witness) and
`depends_on_readings: [...]` / `independent_of_readings: [...]`, and `machinechecked check`
shows them, warning when a refutation cites a reading marked "no refutation rests on this row".
example: claim `Toy:thm:rate` refuted by `Toy.not_rate`; instance `Toy.rate_instance`; reading
row 7 ("which filtration") declared irrelevant because the counterexample's integrands are
constant.
context (private, will not be published): refutation of the printed O(N^-2) remainder of (5.5).

## Warn when a refutation uses a family that the printed statement's quantifier order admits only weakly
kind: enhancement
what: The printed rate puts its constant after the numerical family; the Lean refutation used a
family growing with N (weights -N^4) to keep bounds crude. Whether a growing family is "in the
spirit" of the claim is a reviewer question MachineChecked could prompt for: show, beside a
refuted clause, the quantifier prefix of the spec and which existentials the refutation defeats.
why: Refutations exploiting a permissive quantifier order are easy to over-read as refuting the
intended (bounded-family) claim.
done when: `machinechecked review` displays the spec's prefix and asks the reviewer whether the
refuting instance is admissible under the printed reading and under the intended one.
example: `∀ f, ∃ C, ∀ n, |a_n(f) - b_n(f)| ≤ C/n²` refuted with `f_n` growing in `n`.
context (private, will not be published): see above.

## Bisecting elaboration timeouts reported at the declaration start
kind: docs
what: Several heartbeat timeouts were reported at the first line of a long lemma, not at the
offending tactic; finding the cause took repeated runs with `sorry` inserted at successive
points (a script). An agent guide note (or a `machinechecked` helper that bisects a declaration
by inserting `sorry`) would save time.
why: Agents formalising long analytic lemmas hit this often; each full-file run is minutes.
done when: AGENTS.md documents the bisection recipe, or a command `machinechecked bisect <decl>`
reports the first tactic block whose removal makes elaboration succeed.
example: lemma `foo` times out at `foo:1:0`; the culprit is `(memLp_const _).add h` whose
underscore elaborates badly; naming the constant fixes it.
context (private, will not be published): `rhsAt_last_ge` in the Section 5 rate refutation.

## Numerical sanity checks of a refutation should be attachable
kind: enhancement
what: The printed rate was first doubted from a Python computation (exact Gaussian moments);
that script lives in `audit/notes/` with no link from the claim. A claim could carry
`evidence: [path]` entries that `check` lists (not as proof).
why: Evidence that motivated a refutation should travel with the claim for reviewers.
done when: inventory clauses accept an `evidence` list shown by `check` and `review`.
example: clause "as printed" of `Toy:thm:rate` with `evidence: ["notes/rate.py"]`.
context (private, will not be published): `audit/notes/sec5-rate-check.py`.
