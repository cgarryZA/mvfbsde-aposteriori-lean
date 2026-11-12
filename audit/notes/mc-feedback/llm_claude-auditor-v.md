## `review show --json` is too large to read without a custom extractor
kind: enhancement
what: `review show UNIT --json` for one statement was 0.4-3.4 MB (segments, math trees, expansions
for every definition). To read the statement and its definitions I had to write a script that
prints each declaration's text and, for structures, each field's type. The plain-text `show`
exists, but there is no compact JSON stage (statement text, binders, each definition's source or
field list).
why: reviewers (often agents) need the elaborated statement and the definitions, line by line;
megabytes of render data crowd that out and push reviewers to ad-hoc scripts.
done when: `review show UNIT --json --compact` (or a `--fields`) prints statement texts and, for
each definition, its source text or its structure fields with types, under ~50 KB for a typical unit.
example: a unit `spec:Demo.bound` with 30 definitions yields 2 MB of JSON; the compact view yields
the theorem text plus `structure Foo where a : ... ; b : ...` for each definition.
context (private, will not be published): Section 5.1 units of the RSZ formalisation.

## Structure definitions in `show` have no source text, only field types
kind: enhancement
what: for `structure` definitions (`kind: inductive`), `lean_source` is null, so the field
docstrings and the exact source (with σ-algebra arguments such as `StronglyMeasurable[𝓕 t]`) are
not shown; field types are printed without the explicit σ-algebra, so I had to open the source
file for two declarations.
why: whether adaptedness is to the right σ-algebra is exactly what a reviewer must check; the
review page should not hide it.
done when: `show` gives the source text of structures as it does for defs, and pretty-prints
`StronglyMeasurable[m] f` / `Measurable[m] f` with the explicit σ-algebra.
example: `structure Adapted (F : Filtration ℝ m) (U : ℝ → Ω → E) : Prop where adapted : ∀ t,
StronglyMeasurable[F t] (U t)` is shown as `field adapted : ∀ t, StronglyMeasurable (U t)`.
context (private, will not be published): `InM2`, `IsItoIntegrand` in the Section 5.1 units.

## No workflow for a numerical sanity check of an asymptotic claim
kind: enhancement
what: to judge whether a printed `= ... + O(N^{-2})` was plausible I wrote a script computing both
sides for N = 4..64 on a concrete instance; MachineChecked has no place to attach such a check
(script, parameters, output) to a claim as evidence, nor a prompt suggesting it for O(·) claims.
why: asymptotic remainders are a common place for printed claims to be wrong; a recorded numeric
check tells the author whether to attempt a proof or a refutation.
done when: a reviewer can attach a "numerical check" artifact (script hash, inputs, output table)
to a unit, shown beside the claim and in the issue draft; the checklist suggests it for claims
with O(·), o(·) or rates.
example: "Lemma 4: A_N = B_N + O(N^{-2})"; attached check prints N·(A_N - B_N) ≈ const, refuting
the rate.
context (private, will not be published): (5.5) of the paper, unit lq_true_error.

## Equation numbers of a section must be counted by hand
kind: enhancement
what: `read` gives passages with line numbers but not the printed equation numbers; to cite
(5.1)-(5.12) I counted numbered environments in the LaTeX (subequations, split, \nonumber) myself.
why: reviews and issue drafts cite equations by number; counting by hand is error-prone.
done when: `read` (and `compare`) show the equation number each displayed label receives in the
printed paper, computed from the LaTeX numbering rules, for every `\eqref` in a passage.
example: a passage citing `\eqref{eq:flow}` shows "(3.4)" beside it.
context (private, will not be published): Section 5 of the paper.

## Verdict vocabulary has no slot for "faithful, but the printed claim looks false"
kind: enhancement
what: for a spec that faithfully states a printed claim I believe false (and that is unproved),
the only verdict is `faithful` / `faithful with representation choices`; the warning lives only in
the free-text comparison, and the issue draft is an "explanatory note", not a defect of the paper.
why: the maintainer needs a structured signal that the claim should be refuted, not proved.
done when: `decide` accepts a flag (e.g. `--printed-claim suspect --evidence FILE`) that is kept in
the report, shown on the claim, and produces an issue draft "printed claim appears false".
example: spec `Demo.rate` states "A_N = B_N + O(N^{-2})" faithfully; reviewer flags it suspect with
a counterexample sketch.
context (private, will not be published): lq_true_error.
