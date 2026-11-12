## Review show output is too large to read; offer a compact text view
kind: enhancement
what: `review show UNIT --json` produced 2.4-3 MB per unit (segment-level markup of every
definition); I had to write a script to print each statement, each definition's signature,
value and structure fields. There is no compact human-readable form of the Lean stage.
why: a reviewer must read every definition a statement uses; a compact view (statement text,
then each definition's signature/body/fields once) would save time and avoid errors in ad hoc
scripts.
done when: `review show UNIT --format text` (or `--compact`) prints statement texts and each used
definition's text once, without segment markup, in a few KB.
example: a unit `spec:Toy.bound` using `Toy.norm` and `Toy.Admissible` prints three short blocks.
context (private, will not be published): seven Section 5 units, each over 2 MB of JSON.

## Show the sigma-algebra argument of measurability predicates in `review show`
kind: bug
what: the elaborated text prints `StronglyMeasurable (U t)` and `Measurable f` without the
explicit sigma-algebra (`StronglyMeasurable[F t]`, `Measurable[m]`), so adaptedness looks like
plain measurability; I had to open the source of each definition.
why: adaptedness to a sub-sigma-algebra is a material hypothesis; hiding it misleads a reviewer.
done when: `review show` prints the `[m]` argument whenever it is not the ambient instance.
example: `def Adapted (F : Filtration) (U) := forall t, StronglyMeasurable[F t] (U t)` is shown as
`StronglyMeasurable (U t)`.
context (private, will not be published): InM2, IsItoIntegrand, MemL2At in this project.

## Help judge refutations: show which fields of a refuted conjunction fail
kind: enhancement
what: to decide whether a refutation refutes the printed claim and not a stronger Lean variant,
I checked by hand that every other field of the assumption structure holds for the instance, so
that the failure must come from the field the paper's claim fails on. The tool could report,
for a refutation clause, which conjuncts/fields the refuting proof negates (or ask the author
to state it) and offer them to the reviewer.
why: a refutation that exploits a Lean-only strengthening of one conjunct is a straw man; the
reviewer must locate the failing conjunct.
done when: a refuted clause shows "fails at: field X" (from a declared witness lemma) in `show`.
example: refuting `forall p, A p /\ B p` where the proof only shows `not (B p0)`; show names B.
context (private, will not be published): (H.1) refutation for the beta = 0 example.

## Let a reviewer record "coverage partial" with the missing direction explicitly
kind: enhancement
what: for an equivalence-like claim ("reduces to") where Lean proves one direction, the only
place to say which part is missing is free text in the comparison.
why: the maintainer must find what to add; a structured "missing: converse" field would make
partial coverage actionable and visible in the status.
done when: `review decide ... --coverage partial --missing FILE` stores the missing part, shown in
`check` beside the claim.
example: claim "P reduces to Q", Lean proves P -> Q only; missing: Q -> P.
context (private, will not be published): cs_reduction.

## Equation numbers: show the paper's display numbers in `review read`
kind: enhancement
what: passages of numbered displays come with `"number": ""`; I counted the numbered
environments of the section by hand (subequations, split, nonumber) to know which is (5.10).
why: reviewers and docstrings cite displays by number; a manual count is error-prone.
done when: `review read` gives the computed display number (e.g. "(5.10)") for labelled displays.
example: a section with a subequations block and an align with \nonumber lines.
context (private, will not be published): Section 5 displays (5.8)-(5.12).
