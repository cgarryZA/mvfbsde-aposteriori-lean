## Review page: let a reviewer list the parameters a constant may depend on and check them against the binder order
kind: enhancement
what: For a "the constant depends only on A, B, C" claim, the reviewer had to read by hand, in
the elaborated statement, which binders come before the `∃ C` and which after. Nothing in
`review show` lays this out: it gives no list of the binders before and after each existential,
and no way to state the expected set in the reading and have the tool compare it.
why: A uniformity claim stands or falls on its quantifier order. A binder put on the wrong side
of `∃ C` is easy to miss in a 40-line statement.
done when: `review show --json` gives, for each existential binder, the binders it lies under
and those under it. The reading can name an expected dependency set that `decide` displays next
to that list.
example: for `∀ a b, ∃ C, ∀ n x, P a b C n x` the page shows "C depends on: a, b; uniform over:
n, x". A reading that states "C may depend on a only" is flagged on b.
context (private, will not be published): three constant-dependence units (a remark that applies
an earlier constant list to three later results).

## `review show --json` is several MB per unit; give a compact view of the definitions
kind: enhancement
what: The `show` JSON of one statement unit was 3.6 to 5.8 MB, mostly segment and position
markup. To see each definition's fields and value I had to write a small script.
why: Reviewers, and agents above all, need the elaborated text of each definition and each
structure field. The rendering markup is noise to them, and the size crowds their context.
done when: `review show UNIT --format text`, or a `--compact` JSON, prints each declaration and
each used definition as name, docstring, signature, value or structure fields in plain text.
example: `review show spec:Demo.bound --format text` prints `structure Demo.Hyp: field pos : 0 < c`
and so on.
context (private, will not be published): reading AssumptionH1, TimeRegularity, errGrid and other
definitions for three units.

## Flag a unit whose claim is recorded as false while it is being reviewed as "as printed"
kind: enhancement
what: One unit stated a printed theorem one of whose conjuncts is false (recorded by the author).
The review flow showed this only after the verdict, in the author's notes. That is correct for
blindness. But nothing in the report then says that a faithful verdict on that unit marks a
proposition no proof can establish.
why: A maintainer who reads "faithful" on an as-printed clause may expect a proof to come.
done when: After `decide`, if the claim has a refutation clause that targets this
proposition, `author` (and the exported report) says so in one line.
example: unit `spec:Demo.thm_as_printed` decided faithful; `author` says "this proposition is
refuted by `Demo.Acceptance.thm_as_printed_false`".
context (private, will not be published): the Theorem 4.2 constant-dependence unit.
