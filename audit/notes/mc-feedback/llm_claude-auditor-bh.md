## Show the type of numeric literals in exponents
kind: enhancement
what: `review show` prints statements and definition bodies with the pretty printer, which drops
type ascriptions such as `(1 / 2 : ℝ)`. An exponent `x ^ (1 / 2)` can be the real power or a
natural power `1 / 2 = 0`, and the printed text cannot tell them apart. The statement's math tree
carries the type for statements, but a definition's equations often carry only a `lean` text node.
I had to open the definition's `lean_source` in the JSON to see it.
why: a natural-number exponent `1 / 2` turns a square root into the constant 1 and silently
changes a Hölder or Wasserstein condition. A reviewer must be able to see this at a glance.
done when: `review show` (text and JSON) marks each numeric literal whose type differs from the
default or is not obvious from context (at least in exponents and divisions), for statements and
for definition bodies, e.g. `x ^ (1 / 2 : ℝ)`.
example: `def dist2 (a b : ℝ≥0∞) := (a + b) ^ (1 / 2)` versus `(a + b) ^ (1 / 2 : ℝ)`: both
print as `(a + b) ^ (1 / 2)`.
context (private, will not be published): checking a Wasserstein distance and a 1/2-Hölder
hypothesis in a remark's statement.

## Group nearly identical units and show their differences
kind: enhancement
what: a batch had pairs of locked statements that differ only in one setting structure (and the
grid driver argument), plus constant-dependence variants that differ only in quantifier order.
`review show` shows each in full; I diffed the elaborated statements by hand with a script.
why: the reviewer's work is in the differences. Showing a unit as "unit B = unit A with
`SettingX` replaced by `SettingY`" (or "quantifier of C moved before n, m, d") makes the review
faster and makes a missed difference less likely.
done when: `review show UNIT --diff OTHER` (or an automatic note when the reviewer has already
been shown a unit whose statement differs by a small edit) prints the term-level difference of
the two elaborated statements.
example: `thm_bound` : `∀ (S : SettingA), P S → Q S` and `thm_bound_on` :
`∀ (S : SettingB), P S → Q S`; the diff is `SettingA ↦ SettingB`.
context (private, will not be published): 25 Section 4 units, 12 pairs plus variants.

## Let a reading cover several statements' units without duplicating text
kind: enhancement
what: `lock --with` is only for definitions with identical passages. For statement units whose
passage is the same (one theorem stated in several variants), I wrote one shared reading per
paper statement and concatenated it into each unit's reading file by script.
why: the same reading locked many times is noise in the reports and makes it unclear which part
is specific to a unit.
done when: a statement unit's reading can reference a shared reading (stored once, with its
digest in each report), with a short unit-specific part added.
example: units `spec:thm_a` and `spec:thm_a_on` both pin passage `thm:a`; one shared reading
`thm:a` plus two one-line additions.
context (private, will not be published): Proposition 4.1, Theorem 4.2 and others, each with two to
four units.

## Flag a setting hypothesis that the paper does not have
kind: enhancement
what: whether a statement's setting structure (here a Brownian motion on all times instead of on
[0,T]) is narrower than the paper's was found only by reading definition bodies. The author's
clause name omitted it.
why: setting structures are shared by many statements, so one narrowing silently affects all of
them, and the author's clause name may not record it.
done when: `review show` lists, for each structure-typed binder of a locked statement, the other
locked statements of the same claim that use a different structure in that position, and the
author's account (after the verdict) has to name each such difference in the clause name or the
correction.
example: `spec:prop_bound` takes `S : FullTimeSetting`, `spec:prop_bound_on` takes
`S : HorizonSetting`; both are named "with adapted coefficients" only.
context (private, will not be published): the `_adapted` versus `_on` clauses of Section 4.

## Ledger rows can go out of date when clauses are added
kind: enhancement
what: a readings-ledger row shown at step 3 said that some statements "are not clauses of the
inventory and have no witness", while the unit under review was such a clause with a witness.
why: an out-of-date author account misleads the reviewer at step 3 and in published audits.
done when: `check` (or step 3) warns when a ledger row names declarations whose clause or witness
state differs from what the row says, or at least shows the row's `read_at` revision against the
current one when they differ.
example: a row with "theorem `foo_on` has no witness" shown beside the account "witness:
`foo_on_hypotheses`".
context (private, will not be published): README row on the Section 4 setting.
