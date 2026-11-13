## Ask a definedness obligation for every totalised operation in a claimed equality
kind: enhancement
what: A proposition whose conclusion is an equality between a quantity and an expression with
a Bochner integral or a division gets a `totalised` warning, but the tool offers no way to say
"this clause carries the definedness of the expression" and check it: the author has to write
the integrability and nonvanishing conjuncts by hand and nothing confirms that every totalised
application in the equality is covered by one.
why: A printed formula that has no value at some admissible point cannot be refuted by its
totalised encoding (Lean's junk value decides it); the honest clause is "defined and equal".
Auditors need the tool to check that the definedness conjuncts cover each totalised operation
of the equality, under the same binders.
done when: the `totalised` warning of each application inside a conclusion reads "resolved" when
a conjunct of the same conclusion states its condition (`IntervalIntegrable f μ a b` for
`∫ x in a..b, f x`, `y ≠ 0` for `x / y`), and the reader marks a clause whose refutation
contradicts such a definedness conjunct as "refuted by undefinedness".
example: `def spec : Prop := ∀ t ∈ Icc 0 1, IntervalIntegrable g volume 0 t ∧ m t = exp (∫ u in
0..t, g u)`, where `g u = 1/(u - 1/2)`: the refutation uses the first conjunct at `t = 1`.
context (private, will not be published): the mean formula of a Section 5 example whose
auxiliary function has a pole for a negative terminal cost (issue #16).

## Recognise IntervalIntegrable as the condition of an interval integral
kind: enhancement
what: The condition search for a Bochner integral looks for `Integrable f μ` or
`IntegrableOn f s ν`; an interval integral `∫ x in a..b, f x` has the natural condition
`IntervalIntegrable f volume a b`, which a statement is likely to state instead.
why: Without it, a statement that does state the definedness of its interval integral keeps an
open `totalised` warning.
done when: `IntervalIntegrable f μ a b` in a premise or conjunct establishes the condition of
`∫ x in a..b, f x ∂μ` under the same binders.
example: `∀ t, IntervalIntegrable f volume 0 t ∧ F t = ∫ x in 0..t, f x`.
context (private, will not be published): the definedness clause of the Section 5 mean formula.

## A status for a claim whose only open clause is an encoding that cannot be settled
kind: enhancement
what: When a clause is the totalised encoding of a printed formula (neither provable nor
honestly refutable) and another clause states the formula with its definedness and is refuted,
the claim reads "refuted as printed; other clauses open" forever, because the encoding clause
stays open. There is no way to mark a clause as superseded by another original clause.
why: The reader then suggests unfinished work where the audit is settled.
done when: a clause can be marked `"superseded_by": "<clause name>"` (with a reason shown in the
reader), and such a clause does not count as open.
example: clauses "as printed" (`m t = exp (∫ u in 0..t, g u)`, totalised) and "as printed, with
its definedness" (refuted); the claim reads "refuted as printed".
context (private, will not be published): the mean-of-Y claim of Section 5.1 after issue #16.
