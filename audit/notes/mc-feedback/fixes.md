## Flag an existential constant quantified after the objects it bounds
kind: enhancement
what: A statement of the form `∀ data, ∀ x y, ∀ ε > 0, ∃ C > 0, A x y ≤ ε·B x y + C·D x y` with every term finite is nearly vacuous: `C` can be read off `x, y`. No check warns; a reviewer had to find it.
why: The placement of a constant is the most common way a formal statement silently loses the content of a printed lemma.
done when: `check` warns when an `∃ c : ℝ` sits under binders of the objects its conclusion is linear in (or after every universally quantified variable), naming the binders it follows.
example: `theorem bound : ∀ f g : ℕ → ℝ, ∀ n, ∃ C > 0, f n ≤ C * (g n)^2 + 1` is flagged: `C` after `f, g, n`.
context (private, will not be published): Lemma A.2's first two clauses had `∃ C` after the solutions and ε's; replaced by the uniform clause.

## A way to mark a clause "to be refuted" before the refutation exists
kind: enhancement
what: A clause has `accept` or `refute`; while neither proof exists there is no field saying which is intended, so the intent lives in the clause name.
why: An auditor reading the inventory cannot tell an expected-false printed clause from an unproved true one; reviewers judged a false printed clause as a plain one.
done when: a clause field (e.g. `"expect": "refute"`) is accepted, shown in `check` and the review view, and `check` reports the missing refutation as the open obligation.
example: clause `{"name": "printing B", "spec": "Toy.PaperSpec.thm_b", "expect": "refute"}`.
context (private, will not be published): `stab_exp_journal` renamed "(false; to be refuted)".

## Warn on lower integrals of functions not known to be measurable
kind: enhancement
what: A statement bounding a quantity by `∫⁻ ‖F ω‖ₑ² ∂P` where `F` involves a hypothesis-free function (no measurability premise) can be made true or false by a non-measurable `F`. Found only by a reviewer's counterexample.
why: `lintegral` totalises non-measurable integrands as the inner integral; a printed expectation presupposes a random variable.
done when: the totalised-operation probe lists `lintegral` applications whose integrand's measurability is neither a premise nor derivable from the types, as it does for Bochner integrals and `Integrable`.
example: `∀ (h : Ω → ℝ), ∫⁻ ω, ‖h ω‖ₑ ∂P ≤ 1 → …` is flagged: no `Measurable h`.
context (private, will not be published): Proposition 2.1's second generator lacked `IsMeasurable`.

## Re-review list after a statement change
kind: enhancement
what: After editing several specs, I listed by hand which declarations changed and so need re-review, including promoted ones whose statement I changed.
why: A changed statement silently invalidates a promoted marker; the author must report which.
done when: `check` (or `review status --changed-since REV`) lists the specs whose unfolded statement differs from the one their marker was made for.
example: `Toy.PaperSpec.thm_a` reviewed at rev X, changed at rev Y: listed as "review stale".
context (private, will not be published): the uniform clause of Lemma A.2 was promoted and changed here.
