## Flag quantifier placement of constants that a passage says depend "only on" named quantities
kind: enhancement
what: When a passage says "there exists c, depending only on A and B", the review page could
highlight in step 2 every binder that the Lean places before the `∃ c` beyond A and B (and every
binder the passage names that comes after it). I had to read the binder order by hand across five
statements of one proposition to see which kept the dependence.
why: Quantifier order is the commonest silent weakening of a uniformity claim; it is easy to miss
in a long elaborated statement.
done when: `review show` lists, for each existential binder, the binders in scope before it, and
the reading template has a slot for the declared dependence of each constant.
example: "there exists K, depending only on L, such that for all x, f(x) <= K" versus a Lean
statement `∀ L x, ∃ K, f x ≤ K`.
context (private, will not be published): continuation-constant statements of a well-posedness
proposition.

## Show which hypothesis families can only be met in degenerate settings (vacuity hint)
kind: enhancement
what: A hypothesis quantified over a whole family (e.g. "a driver for every grid size") can exclude
the settings where the claim has content. The tool could ask, for each hypothesis that quantifies
over an index the claim fixes, whether the passage fixes that index, and prompt the reviewer.
why: An implication can be proved vacuously because a hypothesis is stronger than the paper's; the
witness check does not catch it when the witness is for a different clause.
done when: step 2 lists hypotheses of the form "∀ k, P k" where the claim names a single k, as
"universally quantified index the passage fixes".
example: claim "for the given n, if A(n) then B(n)" stated as `(∀ k, H k) → A n → B n`.
context (private, will not be published): a literal-space clause of a continuation proposition.

## `review status` silently omits a unit assigned to the reviewer
kind: docs
what: A unit id that `review read` accepts was absent from `review status --json`'s `open` list
with no reason given (accepted elsewhere? reported by someone else?).
why: A reviewer cannot tell whether to skip or to report it.
done when: `review status` lists queue units not open for this reviewer with the reason.
example: unit `spec:Toy.PaperSpec.thm_a` readable but not in `open`.
context (private, will not be published): one of nine assigned units.
