## Show whether a refutation's witness meets the paper's standing assumptions
kind: enhancement
what: When a locked statement drops a standing assumption of the paper (for instance a
completeness or regularity condition stated once in a notation paragraph), the review page does
not show whether the refutation's witness satisfies it. The reviewer must judge "refutation not
valid" provisionally, because only the spec, not the witness's properties, is shown.
why: A refutation of a statement wider than the paper's refutes only the encoding; the reviewer
needs the witness's properties to decide whether the refutation reaches the printed claim.
done when: after the verdict (or on request), `review author` lists the Lean statements that
certify the witness's setting, and the review page flags standing assumptions of the paper that
neither the statement nor the witness states.
example: Paper: "Throughout, the filtration is right-continuous. Theorem 2: every X is Y." Lean
spec quantifies over every filtration; refutation `thm2_false` uses a filtration that is not
right-continuous. The page should show that `thm2_false`'s witness lacks the standing assumption.
context (private, will not be published): Section 2 literal clauses of the formalisation under
review; the account named witnesses but not their filtration properties.

## Flag quantifier positions where a "smaller space" reading is stronger, not weaker
kind: enhancement
what: An author's reading note argued a narrower solution space is the weakest reading because
it sits in universally quantified positions; for an existence-and-uniqueness theorem the same
space also sits in an existential position. Checking this was manual.
why: The polarity of each occurrence of a defined set decides whether narrowing it weakens or
strengthens a statement; reviewers judging "weakest reading" for refutations need it.
done when: `review show` marks, for each definition used by a statement, the polarity
(positive/negative) of each of its occurrences.
example: `theorem t : (∃ x, InS x ∧ P x) ∧ ∀ x y, InS x → InS y → x = y` -- `InS` occurs
positively and negatively; shrinking `InS` weakens the second conjunct and strengthens the first.
context (private, will not be published): Theorem 2.5's literal clause.

## Show the journal/printed-variant difference beside the passage
kind: enhancement
what: The review passage is one printing (arXiv LaTeX); the other printing's typesetting of the
same display (where a parenthesis closes) had to be checked by rendering a page of the other PDF
by hand.
why: Clauses that state each printing need both printings in view to be judged.
done when: a claim with clauses for several printings shows each printing's text (or an image
crop) of the differing display at the read step.
example: Version 1 prints `|a(b - c + d|^2` with an unclosed parenthesis; version 2 prints
`|a(b - c + d)|^2`. The read step should show both.
context (private, will not be published): Proposition 2.1 drift term.
