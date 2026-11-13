## `review decide` with a problem verdict refuses without `--detail`, undocumented
kind: docs
what: `machinechecked review decide UNIT narrower comparison.md --coverage partial` is refused with "verdict 'narrower' needs --detail"; the guide's command examples only mention `--detail` for "faithful with representation choices", "broader" and "cannot determine".
why: a batch reviewer loses a round trip and may think the step is broken.
done when: REVIEWING.md / AGENTS.md list every verdict that requires `--detail`, and `decide --help` says it.
example: `review decide link:thm:toy narrower c.md` on the toy paper.
context (private, will not be published): three Section 5.1 no-pole units, all narrower.

## A check that an added hypothesis equals a stated domain condition
kind: enhancement
what: I had to show by hand (and with a numerical script) that a hypothesis written as one inequality at an endpoint is equivalent to "a printed denominator is nonzero on the whole closed interval". The review page could let the reviewer record such a requirement ("hypothesis H is equivalent to: for all t in [0,T], den(t) != 0") and ask the author for a Lean lemma proving the equivalence, shown at step 2 only as a statement to check.
why: domain-of-definition hypotheses are the common way a formula claim is made total in Lean; whether the added hypothesis is the weakest one is the key review question, and a checked equivalence answers it instead of a reviewer's algebra.
done when: a reviewer can attach a target proposition to a hypothesis row and see whether a declared Lean theorem proves it.
example: claim "f(t) = 1/(1 - c t) on [0,1]" with Lean hypothesis "c < 1"; target "forall t in [0,1], 1 - c t != 0".
context (private, will not be published): the cosh/sinh conditions of the Section 5.1 eta and etabar units.

## `review show --json` is hard to read for a terminal reviewer
kind: enhancement
what: the JSON of `show` interleaves the elaborated text with long `exact.segments` arrays and expansions; I had to write a script to extract the statement text and each used definition's doc, signature and value.
why: a terminal reviewer needs a compact view of statement plus definitions; the full JSON is tens of kilobytes per unit.
done when: `review show UNIT` (no `--json`) or a `--compact` flag prints the statement text and each definition's signature and value, without segments.
example: toy unit with two definitions printed in under 40 lines.
context (private, will not be published): three units here, about 45 KB of JSON each.

## `review show` after `submit` says "lock your reading first"
kind: bug
what: once a unit's report is submitted, `machinechecked review show UNIT` (plain text) refuses with "lock your reading first (`review lock`)", although the reading was locked and the report recorded. The message invites re-locking a unit already reported.
why: a reviewer revisiting their own finished unit gets a wrong instruction; following it could start a second, non-blind review.
done when: `show` on a reported unit either shows the Lean (it was already seen) or says the unit is reported and how to see it.
example: toy paper, `review submit link:thm:toy none.md`, then `review show link:thm:toy`.
context (private, will not be published): observed after submitting the three Section 5.1 units. I did not check whether plain `show` is compact before submitting, so the item above about the JSON may be partly met by plain `show`.
