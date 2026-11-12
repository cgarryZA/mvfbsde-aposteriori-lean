## `review promote` run twice on the same report writes every marker again
kind: bug
what: Running `machinechecked review promote --yes REPORT.json` a second time on a report it
has already promoted writes a second `Review by` line and marker for each unit, so the review
file holds two identical markers per definition.
why: Promotion is the one step that writes review markers; a maintainer who reruns it (to see
which units were refused, say) silently duplicates the record.
done when: promoting a report that is already promoted writes nothing and says so per unit.
example: promote `reviews/alice.json` covering `def:Toy.foo`; promote it again;
`definitions.md` now has two `def-review: Toy.foo …` markers.
context (private, will not be published): definition reviews of the Generator module.

## A correcting clause can never be promoted: its honest verdict is "narrower"
kind: enhancement
what: A clause with `"corrects": "as printed"` adds a hypothesis the paper does not print (that
is what a correction is). Reviewed against the printed passage its honest verdict is
`narrower`, and `review promote` refuses `narrower` ("not one that is recorded as a review"), so
no correction can ever count as reviewed, however faithful it is to the correction it claims.
why: Every audit of a paper with a false or incomplete printed statement needs reviewed
corrections; today they stay "review pending" forever, or a reviewer must soften the verdict.
done when: a reviewer can record, for a correcting clause, that it is the printed claim plus
exactly the named correction (e.g. a verdict "faithful to the correction"), and promotion
accepts it while the reader still shows it as a correction, not as the printed claim.
example: claim "Theorem 2" prints `∀ x, P x → Q x`; clause "as printed" states it; clause
"with x > 0" (corrects "as printed") states `∀ x, 0 < x → P x → Q x`. Its review is
"narrower" and promotion refuses it.
context (private, will not be published): twelve adaptedness clauses of Sections 2-3.

## Promotion refuses a definition review as "not blind" without telling the reviewer beforehand
kind: enhancement
what: A reviewer given a definition unit and a statement unit that uses it, who runs `show` on
the statement first, has seen the definition's Lean; promotion of the definition's review is
then refused as not blind. Nothing warned the reviewer when they locked or decided the
definition.
why: The work of a whole review is lost at promotion time, after the reviewer has gone.
done when: `review status` orders a definition before the statements that use it (or `show`
of a statement warns which definitions it reveals), and `lock` of a revealed unit says so
immediately.
example: reviewer runs `show spec:Toy.thm` (which unfolds `Toy.norm`), then reviews
`def:Toy.norm`; `promote` refuses `Toy.norm` as not blind.
context (private, will not be published): specNorm and StabAprioriEstimate.
