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
