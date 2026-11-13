## A command to set a clause's `refute` or `accept` field
kind: enhancement
what: Adding a `refute` link to a clause of the inventory meant editing a large JSON file whose
other fields must not change. I wrote a throw-away script that loads the file, inserts the field
after `spec` in the one clause with a given `spec`, and writes it back with the same indentation,
then checked by hand that the diff was one line.
why: Hand edits of the inventory risk touching pinned passages and digests, and every author does
this several times per session. A command that edits only the clause fields, refuses an unknown
`spec` or an ambiguous match, and keeps the formatting would make the edit safe and reviewable.
done when: `machinechecked clause set <claim-id> <clause-name> --refute <decl>` (and `--accept`,
`--witness`) edits only that clause and leaves the rest of the file byte for byte unchanged.
example: `machinechecked clause set Toy:thm:main "as printed" --refute Toy.Acceptance.main_false`
adds `"refute": "Toy.Acceptance.main_false"` to that clause and nothing else.
context (private, will not be published): linking eight refutations of printed clauses.

## Link an admissibility ("setting") theorem to a refutation
kind: enhancement
what: A refutation is only as good as the class of its instance (complete space, augmented
filtration, jointly measurable coefficients, the assumptions of the theorem, a genuine solution).
I proved one theorem per counterexample collecting these facts, and could only name it in the
account; the inventory has no field for it and the reader does not show it beside the refutation.
why: A reviewer of a `refute` clause has to check that the instance is in the paper's class, not
only that the negation is proved. Showing the admissibility theorem, its statement and its axioms
next to the refutation would put that check in one place.
done when: a clause may carry `"setting": "<decl>"`; `machinechecked check` verifies the
declaration exists and reports its axioms, and the reader shows its statement under the
refutation.
example: clause `{"name": "as printed", "spec": "Toy.Spec.bound", "refute":
"Toy.Acceptance.bound_false", "setting": "Toy.Acceptance.bound_false_setting"}`.
context (private, will not be published): `section4_printed_setting` for six refutations.

## A fast check of the axioms and types of new acceptance declarations
kind: enhancement
what: The full `machinechecked check` takes about fifteen minutes. While working I checked the
axioms of each new refutation with a scratch Lean file of `#print axioms` lines, and checked by eye
that each refutation's type is exactly the negation of its proposition.
why: An author adds declarations one at a time and wants immediate confirmation that a new
`refute` or `accept` declaration has the right type and only the allowed axioms, without the whole
assessment.
done when: `machinechecked check --only <claim-id>...` (or a separate quick command) builds what
those claims need, verifies each linked declaration's type against its `spec` (or its negation)
and its axioms, and reports in a minute or two.
example: `machinechecked check --only Toy:thm:main` prints `refute Toy.Acceptance.main_false:
type ¬ Toy.Spec.main ✓, axioms propext Classical.choice Quot.sound ✓`.
context (private, will not be published): eight new refutations in one session.

## Reuse of a counterexample across claims: show which other clauses an instance meets
kind: enhancement
what: One instance (a space, a generator, a solution) refuted several printed clauses that share
hypotheses. I found by reading the propositions which other clauses the instance's hypotheses
covered and which they did not (for one clause the conclusion needed a component the instance's
terminal function does not see, so a second instance was needed).
why: When a family of printed statements share one omitted hypothesis, an auditor wants to see,
for each refutation instance, which other clauses' hypotheses it satisfies, so as to try it on
them and to report the omission once with all the clauses it breaks.
done when: the reader groups clauses whose refutations share a setting theorem, and lists the
clauses whose hypotheses the setting theorem's conclusions match syntactically.
example: `Toy.Acceptance.inst_setting` proves the hypotheses of `Toy.Spec.boundA` and
`Toy.Spec.boundB`; the reader shows both refutations under one instance.
context (private, will not be published): Theorem 4.2, Corollary 4.3 and Remark 4.3 on one
instance; Remark 4.3's loss bound needed a second one.
