## Review page: show the solution-space relation for existence-and-uniqueness statements
kind: enhancement
what: When a formal statement replaces a continuous-time condition by grid-time conditions, the
review page explains the direction (assumed: stronger; concluded: weaker), but for a statement
that asserts existence and uniqueness, or an implication between two such assertions, the
condition sits on both sides and the reviewer has to work out by hand that neither direction
holds. A hint keyed on the shape (exists-unique, or hypothesis and conclusion of the same shape)
would save that work.
why: Reviewers of discretised results meet this repeatedly; classifying it wrongly as broader or
as a representation choice rounds a status up.
done when: the "grid in place of continuous time" difficult case covers exists-unique and
"P implies P'" shapes with a worked example.
example: Paper: "the scheme has a unique solution in S, where M in S is a martingale on [0,1]".
Lean: "exists unique u with M a martingale at grid times". Neither implies the other.
context (private, will not be published): Theorem 2.5 and Proposition 2.4 units with the grid
solution space.

## Review: per-reviewer reading reuse across units that share passages
kind: enhancement
what: Four units read the same passage (one proposition) under different clause names; the reader
must write and lock four readings. There is no way to lock one reading for several units with a
per-unit addendum.
why: Duplicated text; risk of the readings drifting apart.
done when: `review lock` accepts a shared reading file plus a short per-unit note, recorded as one
reading referenced by several units.
example: Units spec:Toy.thm_a, spec:Toy.thm_a_weak, spec:Toy.thm_a_uniform all quote Theorem 3.
context (private, will not be published): moc_bwd_imp variants.

## Review page: name the clause a unit corrects and its reason before the verdict
kind: enhancement
what: `review read` does not say that a unit is one of several clauses of the same claim (e.g.
"with an added hypothesis", "constant uniform"), so the reviewer guesses the intended variant from
the declaration name. Showing the clause's own title (not the author's account) at the read step
would let the reading address the right question without revealing interpretations.
why: Readings written blind to the clause's purpose are less sharp; the declaration name leaks the
same information less precisely.
done when: `review read --json` gives the clause title for a spec unit; a test checks it is shown
before lock and that the correction's reason stays hidden until after the verdict.
example: Clause "constant independent of the dimension" of Theorem 2.
context (private, will not be published): units with suffixes _dependence, _inherited, _uniform.

## Hand check: a printed claim false under its literal definitions
kind: enhancement
what: I checked by hand (a counterexample in prose) that the literal reading of an existence
theorem fails for filtrations finer than the grid. MachineChecked has no place in a review report
to attach such a counterexample against a reading so that the maintainer sees it beside the
refutation clauses the author already has.
why: Counterexamples found during review are evidence; in the comparison text they are easy to
miss.
done when: `review decide` accepts `--counterexample FILE` naming the reading it refutes, and the
report shows it next to any refutation clause of the same claim.
example: "Theorem 4 read with Definition 1 as printed fails: take X = ..., then no solution exists."
context (private, will not be published): Theorem 2.5 literal solution space.
