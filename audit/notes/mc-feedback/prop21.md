## Link printed proof steps to the Lean lemmas that carry them
kind: enhancement
what: `check` reports "122 proof steps, 0 linked". A proof author maps each printed step (`step:` claims) to the lemmas that carry it by hand, in a Markdown table in a notes file; MachineChecked has no field for it.
why: a reviewer of a long proof wants to see, next to each printed step, the Lean that does it, and which printed steps were done by a different route.
done when: a proof-step claim can name declarations (e.g. `"carried_by": ["Foo.step_bound"]`, plus an optional "different route" note), and the reader shows them beside the step.
example: step `toy:thm1:young` of Theorem 1 is carried by `Toy.young_step`; step `toy:thm1:gronwall` by `Toy.recursion` with the note "one-step recursion instead of the summed Grönwall".
context (private, will not be published): the proof of Proposition 2.1 (25 printed steps) is mapped in audit/notes/prop21-proof.md by hand.

## Classify problems in a printed proof per step
kind: enhancement
what: the classification of what a formal proof makes explicit in a printed proof (typo / routine justification omitted / justified explicitly / gap / false step) lives in free-text notes; it cannot be attached to a step claim or counted.
why: the kinds are a standard output of formalising a proof; a tool could list them per step and per proof, and ask for a counterexample when "false step" is chosen.
done when: a step claim takes a `finding` with a kind from a fixed list and a short text, and `check` summarises them.
example: step `toy:lem2:k1` "K depends only on T" → finding kind "gap in a stated dependence": the argument gives K depending on T and B.
context (private, will not be published): seven items for Proposition 2.1, written in audit/notes/prop21-proof.md.

## Check that a constant does not depend on what it should not
kind: enhancement
what: a "uniform" form of a statement (constant chosen before the dimension and the space) was needed downstream; I checked by hand that every constant in the proof was a function of the allowed parameters only (the first version silently depended on the dimension through an operator norm on matrices).
why: dependence claims of constants are easy to get wrong in both the paper and the formalisation; the quantifier order of a statement is the only check, and it only appears when someone writes the uniform form.
done when: MachineChecked can show, for an existential constant in a proposition, the binders in scope at its `∃`, and flag clauses whose constant's scope differs from a sibling "dependence" clause.
example: `∃ C, ∀ d, ∀ Ω, …` versus `∀ d, ∃ C, …`: the tool says "C chosen after d in clause A, before d in clause B".
context (private, will not be published): Proposition 2.1's constant vs UniformSourceStability for Proposition 2.4.

## Statement-number warning for the second printing
kind: bug
what: `check` warns on every docstring that cites the journal number of a statement ("cites Proposition 2.7: this version of the paper has no statement numbered 2.7"), although the project's rule is to give both numbers ("Proposition 2.4 of arXiv v3, Proposition 2.7 of the journal version").
why: dozens of false warnings hide real ones.
done when: a citation qualified by another version's name ("of the journal version") is not checked against the audited version, or the project can declare the second numbering.
example: docstring "Lemma 3 of v1 (Lemma 4 of the published version)" warns about Lemma 4.
context (private, will not be published): warnings on Acceptance/Section2Stability.lean and others.
