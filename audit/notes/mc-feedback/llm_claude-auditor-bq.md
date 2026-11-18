## Flag statements that conjoin a claim from another statement
kind: enhancement
what: A locked statement can be `∃ C, Q C ∧ (∀ …, H C → P)` where `Q C` restates another claim of
the paper (here a uniform form of an earlier proposition) and `H C` refers to it. The review page
shows the statement but does not point out that a conjunct is not part of the printed claim, nor
that the premise `H` refers to a constant fixed by that conjunct.
why: A reviewer has to spot by hand that a statement claims more than its passage; a conjunct
borrowed from another claim is easy to miss and changes the verdict (broader or mismatched).
done when: `review show` lists the top-level conjuncts of a statement and, for each, the other
statements (of this or other units) whose propositions it uses, so the reviewer can check each
against the passage.
example: Passage "Theorem 4. If n ≥ N₀ (the N₀ of Lemma 3) then P(n)." Lean:
`∃ C, Lemma3Uniform C ∧ ∀ N₀, Lemma3From N₀ C → ∀ n ≥ N₀, P n`; the page should mark
`Lemma3Uniform C` as a conjunct that restates Lemma 3.
context (private, will not be published): Proposition 2.4's "as printed" clause conjoins the
uniform form of Proposition 2.1.

## Show whether a hypothesis is known to be unsatisfiable before the verdict
kind: enhancement
what: An implication clause can be proved only because its hypothesis cannot hold. The
author's account (shown after the verdict) said so; before the verdict the review page shows no
witness or vacuity information for the hypothesis.
why: Vacuity changes what a proof establishes, and the reviewer is asked to judge it; the tool
could show, before the verdict, whether a witness of the hypotheses exists in the project, or
whether a theorem in the project negates the hypothesis, without revealing the author's
reasoning.
done when: `review show` reports, for a locked statement, "witness of hypotheses: present /
absent" and any project theorem whose type is the negation of a hypothesis (by name only).
example: `theorem t : ∀ x, Foo x → Bar x` with `theorem no_foo : ∀ x, ¬ Foo x` in the project:
the page says "a theorem of the project negates hypothesis `Foo x`: no_foo".
context (private, will not be published): Proposition 2.4's literal-space clause.

## Let one passage's units share one reading file
kind: enhancement
what: Three units shared one passage (a remark) and two others shared another. Each needs its
own `lock`, so I copied one reading into several files and added a paragraph per unit.
why: Duplicated readings drift apart, and the reviewer cannot record one reading of the
passage and then a short note for each unit.
done when: `review lock` accepts a shared reading for several units of the same passage, plus
an optional note per unit, and records the same reading digest for each.
example: Units `spec:Toy.rmk_a` and `spec:Toy.rmk_b` both on Remark 1: `review lock
spec:Toy.rmk_a spec:Toy.rmk_b reading.md --note spec:Toy.rmk_b note_b.md`.
context (private, will not be published): Remark 2.2 (three units) and Remark 4.2 (two units).

## Show the passages a unit's statement mentions but its claim does not pin
kind: enhancement
what: The Remark 2.2 units state facts about the paper's examples in Section 5, whose text is not
among the unit's passages. I found and checked those sections by hand (equations, parameter
conditions, the constants of the assumption).
why: Without the passage the Lean actually encodes, a reviewer can miss that a unit is about a
different sentence of the paper than its claim's passage.
done when: `review read --context` lists, for each unit, the labelled equations and sections
referenced in the docstrings of the definitions it reveals (e.g. "(5.1)") with their passages, as
context, after the lock if they would reveal the Lean.
example: definition `toyGenerator` with docstring "the generator of (5.1)"; the page shows the
passage around equation (5.1) as context.
context (private, will not be published): lqGenerator and csGenerator for Sections 5.1 and 5.2.
