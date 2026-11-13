# MachineChecked feedback: smallclaims

## Report which hypotheses of a proposition an accepted proof never uses
kind: enhancement
what: When an acceptance theorem proves a proposition, nothing reports that some of its hypotheses
  are not used by the proof. Finding this took reading the proof by hand.
why: An unused printed hypothesis is a finding about the paper (the claim holds more generally,
  or the hypothesis was meant for something else) and a reviewer should see it next to the
  statement; it also flags a statement whose hypotheses were mistranscribed.
done when: `machinechecked check` (or `inspect`) lists, per accepted clause, the binders of the
  proposition that the proof term does not depend on (e.g. via `intro`-ed but unused variables
  in the elaborated term), marked as advisory.
example: `def foo : Prop := ∀ x : ℕ, Even x → x ≥ 0 → x + 0 = x` proved by `fun x _ _ => rfl`:
  report "hypotheses `Even x`, `x ≥ 0` unused by the proof".
context (private, will not be published): Remark 2.1's "PRP implies M = 0" needs neither the
  filtration hypothesis nor the independence of the initial σ-algebra; the scalar Bernoulli
  example needs neither independence hypothesis.

## Existential claims: show that the extra conjuncts strengthen, not weaken
kind: enhancement
what: For an existence-of-counterexample claim ("in general X fails"), the author adds conjuncts
  (completeness, usual conditions, adaptedness) to put the instance in the paper's class. The
  tool cannot tell that in an existential such conjuncts make the claim stronger, and does not
  distinguish an existential clause from a universal one when warning about added hypotheses.
why: Reviewers judge "broader/narrower" for added conditions; under `∃` the direction flips and
  is easy to get wrong.
done when: the clause view marks the polarity of each conjunct (under ∃ vs under ∀) and the
  review form asks the reviewer about the polarity explicitly.
example: `∃ s : Space, Complete s ∧ ¬ Solvable s` vs `∀ s : Space, Complete s → Solvable s`.
context (private, will not be published): `intro_no_triple_solution` adds completeness, right
  continuity, adaptedness and joint measurability as conjuncts.

## Long `check` runs block an agent's shell; offer a scoped check
kind: enhancement
what: `machinechecked check` on a large project takes more than ten minutes even when only three
  claims changed.
why: Agents run it last and alone; a check scoped to the changed claims (reusing stored Lean
  results for the rest) would let an author verify their clauses as they go.
done when: `machinechecked check --claims ID,...` (or `--changed`) assesses only those claims
  and reports their status words, without rebuilding unrelated probes.
example: `machinechecked check --claims TOY:thm1` prints only TOY:thm1's status.
context (private, will not be published): the full check of this project after three new
  accept fields.
