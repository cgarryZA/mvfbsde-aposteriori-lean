## Review output of `show --json` needs a plain-text rendering
kind: enhancement
what: `review show UNIT --json` gives each type as a deeply nested `math` tree plus `segments`; the
readable `text` field is buried several levels down (fields under `structure.fields[].type.text`,
values under `value.text`). A reviewer had to write a small script to print declaration, docstring,
signature, value and fields of the unit and of every definition it uses.
why: every reviewer of a definition unit needs exactly this flat view; writing a script per session
costs time and risks missing a definition.
done when: `review show UNIT` (without --json) or a `--format text` option prints, for the unit and each
used definition, name, kind, docstring, signature, value or fields as text.
example: for a unit `def:Toy.IsBounded` with fields `lo : ∀ x, 0 ≤ f x`, the text view prints
`field lo : ∀ x, 0 ≤ f x` directly.
context (private, will not be published): reviewing nine definition units of a stochastic-analysis
formalisation; the show JSON of one predicate was several thousand lines.

## Definition reviews: show which statements use the definition with which arguments
kind: enhancement
what: for a predicate parameterised by a constant (e.g. `P ... C`), whether it is faithful depends on
how statements quantify the parameter (`∃ C, ∀ x, P x C` vs `∀ x, ∃ C, P x C`). The definition unit's
`show` lists definitions it uses, not the statements that use it or the binder order around it.
why: a reviewer judging a "uniform" predicate must know whether a statement puts `∃ C` outside, to say
whether the uniformity over-claims; today this has to be inferred from the docstring.
done when: `review show` of a definition unit lists, after the lock, the statements that apply it and
the quantifier prefix enclosing each application (without revealing other reviewers' verdicts).
example: `def:Toy.BoundWith (C : ℝ) := ∀ n, a n ≤ C`; used by `Toy.Spec.bounded : ∃ C, BoundWith C`.
context (private, will not be published): a stability predicate with the constant as a parameter,
used by two propositions.

## Definition units: check a "bridge" between a literal and a working definition
kind: enhancement
what: the project has a literal predicate (continuous-time, as printed) and a working one (grid
version) used in the statements; whether the statements imply the printed claims depends on an
implication literal -> working, which the reviewer had to argue by hand.
why: the verdict "broader" rests on that instantiation; MachineChecked could record it as a
`checked_bridge` lemma and show whether one exists for a pair of definitions.
done when: the review page of a definition unit shows Lean lemmas of the form `Literal x -> Working (f x)`
linking it to a sibling definition, and lets the reviewer cite them as the basis of a broader verdict.
example: `Toy.ContMartingale M -> Toy.GridMartingale (gridValues M)`.
context (private, will not be published): LiteralInSN vs InSN, IsContinuousDriver vs the grid driver.
