## Record the class a refutation's counterexample lies in, against the paper's standing assumptions
kind: enhancement
what: A `refute` link is accepted whenever a theorem proves the negation of the proposition. Nothing asks whether the counterexample meets the paper's standing assumptions that the Lean proposition omits (a complete probability space, a right-continuous filtration, jointly measurable coefficients). A negation of a proposition wider than the paper's claim refutes only the encoding. Here the only check was by hand: a bundled "admissibility" theorem, written alongside the refutation.
why: An auditor reading "refuted as printed" assumes that the printed claim is false. That holds only if the counterexample is in the paper's class.
done when: The inventory lets a `refute` clause name an admissibility theorem, or list the standing assumptions it is checked against. `check` reports a refutation without one as "refuted in the encoding only", and the reader shows the two side by side.
example: The paper assumes "a complete filtered space with a right-continuous filtration", and `Spec.foo` quantifies over every `Filtration`. `Acc.not_foo` uses a filtration `F t = σ(coins of index < t)`, which is not right-continuous. `check` currently says "refuted as printed".
context (private, will not be published): Theorem 3.1's first refutation used a filtration that is not right-continuous; it was re-proved on N coins revealed at t_{j+1}, with error_efficient_discrete_exp_admissible_setting bundling completeness, right-continuity and joint measurability.

## Show the quantifier order a counterexample may exploit
kind: enhancement
what: Whether a counterexample may choose the space after the constant depends on where the proposition binds `∃ C` relative to `∀ Ω`. Here a finite space depending on N works for one theorem (C before Ω) but not for others (Ω before ∃ N₀). I worked this out by reading the statement.
why: An author building a counterexample, and a reviewer checking it, need to know what may depend on what. A display of "what is fixed before each existential" makes that obvious and catches counterexamples that cheat on the order.
done when: The reader shows, for each existential of a proposition, the binders before it ("C may depend on: T, L"), and does the same for the printed statement's reading.
example: `∀ T L, ∃ C, ∀ Ω P W N, ...` against `∀ Ω P, ∃ C N₀, ∀ N ≥ N₀, ...`: in the first a counterexample may choose Ω after C; in the second it may not.
context (private, will not be published): The orchestrator asked that the docstring say T and L are the only data fixed before C.
