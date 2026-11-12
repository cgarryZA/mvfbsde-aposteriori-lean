## Witness obligation is not raised for hypotheses under an existential
kind: bug
what: `check` raises a `witness` obligation for a proposition `∀ x, h x → ∃ C, P x C`, but not
for one of the form `∀ a, ∃ C, 0 < C ∧ ∀ x, h x → P x C` (constants chosen before the data, the
"uniform" form of a statement with a dependence claim). The hypotheses `h x` under the
existential are as much in need of a witness, and the uniform form is vacuously true when they
cannot be met (take any `C`).
why: Statements that record what a constant depends on are routinely written in this shape; a
silent pass on their witness hides the most dangerous kind of vacuity.
done when: the probe descends through `∃ c, … ∧ ∀ …` (and `∃ c, ∀ …`) when it collects
hypotheses, and raises the witness obligation for the inner hypotheses.
example: `def thm_uniform : Prop := ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, Bounded f k →
  ∀ n, |f n| ≤ C` has no witness and no obligation; `def thm : Prop := ∀ k f, Bounded f k →
  ∃ C, ∀ n, |f n| ≤ C` gets one.
context (private, will not be published): the two "dependence of the constants" clauses of an
appendix lemma got no witness obligation; the two clauses with the constant after the data did.

## Flag existential constants that can absorb the whole conclusion
kind: enhancement
what: A proposition `∀ data, ∃ C, LHS ≤ R + C * S` with `LHS`, `S` finite under the hypotheses
is true by taking `C = LHS / S` whenever `S > 0`, so it says something only on `S = 0`. The tool
could warn when an existential constant is quantified after every datum and enters the
conclusion monotonically (as a factor of a nonnegative term on the larger side).
why: Such clauses look like faithful statements of an a priori estimate but are nearly empty;
the content lies in the uniform order. A reviewer or author should be told to state (or look
for) the uniform clause.
done when: `check` warns (code e.g. `absorbing-constant`) on such propositions, naming the
constant and the term it multiplies, and the warning is dismissible with a reason.
example: `def est : Prop := ∀ u v : ℕ → ℝ, ∃ C : ℝ, |u 0 - v 0| ≤ 1 + C * |u 1 - v 1|`.
context (private, will not be published): Lemma-style estimate whose constant is asserted after
the data in the "as printed" clause; I documented the weakness in the account by hand.

## Show a printed display beside the Lean term it is transcribed into, term by term
kind: enhancement
what: A long displayed inequality (a dozen terms with coefficients) was transcribed into one Lean
definition; I compared the two term by term by hand. A view that lists the summands of each
side of the printed display (from the TeX) beside the summands of each side of the Lean `≤`, so
that author and reviewer can tick them off, would make the check mechanical.
why: Dropped or misplaced terms (a missing factor, a coefficient on the wrong summand, a
parenthesis) are the commonest transcription errors in estimates, and a reviewer reading a
100-line definition misses them.
done when: `review show` (or a `compare` mode) prints, for a proposition or definition whose body
is an inequality, the top-level summands of each side next to those of the claim's display.
example: printed `a|x|² + b|y|² ≤ c|x|² + (1/(4ε))|z|²`; Lean `a * X + b * Y ≤ c * X + 1/(4ε) * Z`;
the view pairs `a|x|²` with `a * X`, and so on, and marks an unpaired summand.
context (private, will not be published): the inequality of an appendix lemma, about twelve terms
on the right side.
