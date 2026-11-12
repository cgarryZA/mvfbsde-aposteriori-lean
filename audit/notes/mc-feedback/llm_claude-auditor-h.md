## Passage text keeps LaTeX `%` comments after joining lines, hiding printed terms
kind: bug
what: `review read` returns a statement's passage with source lines joined into one string, but
keeps `%` comment markers whose comment originally ended at the line break. Read as LaTeX, the
joined text comments out everything after the `%`, including terms that are printed. In one
display, a commented-out line break `% \\` followed on the next lines by a printed term came out
as `... % \\ %& \quad + <printed term> ... \end{align*} where ...`.
why: a reviewer reading the passage (or a model parsing it) can conclude that a printed term,
or the rest of the statement, is commented out, and judge a faithful Lean statement wrong, or
the reverse.
done when: comments are stripped up to the end of their source line before lines are joined
(or line breaks are kept), and a test with a display that contains a commented line break
followed by printed terms passes.
example: source lines `a + b` / `% \\` / `+ c` read as `a + b % \\ + c` (c looks commented
out); expected `a + b + c`.
context (private, will not be published): Lemma A.2's display; the sigma term and the C term
seemed commented out in the passage text, so I had to check the .tex file.

## `show` should print the type of numeric literals in exponents
kind: enhancement
what: elaborated statement and definition text prints `x ^ (1 / 2)` without saying whether the
exponent is a natural number (where 1/2 = 0, so x ^ 0 = 1) or a real (rpow). Only the
`lean_source` text, buried in the JSON, shows `(1 / 2 : ℝ)`.
why: an exponent truncated to ℕ makes a definition silently trivial (a Wasserstein-type
distance would be constantly 1). A reviewer cannot tell the two apart from the printed text.
done when: `review show` marks the exponent's type when it is not obvious (e.g. `^ (1/2 : ℝ)`),
or flags literal divisions in ℕ/ℤ exponents as a check.
example: `def dist2 (a : ℝ≥0∞) := a ^ (1 / 2)` with the exponent elaborated in ℕ: show
`a ^ (1 / 2 : ℕ)` and warn "exponent evaluates to 0".
context (private, will not be published): wasserstein2's definition; I had to grep the JSON's
lean_source field.

## Detect near-vacuous existentials: a constant chosen after the data it should be uniform over
kind: enhancement
what: a statement of the form `∀ data, hyps → ∀ ε > 0, ∃ C, LHS ≤ RHS + C * S` (C chosen last)
is nearly trivial when S ≥ 0 and LHS is finite. MachineChecked's "witness" obligation checks
only that the hypotheses can be met, not that the conclusion has content. I found this by hand.
why: such a clause passes every current check and can be proved cheaply, yet it does not express
"C depends only on ...". This is a common way for a formal estimate to say nothing.
done when: the review page or `check` flags an existential binder that comes after binders the
claim says it may not depend on (from the claim's "depending only on" text, or an annotation),
and/or flags `∃ C` placed last before an inequality whose C-term multiplies a nonnegative
quantity.
example: "Lemma 1: there is C depending only on L such that for all f with Lipschitz constant L
and all x, |f x| ≤ |f 0| + C |x|", formalised as `∀ L f x, Lip L f → ∃ C, |f x| ≤ |f 0| + C*|x|`:
flag "C is chosen after f and x".
context (private, will not be published): two clauses of Lemma A.2 put ∃ C after the solutions
and the epsilons.

## `show` prints Measurable / StronglyMeasurable without the sigma-algebra argument
kind: bug
what: the elaborated text of structure fields prints `Measurable fun p => ...` and
`StronglyMeasurable (U i)` and drops the explicit sigma-algebra (`Measurable[(F t).prod _]`,
`StronglyMeasurable[F t_i]`). Two structures, one with ambient measurability and one with
adaptedness, print identically.
why: adaptedness versus plain measurability is exactly what a reviewer must check. Here the
reviewer must open the source file, which the protocol otherwise discourages.
done when: `show` prints the sigma-algebra whenever it is not the instance (e.g.
`Measurable[m] f`), or shows the field's source text next to the elaborated one.
example: `structure A where h : Measurable[m] f` and `structure B where h : Measurable f` both
print `h : Measurable f`; expected `Measurable[m] f` for A.
context (private, will not be published): Generator.IsMeasurable vs Generator.IsAdapted and
IsGridMartingale.adapted; I read the source of those declarations after locking.

## `decide` refuses several verdicts without --detail, and the brief only knew about one
kind: docs
what: `decide` with `mismatched` or `narrower` (and `broader`) is refused without `--detail`,
which the docs state only for "faithful with representation choices" ("Cannot determine" also
needs --would-decide).
why: batch reviewers lose a round trip per verdict.
done when: REVIEWING.md / AGENTS.md list for each verdict which flags `decide` requires.
example: `review decide u narrower c.md` -> "verdict 'narrower' needs --detail"; docs should say so.
context (private, will not be published): three refusals while recording Lemma A.2 verdicts.

## Structure definitions have no `lean_source` in `show --json`
kind: enhancement
what: for `def` units `show --json` includes `lean_source.text`, but for structures
(inductive kind) it gives only the elaborated field types, so the source (with explicit
sigma-algebras, type ascriptions) is not available inside the protocol.
why: forces reading the repository's Lean files directly, which a blind protocol should not
need.
done when: structures carry `lean_source` like defs.
example: `structure S where x : Measurable[m] f` -> `show --json` has `lean_source.text`.
context (private, will not be published): AssumptionH1, InSN, Generator.IsAdapted, etc.
