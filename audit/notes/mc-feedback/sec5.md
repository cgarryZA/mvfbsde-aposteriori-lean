## Derive display-equation numbers from the source and show them with each claim
kind: enhancement
what: Claims attached to labelled display equations carry only the label; an author citing them by number had to count `\begin{equation}`/`align`/`subequations` environments, `\nonumber` lines and `\numberwithin` by hand, and the inventory's titles gave numbers that disagreed with that count.
why: Docstrings and accounts must cite statements by the printed number; a wrong number misleads reviewers comparing Lean against the PDF.
done when: each equation claim records the number the source produces (handling subequations, starred environments, per-line `\nonumber`), and `check` warns when a title or docstring cites a different number for that label.
example: a section with `\begin{subequations}\label{eq:sys}` then `\begin{align}\label{eq:sol}` where the inventory title says "(3.4)" but the source produces (3.2).
context (private, will not be published): Section 5 equation numbers ((5.1)…(5.12)) counted by hand; inventory titles said (5.4) for the Cucker–Smale system, which the source numbers (5.8).

## Flag statements whose value depends on a measurability side condition through `Measure.map`
kind: enhancement
what: An identity `∫ φ d(law P X) = 𝔼[φ(X)]` holds in Lean only when `X` is a.e.-measurable (the push-forward of a non-measurable map is the zero measure). Several "estimator simplifies to …" claims needed a measurability proof of a recursively defined numerical scheme, found only when the proof failed.
why: Without the side condition, a statement that silently quantifies over non-measurable inputs can be false for an encoding reason, and a reviewer cannot tell from the statement whether the author's hypotheses (e.g. "trial functions measurable") are additions or readings.
done when: `check` warns, per proposition, on each `Measure.map`/law term whose argument is not syntactically shown measurable by a hypothesis in scope, listing the term, as it already does for division and `toReal`.
example: `def spec : Prop := ∀ X : Ω → ℝ, ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P` — warn "law of `X` with no measurability hypothesis on `X`".
context (private, will not be published): `cs_terminal`, `cs_terminal_3d`, `lq_error_estimate` in Section 5.

## Let a corrected clause be a conjunction "the true part and the negation of the false part"
kind: docs
what: For a printed claim "P and Q" where Q is false and P true, the corrected clause I wrote is "P and not Q". Nothing in the docs says whether `corrects` is meant for that shape or only for "the printed claim under an added hypothesis".
why: Reviewers and the report then read "corrected" uniformly; a negation inside a corrected clause is a different kind of result (a refutation for every instance, not one counterexample).
done when: ASSURANCE.md says how to record a claim whose corrected form strengthens the refutation (e.g. a `kind` on clauses: added-hypothesis / partial / negation), and the report shows it.
example: printed "the map f is monotone and continuous"; clauses "as printed" (refuted at one point), "corrected: continuous and nowhere monotone".
context (private, will not be published): `cs_linear_H1_H2` / `cs_linear_H2_not_H1`.

## Record a suspected-false claim that is stated but not refuted
kind: enhancement
what: For one claim (an `O(N^{-2})` approximation that a Cauchy–Schwarz estimate suggests is only `O(N^{-1})`) I stated the printed reading and could not refute it cheaply. The only place to say "suspected false, reason, what a refutation needs" is free text in the account.
why: Such claims otherwise read as "stated, proof pending", which suggests they are expected to be provable; the orchestrator needs to know to look for a counterexample instead.
done when: a clause can carry `suspect: "<reason>"`, shown by `check` and the report, cleared when an `accept` or `refute` is added.
example: clause `{"name": "as printed", "spec": "P.claim", "suspect": "difference is O(1/N) by Cauchy–Schwarz, not O(1/N^2)"}`.
context (private, will not be published): `lq_true_error` (eq:TrueError).

## Hand checks of algebraic (in)equalities in a claim should be a workflow
kind: enhancement
what: I checked by hand that the printed constants violate a condition (`α + β₁ > 0` with `β₁ = 0`, `α = c_g`, `c_g` unconstrained) and that two printed closed forms meet their terminal values. A tool step "evaluate the printed constants/closed forms at the stated parameter values and at boundary values of the unconstrained parameters" would have found the first issue directly.
why: Many example sections assert that given constants satisfy an assumption; these are cheap to test numerically and catch missing hypotheses before Lean work starts.
done when: `machinechecked` offers a command that, for a claim with numeric parameters, evaluates user-supplied Lean or Python predicates on a grid of parameter values (including those the paper leaves free) and records the counterexamples found.
example: claim "for a, b > 0 with a > b², the triple (a, 0, a - b²) satisfies Condition C"; the grid finds `c = 0` violates "first + second > 0" when the paper leaves `c` free.
context (private, will not be published): Section 5.1 (H.1) with `c_g`.
