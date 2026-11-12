## `review show` elides subterms with `⋯` in the statement text
kind: bug
what: The `statement.text` (and the concatenated `exact` segments) of a long statement print
parts of the conclusion as `⋯`. The full conclusion only appears in some nested `text` field
of the readable tree, which a reviewer must dig out with a script.
why: The step-2 comparison is about exactly those subterms (e.g. which term a scalar
multiplies). A reviewer reading the default text sees `⋯ + ⋯` and could decide without them.
done when: `review show --json` gives the complete elaborated statement with no `⋯` (pp
options for depth and width off), and the plain output does too, or marks clearly where the
full text is.
example: A theorem `foo : ∀ x, P x → a x ≤ c * (u x + v x + ∑ i, w i x)` is shown as
`a x ≤ c * (⋯ + ⋯ + ∑ i, ⋯)`.
context (private, will not be published): the drift term of a stability estimate, whose
parenthesis is the whole point of two clauses, was elided.

## Warn when a lower integral or Bochner integral is applied to a function with no measurability hypothesis
kind: enhancement
what: A statement can quantify over a function (here a second coefficient) without any
measurability hypothesis and then put it inside `∫⁻` or `∫`. Lean totalises: `∫⁻` of a
non-measurable function is a lower integral, `∫` of a non-integrable one is 0. Nothing in the
review page signals it; I found it by hand and built a counterexample on paper.
why: Such a statement is silently stronger than the paper (whose expectation presupposes
measurability) and may be false; or, if in a hypothesis, weaker. Either way it is the
classic totalisation trap the review checklist names, but the tool could detect the pattern.
done when: `review show` / `compare` lists, for each `∫⁻`/`∫`/`condExp` in the statement, the
universally quantified functions occurring in its integrand that no hypothesis makes
(AE-)measurable, and the checklist shows this as an item.
example: `theorem bar (f : Ω → ℝ) (hf : MemLp (fun ω => f 0) 2 P) : ∫⁻ ω, ‖g ω - f ω‖ₑ ^ 2 ∂P ≤ C`
with no `Measurable f`: flag "f occurs under ∫⁻ with no measurability hypothesis".
context (private, will not be published): the second generator of a stability estimate.

## "broader" is grouped with the matching verdicts even when the broadening is likely false
kind: enhancement
what: The export puts `broader` in `group: matches`. A broader statement whose extra
generality is false (or suspected false) cannot be proved, and a refutation of it may be a
straw man; there is no way to say so other than prose in the detail.
why: A maintainer scanning groups will read the unit as a match; an acceptance theorem will
never come, or a refutation will be counted against the paper unfairly.
done when: `decide` takes a flag (e.g. `--suspect-false` with a counterexample file) for
broader verdicts, the report shows it, and the group is not "matches" when it is set.
example: Paper: "for every measurable f, E[f] <= 1". Lean: "for every f, ∫⁻ f <= 1" with
lower integrals: broader, and the reviewer suspects it false.
context (private, will not be published): Proposition 2.1 clause with an unmeasurable second
generator.

## Compare a statement with a second printing (journal PDF) inside the review
kind: enhancement
what: One clause is "the journal's printing" of a statement, but `review read` gives only the
arXiv passage. I extracted the journal page with pdftotext (which loses parentheses in
displays) and had to render it as an image to read the decisive parenthesis.
why: Clauses tied to another printing cannot be reviewed against their own text from the
tool; a reviewer may compare against the wrong version.
done when: a clause can name its source printing and `review read` shows that printing's
passage (with a page image for PDF displays where text extraction is unreliable).
example: Clause "printing B" of Lemma 3: `read` shows printing A's text "a(b + c" and not
printing B's "a(b + c)".
context (private, will not be published): Proposition 2.1 vs journal Proposition 2.4.

## Inconsistent `--json` support and silent rename of the export path
kind: cleanup
what: `review decide` rejects `--json` (usage error) while read/show/author accept it; and
`review export --out DIR/llm:NAME.json` wrote `DIR/llm_NAME.json` without saying the name was
changed (the message printed the changed path only).
why: Scripts that drive the protocol need uniform flags; a silently renamed output path breaks
the caller's next step.
done when: every review subcommand accepts `--json` (structured success/refusal), and export
either writes the requested path or says explicitly that it sanitised it.
example: `machinechecked review decide link:thm:x faithful c.md --json` -> usage error.
context (private, will not be published): seven units submitted in a batch.
