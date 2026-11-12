## Passage text keeps LaTeX comments inline, so later text reads as commented out
kind: bug
what: `review read` joins a passage's source lines into one line but keeps `%` comment lines
  from inside a display. The text that follows a `%` on the joined line then looks commented out,
  although in the source it is on its own (uncommented) line and is part of the printed
  statement.
why: a reviewer reading only the passage may conclude that a term is not part of the claim and
  lock a wrong reading; it can also hide a term from a comparison.
done when: comment lines (from `%` to end of line) are removed before lines are joined, or the
  passage keeps line breaks; a test with a display containing a commented line followed by an
  active line shows the active line and not the comment.
example: source lines "a + b \\" / "% + old term" / "+ c" are shown as "a + b \\ % + old term + c";
  expected "a + b \\ + c".
context (private, will not be published): Lemma A.2's sigma term appeared after "% \\ %& \quad".

## `review show` text truncates the conclusion with ellipses in the "exact" block
kind: bug
what: the `exact:` block of `review show` (and `statement.text`/`exact.segments` in `--json`)
  prints long sub-terms as `⋯`, so the exact statement is not complete; the full term appears
  only in the "concluded" row of the object list. In `--json` the full conclusion is not easy to
  find at all (I had to switch to the text output).
why: the review protocol says to compare the complete exact statement; a truncated one invites
  missing a term (e.g. a misplaced parenthesis is invisible under `⋯`).
done when: the exact statement is printed in full in text and JSON (or the JSON has a field with
  the untruncated pretty-printed statement), with no `⋯`.
example: a conclusion `f x ≤ C * (g x + ∑ i, (h i + k i))` shows as `f x ≤ C * (g ⋯ + ∑ i, (⋯ + ⋯))`.
context (private, will not be published): Proposition 2.1 drift term check.

## Comparing two printings of one statement (arXiv vs journal) needs the second printing in the tool
kind: enhancement
what: a clause meant to state a second printing (a journal version) of a claim is shown beside the
  first printing's passage only. I had to render the journal PDF page myself to see the printed
  parenthesis (text extraction lost it).
why: a reviewer cannot check a "journal printing" clause against the passage the tool shows;
  the check is done by hand outside the tool and is not recorded.
done when: a claim can carry an extra source (another revision/PDF region) per clause, and
  `review read` shows that region (as an image crop where text extraction is unreliable) for the
  clause that names it.
example: clause "published version" of Theorem 4 shows the published PDF's display, next to the
  preprint's LaTeX.
context (private, will not be published): stab_exp_journal; journal Prop. 2.4.

## Flag quantifier-order differences between a clause and its sibling clauses / an "order" checklist item
kind: enhancement
what: whether an object (here the driving noise on each grid) is quantified before or after an
  existential constant decided several verdicts; I found it by reading the binder list by hand.
why: "constant chosen before X" vs "after X" is a frequent silent strengthening or weakening.
done when: `show` lists, for each existential, the universally quantified objects it precedes
  and follows (a dependency line such as "C may depend on: n, m, G; not on: N, W, u"), so the
  reviewer compares it with the paper's "depending only on" sentence.
example: `∃ C, ∀ N, ∀ W, P N W C` shows "C may not depend on N, W".
context (private, will not be published): Prop. 2.1, Cor. 2.2, Sec. 3 equivalence, Lemma A.2.

## Witness coverage is not summarised against the hypothesis parameters
kind: enhancement
what: hypothesis witnesses cover particular parameter values (here d = 1, N = 1 only), while
  the clause quantifies over all d; I compared by hand.
why: a witness for one instance does not show the hypotheses are satisfiable in the regime the
  claim is about (e.g. d >= 2 for a clause expected to be false there).
done when: `show` lists which universally quantified parameters the witness fixes, and to what.
example: clause `∀ d ≥ 1, H d → Q d` with witness `H 1` is shown as "witness fixes d := 1".
context (private, will not be published): rmk21_bernoulli_prp.

## Hand check that a refuted clause is not a straw man should be a workflow
kind: enhancement
what: for a clause to be refuted, I checked by hand (a) that the Lean is the weakest reasonable
  reading of the printed sentence and (b) that the strengthenings it carries (here uniformity of
  constants) are not what a refutation could exploit, and wrote the condition a valid
  refutation must meet.
why: a refutation of a stronger-than-printed clause refutes a straw man; the tool could record,
  with the clause, the "valid refutation must not use ..." conditions and check them when the
  refutation is linked (e.g. require the counterexample to fix the objects the paper fixes).
done when: a review of a to-be-refuted clause can record such conditions, and `check` shows
  them beside the refutation for the maintainer.
example: clause `∃ C, ∀ W, P W C` to be refuted; condition: "the counterexample fixes W before C".
context (private, will not be published): stab_exp_journal.
