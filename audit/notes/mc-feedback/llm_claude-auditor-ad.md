## Proof-step units with identical passages do not say which part each one covers
kind: enhancement
what: Several step units of one claim group carry byte-identical passages (same line, same hash, same context); `review read` gives no clause, label or sub-span telling the reviewer which part of the passage each unit asks about.
why: The reviewer has to guess from the unit id, and two reviewers may judge different parts under the same id; verdicts on "the same text" then disagree for no mathematical reason.
done when: `review read` for a step unit shows the sub-span (or a one-line question) that distinguishes it from sibling units with the same passage, or the queue merges units whose passages are identical.
example: Units `step:T:proof-a` and `step:T:proof-b` both show "Combining Lemma 1 and Lemma 2 gives Theorem 3."; neither says which lemma's use it is about.
context (private, will not be published): three groups in Sections 2 and 4 (two, two and three units).

## Step units with no linked Lean show only the passage, not the proof up to it
kind: enhancement
what: For several step units `context` equals `text` (the passage alone); REVIEWING.md says step 1 shows "the proof up to it and the sentence after it". The standing assumptions are also reported unavailable (#69).
why: Judging "does the step hold in its context" needs the hypotheses and the definitions the step uses; the reviewer has to find them in the LaTeX by hand.
done when: every step unit's context includes the enclosing proof up to the step and the following sentence, and the statement the proof belongs to.
example: Unit for "A direct consequence of Proposition 2 is uniqueness" shows only that sentence, not Proposition 2.
context (private, will not be published): the remark between a proposition and its corollary had context = text only.

## Step verdicts have no way to mark "holds only under an unstated assumption"
kind: enhancement
what: The step vocabulary is holds / holds with a gap / false / cannot determine. A step that is correct under a condition the paper uses but never states (and false without it, with a counterexample) fits neither "gap" (no argument is missing) nor "false" (it holds under the intended reading) cleanly.
why: Such steps are a common and important finding in an audit; folding them into "gap" rounds up, folding them into "false" overstates; the maintainer cannot filter for them.
done when: a step decision can carry a structured flag (e.g. `--depends-on "assumption text"`) that the report and the reader show, or the vocabulary gains a verdict for it.
example: "By the isometry, E|sum a_j dW_j|^2 = sum E|a_j|^2 tau" where the paper never assumes a_j adapted.
context (private, will not be published): seven steps in Sections 2-4 depend on coefficient adaptedness not stated in the standing assumption.

## Checking a printed step's counterexample is done by hand
kind: enhancement
what: To show a step false I built small explicit counterexamples (linear coefficients, zero solution, perturb one terminal value) and checked them by hand; the tool has no place to record a counterexample as structured data tied to a step (witness file only, free text).
why: A recorded counterexample (parameters, the quantities on each side) could be re-checked numerically or turned into a Lean refutation target.
done when: `review decide` on a step accepts a structured counterexample (assignments and the two sides of the failing inequality) that the report exports and the maintainer can hand to a formaliser.
example: "x_0 = 0, f = 0, xhat_N = 1: left side 2, right side 0."
context (private, will not be published): the error-bound step of the continuous-time theorem.
