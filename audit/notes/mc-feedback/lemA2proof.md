## Report the hypotheses of a proved proposition that its proof does not use
kind: enhancement
what: After an acceptance theorem is proved, nothing tells the author or the reviewer which
hypotheses of the proposition the proof never touches. I found them by reading my own proof.
why: An unused hypothesis is either a harmless over-statement or a sign that the proposition
says less than the author thinks (a premise that should constrain the conclusion but does not).
Reviewers of a statement want to know which premises carry weight.
done when: `check --json` (or `inspect --dependencies`) lists, per accepted clause, the
binders of the proposition that the proof term does not depend on (e.g. via an `unusedHavesSuffices`-
style analysis of the proof term after `intro`).
example: `def P : Prop := ∀ x : ℝ, 0 ≤ x → Measurable f → f x ≤ 1`; proof never uses
`Measurable f`; the tool reports "hypothesis 3 (`Measurable f`) unused by Foo.accept".
context (private, will not be published): Lemma A.2 adapted clause: the second generator's
measurability and integrability hypotheses, and (H.1)(3) of the first, are unused.

## Distinguish "proved, awaiting review" from "no proof" in the claim status
kind: enhancement
what: A claim whose clause has a sorry-free acceptance theorem with the standard axioms shows
the same status word ("formal: open") as a claim with no proof at all, until the reviews exist.
why: An orchestrator deciding what to schedule next (proof work vs review work) needs to see at
a glance which open claims are waiting only for review.
done when: the status line (and `status_code`) separates "open: proof checked, review pending"
from "open: no proof".
example: claims `thm_a` (accept theorem present, no review) and `thm_b` (no accept) both print
`formal: open`; they should print different codes.
context (private, will not be published): Lemma A.2 after the proof landed.

## Link intermediate Lean lemmas to the printed proof steps they carry
kind: enhancement
what: The inventory has a `proof-step` claim for each printed step, but there is no way to
attach the Lean lemma that carries a step; the summary reads "122 proof steps, 0 linked". I kept
the step-to-lemma map in a hand-written note.
why: A reviewer comparing a proof with the paper wants to jump from a printed step to the Lean
lemma, and to see which printed steps the Lean proof needed to repair or bypass.
done when: a proof-step claim can carry a `carried_by` (or similar) list of declarations, shown
in the reader beside the passage, with no effect on acceptance.
example: step `step:young` of a synthetic paper linked to `Toy.young_bound`; the reader shows
the lemma beside the printed sentence.
context (private, will not be published): Lemma A.2's eighteen printed steps, mapped in
audit/notes/lemA2-proof.md.

## Flag printed proof steps whose expectations may be undefined
kind: enhancement
what: I found by hand that a printed proof takes expectations of quantities that the stated
hypotheses do not make integrable (a coefficient with no growth bound evaluated at a random
point). Nothing in the audit prompts this check.
why: Integrability gaps are the most common silent gap in probability proofs; a checklist item
on every proof-step reading ("is each expectation defined under the stated hypotheses?") would
catch them early and cheaply.
done when: the review protocol for proof steps asks the reader, for each expectation in a step,
whether the hypotheses make it finite, and records the answer.
example: "Step 3: E[h(X)] for h merely measurable — undefined unless h(X) ∈ L¹; not stated."
context (private, will not be published): the second generator in Lemma A.2 satisfies only
(H.1)(3), so its coefficients at the second solution need not be square integrable.
