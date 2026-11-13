## Proved theorem whose type is a printed statement plus one hypothesis has no place in the inventory
kind: enhancement
what: When the printed claim is open in part of its parameter range, the author proves the statement with an extra hypothesis (e.g. `0 ≤ c`). The tool can only link an acceptance theorem whose type is exactly a clause's proposition, so the result is invisible until someone adds a new statement proposition.
why: Partial results under an explicit restriction are the honest outcome for many printed claims; auditors need to see "proved under hypothesis H" next to "open as printed".
done when: a clause can be declared as "printed statement + hypotheses H" (checked syntactically against the printed proposition), and `check` reports it as such.
example: printed `∀ c : ℝ, P c`; proved `∀ c : ℝ, 0 ≤ c → P c`; the report shows the clause "restricted (0 ≤ c): proved".
context (private, will not be published): three Section 5 solution claims proved for c_g ≥ 0 only.

## Show which conjuncts of a clause are proved
kind: enhancement
what: A clause `A ∧ B` with a proof of `A` alone shows as unproved; there is no way to record the partial proof.
why: Large statements are often proved conjunct by conjunct; the progress is invisible to reviewers and orchestrators.
done when: a clause can list sub-acceptance theorems for its conjuncts and `check` shows "A: proved, B: open".
example: `def claim : Prop := (∀ t, f t = 0) ∧ (∀ t, g t = 1)`; theorem `claim_left : ∀ t, f t = 0`.
context (private, will not be published): first conjunct of the (5.11) solution claim proved, second open.

## Hand-off of exposed lemma names between agents
kind: enhancement
what: Another agent asked mid-task for a lemma with a given name and hypothesis shape so it could build on it; nothing in the tool records "lemma X with type Y is promised/provided for claim Z".
why: Parallel formalisation needs stable interfaces between agents; today they are negotiated in chat.
done when: the inventory can record auxiliary lemmas used by several clauses (name, type, providing module), and `check` verifies they exist with that type.
example: `aux: lemma_decouple : ∀ t ∈ Icc 0 T, ...` required by clause `rate.corrected`.
context (private, will not be published): the strong Euler bound agent needed the decoupling theorem.
