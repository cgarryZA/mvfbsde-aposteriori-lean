## Record which reading of a quantifier a refutation covers
kind: enhancement
what: A refutation (`¬ Spec`) is recorded as a single `refute` field. There is no place to say which weaker readings of the printed sentence the counterexample also defeats (e.g. "the constant may depend on the generator too": the counterexample fixes the generator independently of N) and which it does not (e.g. "one driver for all N").
why: Whether a refutation answers the printed sentence or only one formal reading of it is the question a reviewer of a refuted claim must decide; today it lives in free prose.
done when: a refuted clause can list the readings (quantifier moves) its counterexample covers, and `check`/the review form show them; ideally MachineChecked can check mechanically that the counterexample's objects are chosen before the quantifiers in question (e.g. by asking for a second theorem with the stronger, reordered negation).
example: Spec "∀ T, ∃ C, ∀ f, ∀ n, P f n C" refuted by choosing f before n; the record should say "also refutes ∃ C after f", and offer to check `¬ ∀ T, ∀ f, ∃ C, ∀ n, P f n C`.
context (private, will not be published): refutation of the printed Theorem 3.1 without adaptedness; the generator is N-independent, the driver is not.

## Report hypotheses of an acceptance theorem that the proof never uses
kind: enhancement
what: After a proof is accepted, nothing reports that a hypothesis of the specification was unused by the proof (here: a measurability hypothesis implied by another one, and a property of the approximation that the argument does not need).
why: An unused hypothesis is either redundant (worth noting for the reader, harmless) or a sign that the statement or the proof is not what the author thinks. Authors find this only by reading their own proof.
done when: `machinechecked check` (or a `proof report` command) lists, per accepted theorem, the hypotheses the kernel term does not depend on (e.g. via an unused-variables pass on the elaborated proof term).
example: `theorem t : ∀ x, 0 ≤ x → Even x → x * x ≥ 0` proved without using `Even x` — report "hypothesis 2 unused".
context (private, will not be published): Theorem 3.1 with adapted coefficients; `IsMeasurable` is implied by `IsAdapted` and unused.

## Proof planning: show which printed proof steps a Lean proof deviates from
kind: enhancement
what: The inventory has proof-step units for the printed proof; a Lean proof that follows them except for one deviation (an orthogonality step replaced by a cruder bound changing only the constant) has no way to record which steps it follows and which it replaces.
why: Reviewers of proof steps and authors of Lean proofs work on the same printed steps; linking them shows which printed steps are confirmed by Lean and which are bypassed (so still only checked by hand).
done when: an acceptance theorem (or its account) can cite step units as "followed" / "bypassed", and the status view shows which printed steps have Lean support.
example: Steps s1..s4 of a printed proof; the Lean proof follows s1, s2, s4 and replaces s3 ("cross term vanishes") with a bound; the view shows s3 as "bypassed".
context (private, will not be published): Theorem 3.1, step on the cross term between the stochastic sum and the orthogonal martingale.
