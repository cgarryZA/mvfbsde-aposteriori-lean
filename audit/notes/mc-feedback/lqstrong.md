## Track hypothesis-shaped dependencies between work streams
kind: enhancement
what: A proof was developed against an interface lemma taking another claim's conclusion as a hypothesis (`theorem bound_of_identity (hid : <identity>) : <bound>`), while another agent proved `<identity>` elsewhere. Nothing in the tool recorded that the acceptance theorem of one clause was waiting on a hypothesis that is exactly another clause's (restricted) statement, nor flagged when the hypothesis became available.
why: Auditors and formalisers splitting a paper's proofs across people need to see which clause is blocked on which, and to know when the combining step is a one-liner; today this is tracked by hand in notes.
done when: `machinechecked check` (or an inventory view) can list "conditional" theorems whose hypothesis matches the type of another declaration in the project, and reports when a matching declaration appears.
example: `theorem rate_of_identity (h : ∀ t, f t = g t) : RateBound` with `theorem identity : ∀ t, f t = g t` landing later; the tool says "RateBound clause: conditional on `identity` (now available)".
context (private, will not be published): LqStrongBound proved from the decoupling identity as `hdec`, combined after the decoupling theorem landed on main.

## Check that an acceptance theorem's hypotheses are not stronger than the clause's scope
kind: enhancement
what: When an intermediate statement (a "strong bound" predicate) is reduced to and then proved, the only check that the final acceptance theorem's type is exactly the clause proposition was a manual `example : Spec := thm` in a scratch file.
why: The acceptance test should make this check visible per clause, with the `#print axioms` result next to it.
done when: The check output for each accepted clause states "type matches spec" and lists the axioms.
example: `accept = "Acceptance.foo"` for `spec = "PaperSpec.foo"`; output line "foo: type equal to spec; axioms propext, Classical.choice, Quot.sound".
context (private, will not be published): set `accept` on the corrected (5.5) clause.
