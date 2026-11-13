## Record a conditional proof of a clause (clause proved from a named open obligation)
kind: enhancement
what: An acceptance theorem can only be `Spec`. A common intermediate result is `H → Spec`, where `H` is a stated but unproved lemma (often another clause, or a named hypothesis `Def`). There is no way to link it, so the inventory shows the clause as plainly open, and the reduction is invisible to reviewers and to whoever later proves `H`.
why: The remaining work for a clause is then exactly `H`; showing "reduced to H" (never as established) tells the next author what to prove and lets the tool close the clause automatically when `H` gets an acceptance theorem.
done when: a clause can carry `reduces_to = { theorem = "...", obligation = "..." }`; `check` shows "open: reduced to <obligation>" and reports "proved" once the obligation itself has an accepted proof and the composed term type-checks.
example: Spec `foo_rate` and theorem `foo_rate_of_bound : FooBound → foo_rate`; `FooBound` unproved. Today `foo_rate` shows "statement only".
context (private, will not be published): the corrected (5.5) clause reduced to a strong Euler bound which needs the decoupling field.

## Check that a transferred counterexample really lies in the printed domain
kind: enhancement
what: A refutation instantiated at a degenerate parameter (an interval of length zero) satisfies the formal statement but not the paper's convention; the transfer to a proper parameter was a separate elementary lemma written by hand afterwards.
why: Reviewers flag such counterexamples as weaker than they are; a tool prompt "list the instantiated parameters of the refutation and confirm each satisfies the source's side conditions" would catch it at writing time.
done when: `check` or `review show` lists the concrete arguments a refutation theorem passes to the negated spec, so a reviewer sees them without reading the proof.
example: `¬ spec_bar` proved with `spec_bar 0 0 ...` where the paper takes `a < b`.
context (private, will not be published): a refutation on [0,0] (since removed) versus `lq_true_error_bounded_proper` on [0,2] (overlaps #653).
