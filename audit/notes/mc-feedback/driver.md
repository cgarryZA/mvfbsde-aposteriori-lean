## Track quantifier-scope readings as a first-class inventory field
kind: enhancement
what: A printed claim often depends on where an object introduced in the running text is
  quantified (for example a process introduced "for each n" before a theorem that quantifies only
  "for all n ≥ n0"). The inventory has no field for "this clause reads object X as quantified at
  position P", so the choice lives only in prose ledgers, and a refutation that relies on a
  stronger encoding (X chosen after the threshold) shows the same status as one in the reading
  the paper prints.
why: An auditor cannot see, from the status alone, that a refutation holds only for a stronger
  encoding; several clauses had to be duplicated by hand to state the weaker reading.
done when: a clause can declare the readings it embodies (named, with the passage lines), the
  reader shows them beside the status, and `check` can list claims whose only refuting clause
  uses a reading another clause of the same claim weakens.
example: Claim "Theorem 1: there is c such that for all n ≥ n0, f_n(W) ≤ c" with W introduced as
  "for each n, let W be a walk"; clause A quantifies W after n (refuted), clause B quantifies a
  family n ↦ W_n before c (refuted with a different proof). Today both read "refuted" with no
  hint that A alone would not suffice.
context (private, will not be published): issue #8 of the downstream audit: six refutations
  used a driver chosen per grid after the threshold; the new `*_literal` clauses quantify the
  family before the constants.

## Check that one clause implies another (stronger/weaker encodings)
kind: enhancement
what: When a claim has an encoding clause and a weaker literal clause, nothing records or checks
  that the encoding implies the literal one (or that refuting the literal one refutes the
  encoding). I checked this by hand on the binder structure (smaller solution space in
  universally quantified positions, an object moved before an existential, a weaker conclusion).
why: The relation between clauses of one claim is what tells a reader which refutation is the
  strongest; a hand check is easy to get wrong (one of seven new clauses, an existence claim,
  went the other way).
done when: a clause can carry `implies: <other clause>` with a Lean theorem name, `check`
  verifies its type is `spec₁ → spec₂`, and the reader orders a claim's clauses by it.
example: clauses "grid space" (∀ u ∈ S_grid, P u) and "literal space" (∀ u ∈ S_lit, P u) with
  S_lit ⊆ S_grid; an `implies` theorem `grid_implies_literal : spec_grid → spec_lit`.
context (private, will not be published): the six sign-walk `*_literal` clauses follow from
  the grid clauses through two transfer lemmas; `wp_bwd_imp_literal` does not (its existence half
  is stronger). The implications are not stated in Lean.

## Witness obligations for statements quantified over "every member of an unbounded set"
kind: docs
what: For a statement of the form "for all n ≥ n0 (n0 chosen by the claim) …", a witness that
  holds only on an infinite subset (every prime n) covers every threshold, but the guides only
  show witnesses for every n.
why: Counterexamples on sparse sets of grids are common; the witness policy should say that an
  unbounded index set suffices and how to state it.
done when: ASSURANCE.md's witness section gives this case with a synthetic example.
example: claim "∃ C, ∃ n0, ∀ n ≥ n0, a_n ≤ C"; witness "∀ p prime, hypotheses hold at n = p".
context (private, will not be published): the `*_literal_hypotheses` witnesses hold on every
  prime grid.
