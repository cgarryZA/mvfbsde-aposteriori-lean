## Record hypotheses a Lean statement adds to the paper, and the theorems that discharge them
kind: enhancement
what: A clause's Lean statement can quantify over a Lean notion (here a solution predicate) that asks more than the paper's notion. There is no field to name the added hypotheses, nor to link the bridge theorems that transfer the paper's objects into the Lean notion (fully or under stated extra conditions). The record lives only in free prose of a readings file.
why: A reader cannot see from the claim page that a "proved" statement covers only part of the paper's objects, nor which part; a reviewer has to find the bridge theorems by hand.
done when: a clause (or a definition entry) can list "added hypotheses" with, for each, the Lean declarations that discharge it and the residual conditions, and the reader shows them beside the status without changing the status.
example: Paper: "Let u be a weak solution of (E)". Lean: `∀ u, StrongSolution u → bound u`. Bridge: `weak_to_strong (h : WeakSolution u) (hreg : Regular u) : StrongSolution u`. The page should say: added hypothesis "strong solution"; discharged by `weak_to_strong` under `Regular u`.
context (private, will not be published): the continuous-time solution predicate asks progressive measurability of an integrand and of the evaluated diffusion; bridges were added for the first fully and for the second under a progressive-coefficient condition and path continuity.

## Witnesses for bridge theorems outside the inventory
kind: enhancement
what: The non-vacuity of the extra hypotheses of a bridge theorem (not an inventory clause) was checked by writing a witness by hand; nothing in the tool lists or checks such witnesses.
why: A transfer theorem with unsatisfiable extra hypotheses would silently transfer nothing.
done when: a bridge declaration can be registered with a witness declaration, and `check` reports whether the witness builds and uses only the standard axioms.
example: `theorem transfer (h : A x) (hB : B x) : C x` registered with `witness_transfer : ∃ x, A x ∧ B x`.
context (private, will not be published): the witness is the Brownian terminal example meeting the paper-class solution predicate, path continuity and the progressive-diffusion condition.
