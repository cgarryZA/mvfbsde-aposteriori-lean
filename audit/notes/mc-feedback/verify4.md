## Record a numerical sanity check beside a refutation of a printed claim
kind: enhancement
what: An adversarial check of a kernel-checked refutation was done by re-implementing the counterexample in a script (Monte Carlo of the paper's quantities) outside the tool; nothing in the audit records that such a check exists, what it computed, or its result.
why: A refutation's Lean proof certifies the encoding; an independent numerical evaluation of the printed quantities on the instance is evidence that the encoding computes the paper's quantities (no junk values). Reviewers repeat this work because it is not stored.
done when: A claim's clause can carry an attached "independent check" record (script digest, command, output, date) shown as a check, never as a review, and never changing the status.
example: Claim "Theorem 9 (as printed)" refuted by `not_thm9`; attach `checks/thm9_mc.py` whose output shows the estimator stays at 1.0 while the error grows like 4^K.
context (private, will not be published): verify4 checked the Section 4 hidden-growth instance numerically for K = 1, 2.

## Flag statements whose encoded driver lives on a smaller index set than the printed one
kind: enhancement
what: A printed hypothesis "W is a martingale process on [0, T]" was encoded as a martingale on grid times only; the gap (an extension lemma) was noticed only by a manual review issue.
why: Quantifying over a larger class than printed makes a refutation potentially a straw man until a bridge lemma is proved; the tool could ask for such bridges explicitly per clause.
done when: A clause can declare "encoding broadens hypothesis H" with a pointer to a bridge theorem, and the reader shows the clause as qualified until the bridge is linked.
example: Synthetic: "Lemma 2: for every martingale (M_t) on [0,1]" encoded as `∀ M : Fin (N+1) → Ω → ℝ, IsGridMartingale M`; bridge `gridMartingale_extends`.
context (private, will not be published): Lemma A.2 refutation uses a grid-only sign walk (issue #8 point 1).
