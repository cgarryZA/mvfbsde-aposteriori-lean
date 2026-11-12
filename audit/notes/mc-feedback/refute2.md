## Check that a counterexample lies in the paper's standing class, by quantifier position
kind: enhancement
what: A refutation `¬ Spec` is accepted whatever space it instantiates. Whether it counts against the printed claim depends on whether the instantiated objects meet the paper's standing assumptions (complete space, right-continuous filtration, joint measurability), which the Lean definitions may drop. Which objects must meet them, and whether a finite instance can serve, depends on where they sit relative to the existentials: an object quantified before `∃ N₀` must serve every large `N` at once.
why: Refutations were written on a convenient space, accepted by the tool, and then found to lie only in the Lean's wider class; for statements with `∀ space, ∃ N₀, ∀ N ≥ N₀`, a finite space makes the statement vacuous for large `N`, so the obvious repair does not work. An auditor needs to see this before writing the counterexample.
done when: a refutation clause can declare the standing assumptions its instance meets (e.g. `instance_class = ["complete", "right-continuous", "jointly-measurable"]`), `check` lists the paper's standing assumptions not covered, and for each refuted spec prints which universally quantified objects precede which existentials, flagging "this object must serve unboundedly many values of N".
example: `Spec := ∀ (Ω) [space Ω], StandingAssm Ω → ∃ N₀, ∀ N ≥ N₀, P Ω N`; a refutation on `Ω := Fin 3 → Bool` makes `P Ω N` vacuous for `N > 3`; the tool should warn that `Ω` precedes `∃ N₀`.
context (private, will not be published): refutations of Theorem 3.2, Remark 3.1, the equivalence sentence, Theorem 2.5, Proposition 2.1 on the coin space are formal-class only; auxiliary_inSN refuted on a two-coin finite space in the class.

## Record the class of a refutation in the inventory
kind: enhancement
what: There is no field to say that a `¬ Spec` theorem holds in the formal class only. We keep such theorems in the library without a `refute` field, so `check` does not see them at all.
why: The work is invisible to the audit, and a later agent may redo it or register it wrongly.
done when: a clause can carry `"refute_formal": "Name"` (or a class tag on `refute`), shown by `check` as "refuted in the formal class only", not as "refuted as printed".
example: clause `{"name": "as printed", "spec": "Pkg.Spec.thm", "refute_formal": "Pkg.Accept.thm"}` reported as "refuted (formal class)".
context (private, will not be published): wp_bwd_imp, stab_exp, error_reliable_discrete_exp, constant_dependence, estimator_equivalent_to_error.

## Decide on paper whether a statement is false without a hypothesis
kind: enhancement
what: Deciding whether a printed claim is false without adaptedness was done by hand: reliability implies uniqueness of solutions, so a non-adapted coefficient that destroys existence makes reliability vacuous, not false; a counterexample needs a coefficient that converts noise into an order-sqrt(tau) drift. A worksheet per clause ("which proof step uses the dropped hypothesis; does the claim imply a simpler claim that fails") would have guided this.
why: Several printed claims that lack a hypothesis may be true; agents need to record the decision and its reason, not only a refutation.
done when: `machinechecked` offers a per-clause decision record (false / believed true / undecided, with reason) shown by `check`.
example: clause "as printed" of `Thm` with decision "undecided: counterexample needs exact singularity for infinitely many N".
context (private, will not be published): Corollary 2.2 and Proposition 2.4 left undecided / unrefuted.
