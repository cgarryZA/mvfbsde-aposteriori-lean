## Mark a clause accepted only vacuously on part of its parameter range
kind: enhancement
what: An accepted printed claim can hold on part of its parameter range only because no object satisfies its hypothesis there. MachineChecked shows "accepted" with no sign of this. The proof splits cases: on one branch it proves the claim; on the other it proves that no solution exists.
why: A reader may take "accepted" to mean the printed formula was checked for every parameter. On the vacuous branch the formula may have no meaning at all, for instance at a pole. Auditors should see where the claim holds only vacuously.
done when: A clause can carry an optional `vacuous_on` note, or a second acceptance theorem stating non-existence under a condition. The reader then shows "accepted (vacuously where <condition>)".
example: "Theorem 2: every solution of (E_c) satisfies u = f_c." This is proved for c ≥ -1. For c < -1, a separate theorem `no_solution_E : c < -1 → ¬ Solves c u` makes it vacuous.
context (private, will not be published): the printed Section 5.1 decoupling and control claims, accepted for every c_g. Where η has a pole, the acceptance rests on the non-existence of solutions of (5.1).

## Tell the author when the printed clause becomes accepted next to its restriction clauses
kind: enhancement
what: When the printed clause becomes accepted, the restriction clauses next to it ("restricted to …") become redundant. MachineChecked does not point this out.
why: The audit is easier to read if the inventory flags redundant clauses or folds them away.
done when: `machinechecked check` lists the clauses whose spec follows from an accepted sibling. It could find them by name convention, or from a declared `restricts` link.
example: Claim C has "as printed" (accepted) and "restricted to x ≥ 0" (accepted). The tool reports that the second clause is implied by the first.
context (private, will not be published): the lq_decouple and lq_Z clauses for c_g ≥ 0 and for η with no pole.
