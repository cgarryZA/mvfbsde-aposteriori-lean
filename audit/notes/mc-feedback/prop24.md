## Record a proof of one claim from another claim (conditional acceptance)
kind: enhancement
what: An acceptance theorem can only have exactly a proposition as its type. A proof of
`Spec.B` from `Spec.A` (a theorem `Spec.A → Spec.B`, where `A` is another claim of the same
paper, as printed proofs do) has no place in the inventory, so the claim shows "open" although
everything but `A` is proved. There is no way to declare the dependency, to see "proved
assuming A", or to have the claim become "proved" automatically when `A` is.
why: Proofs of a paper are written in dependency order by several people at once. Without a
conditional status the work done on a dependent claim is invisible to the audit and the
dependency is recorded only in prose notes; when `A` lands someone must remember to wire it.
done when: a clause can carry `"accept_from": {"theorem": "Acc.b_of_a", "assumes": ["Spec.a"]}`
(the theorem's type checked to be exactly `Spec.a → Spec.b`); `check` reports "proved assuming
<claim of Spec.a>" and upgrades to "proved" when `Spec.a` has an accepted clause, and flags a
cycle.
example: In a toy paper, Lemma 2 is proved from Lemma 1 by `theorem lem2_of_lem1 :
Toy.PaperSpec.lem1 → Toy.PaperSpec.lem2`; Lemma 1 is still being proved. `check` shows
Lemma 2 as "open"; it should show "proved assuming Lemma 1".
context (private, will not be published): Proposition 2.4's continuation step is proved from
Proposition 2.1 (`moc_bwd_imp_adapted_of_stab_exp_adapted`), which another agent is proving.

## Record a hypothesis that a printed proof takes from another statement's proof, not its statement
kind: enhancement
what: A printed proof often invokes a stronger form of an earlier result than the earlier
statement gives ("by Lemma 1, with a constant depending only on a and b", where Lemma 1 states
only that a constant exists). In a formal proof this becomes an extra hypothesis (a Lean
proposition that is not any clause of the inventory). There is no inventory object for such an
"invoked form" to be linked to the step that invokes it and to the statement it strengthens.
why: It is a typical gap of printed proofs (the dependence on a constant is claimed, not
shown); an auditor must see that the proof of a claim rests on a form of another result that
nobody has stated, and the author of that other result must know that the stronger form is
needed.
done when: a proof-step unit can record "invokes <declaration>, a strengthening of <claim>",
`check` lists such invoked forms with their status (proved or not), and the claim that uses
one cannot be "proved" until the invoked form is.
example: Toy Lemma 1: "there is C > 0 with f ≤ C g". Toy Proposition 3's proof: "by Lemma 1,
with C depending only on a". The formal proof of Proposition 3 assumes
`UniformLemma1 : ∀ a, ∃ C, ∀ x, ...`, which is not Lemma 1's clause.
context (private, will not be published): `UniformSourceStability`, the uniform form of
Proposition 2.1 used for the dependence clause of Proposition 2.4.
