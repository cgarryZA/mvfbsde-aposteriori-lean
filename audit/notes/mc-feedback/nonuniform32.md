## Show which proof declarations a generalised statement duplicates
kind: enhancement
what: When a claim is a generalisation of another claim already proved (a theorem on a general
grid next to the same theorem on a uniform grid), the generalised proof is often a parallel copy
of the original proof chain. Nothing in the tool shows the two proof chains side by side, or how
much of one is a renamed copy of the other; I had to find the uniform proof's dependency chain by
grepping imports and declaration names by hand before copying it.
why: An auditor wants to know whether the second proof reuses the first or duplicates it, and a
maintainer wants to know what to de-duplicate later. A list of the proof dependencies of an
`accept` declaration (the declarations of the project it uses, transitively) would have given
the chain to generalise at once.
done when: for an `accept` declaration, `machinechecked inspect` (or the reader) lists the
project declarations its proof depends on, grouped by module, and can compare two such lists.
example: `Acceptance.bound_uniform` uses `Stab.step_lemma`, `Stab.recursion`; the new
`Acceptance.bound_general` uses `StabGen.step_lemma`, `StabGen.recursion`, near-copies of them.
context (private, will not be published): proving Theorem 3.2 on a partition by a parallel copy
of the uniform Proposition 2.1 chain.

## Record that a clause is implied by another clause
kind: enhancement
what: A statement on a general grid implies the uniform statement (a proved Lean theorem
`general → uniform` exists in the project), but the inventory has no field to say so, and the
check does not use or show it.
why: A reviewer of the uniform clause could see that it follows from the general one, and a
proof of the general clause could count towards the uniform one.
done when: a clause can name an `implies` theorem whose type is `spec₁ → spec₂`, and the check
verifies the type and shows the relation.
example: `theorem general_implies_uniform (h : PaperSpec.bound_general) : PaperSpec.bound_uniform`.
context (private, will not be published): `reliable_uniform_of_nonuniform` in
`MVFBSDE/Acceptance/NonUniform.lean`.
