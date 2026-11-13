## A clause that generalises other claims cannot say so
kind: enhancement
what: A vague claim such as "similar results hold in setting S" is formalised as analogues of
other claims of the paper (here: two theorems restated in a wider setting). The inventory has
no field linking such a clause to the claims it generalises, so the reader shows it as an
isolated statement, and nothing checks that the generalisation still implies the original.
why: A reviewer judging whether "similar results" was read fairly needs to see, side by side,
the base statement and its analogue, and the theorem showing the analogue implies the base
(here `*_uniform_of_nonuniform`). Without it the reviewer must find both by hand.
done when: a clause can carry `"generalises": ["<claim id>#<clause name>", ...]` and an
optional `"implies": "<Lean theorem>"` whose type MachineChecked checks is
`Spec_new → Spec_base`; the reader shows both statements together.
example: Claim `toy:remark-weights` ("the lemma holds with weights as well"), clause
`Toy.PaperSpec.lemma_weighted` with `generalises: ["toy:lemma-2#as printed"]` and
`implies: Toy.Acceptance.lemma_of_weighted : Toy.PaperSpec.lemma_weighted → Toy.PaperSpec.lemma2`.
context (private, will not be published): the footnote on non-uniform time steps, stated as
Theorems 3.1 and 3.2 on a partition.

## New definitions that specialise reviewed ones have no recorded bridge
kind: enhancement
what: A generalised clause needs new definitions (the same objects on a wider index set). I
proved by hand that each new definition reduces to the reviewed one in the special case (one
lemma per definition, e.g. `estimatorOn P (uniform …) = estimator P T N`). MachineChecked has
no way to record "definition D' specialises reviewed definition D via lemma ℓ", so a reviewer
of D' must re-read it from scratch, and the definition shows "not yet stated"/"review pending"
with no hint that it agrees with an already reviewed one.
why: Most of the reviewer's work on a generalised definition is checking that it is the old
one with one parameter freed; a checked bridge lemma would make that a mechanical check.
done when: an inventory definition entry can list `specialises: {def: D, bridge: ℓ}`, the
assessment checks that `ℓ` states `D' (special args) = D …` (or `↔`) and the reader shows the
bridge next to the new definition.
example: `Toy.sumWeighted w f` with bridge `Toy.sumWeighted_one : sumWeighted 1 f = Toy.sum f`.
context (private, will not be published): `MVFBSDE/Partition.lean`, lemmas `*_uniform`.

## No guidance for claims the paper asserts without any statement
kind: docs
what: The scope note of an unquantified assertion ("similar results are valid for …") said it
could not be stated; the owner wanted it formalised. ASSURANCE.md says nothing about how to
formalise such an assertion: choose a reading, under-claim, record the reading, state the
analogues, and expect a "narrower" verdict.
why: Every paper has such sentences; authors either drop them or overstate them.
done when: ASSURANCE.md (or REVIEWING.md) has a section on "unquantified extension claims"
with the recommended pattern and the expected review verdicts.
example: "The same bound holds for any convex weight" after a lemma proved for `w = 1`.
context (private, will not be published): `RSZ:intro:footnote-nonuniform`.
