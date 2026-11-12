## Guide authors on modules of example objects used by witnesses
kind: docs
what: ASSURANCE.md describes witness obligations and lists witness-only declarations
(`witness-def-review`), but neither it nor AGENTS.md says where an author should put concrete
example objects shared by many witnesses (a probability space, a process, a coefficient
function proved to meet a standing assumption), whether such a module should be under
`spec_prefix`, `accept_prefix` or neither, or that each of its data declarations will be asked
a review once a witness uses it. This had to be worked out by reading the assessment section.
why: Witnesses for a paper with one standing assumption all reuse the same few examples; laying
them out well up front avoids moving declarations later (which lapses dismissals and reviews).
done when: AGENTS.md has a short section "example objects for witnesses" saying where they go,
how `check` treats them, and that a lemma such as `exampleGen_satisfies_A` can serve as the
shared core of many clause witnesses.
example: a module `Foo.Examples.Coin` defining `coinWalk` and proving
`isDriver_coinWalk`, used by the witnesses `Foo.Acceptance.thm_1_2_hyp` and
`Foo.Acceptance.thm_3_1_hyp`.
context (private, will not be published): built MVFBSDE/Examples/ (coin space, walk, linear
generator) before any witness uses it; `machinechecked check` was not run in this task.

## Report which witness-only declarations a planned example module would add
kind: enhancement
what: There is no command that, given a module not yet used by any witness, says which of its
declarations would become witness-only declarations needing a review (data, not proofs, after
proof erasure) once witnesses use it.
why: An author building examples ahead of the witnesses cannot see the review load they create,
nor keep auxiliary data (helper maps, constants) out of witness closures.
done when: `machinechecked` can list, for a module, the data declarations in the closure of its
theorems with proofs erased.
example: `Foo.Examples.Coin` has `coinWalk`, `coinMeasure`, `coinSigma` (data) and
`isDriver_coinWalk` (proof); the command prints the three data declarations.
context (private, will not be published): the examples module defines `fairCoin`,
`coinMeasure`, `coinSigma`, `coinFiltration`, `coinSign`, `coinWalk`, `linearGenerator`.
