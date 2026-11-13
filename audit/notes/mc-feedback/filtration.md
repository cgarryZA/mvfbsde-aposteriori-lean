## Track a reading-dependency obligation and discharge it with a Lean equivalence
kind: enhancement
what: A refutation (or proof) was held back because it is posed for one reading of a defined term, and the other reading needed an equivalence theorem. There was no way to record "claim X's status depends on reading R, pending lemma L", nor to attach L once proved so the dependency is shown discharged.
why: Readings of definitions often decide whether a verdict carries over to the printed text; without a recorded obligation, the link between the lemma and the claims it unblocks lives only in prose notes.
done when: A reading in the inventory can declare an obligation (a Lean declaration name, possibly not yet existing), claims can depend on it, and `check` reports the obligation open or discharged (the declaration exists, builds, axioms clean).
example: Reading "complete space means Cauchy-complete" vs "sequentially complete"; claims 3 and 7 depend on it; obligation `Foo.complete_iff_seq`; once it builds, `check` shows both claims' dependency discharged.
context (private, will not be published): Blumenthal-type identification of the Brownian filtration readings, gating two refutations.

## Show which definitions a claim's statement depends on through a given definition
kind: enhancement
what: To judge how far an equality of two definitions (here two filtrations) reaches, I grepped the statement modules by hand for uses of the definition.
why: An auditor deciding whether an alternative reading changes a verdict needs the list of statements that mention the definition, directly or through other definitions.
done when: `machinechecked inspect` (or similar) lists, for a declaration D, every claim whose specification depends on D.
example: Definition `Toy.measureSpace`; claims 2, 5 and 9 use it via `Toy.integral`; the command lists them.
context (private, will not be published): finding which specs use S.filtration.
