## Record the classification of a printed justification next to the proof of a claim
kind: enhancement
what: When a claim is proved, the author classifies what the printed justification leaves out (typo, routine justification omitted, gap, false step). MachineChecked has no field for this; it went into a free-form notes file that `check` does not read.
why: An auditor wants to see, per claim, not only that the statement is proved but whether the paper's own argument was sound; a prose file is easy to lose and cannot be summarised across claims.
done when: a clause (or claim) can carry `justification: {verdict: "routine-omitted" | "typo" | "gap" | "false-step", note: "..."}` and `machinechecked check` reports the counts.
example: Claim "Lemma 2 (Remark 7)": "f_n -> 0 by dominated convergence"; proof needed uniform continuity first; verdict routine-omitted, note "continuity in L2 not stated".
context (private, will not be published): Remark 4.1 of the formalised paper; both printed justifications were classified "routine justification omitted" in a notes file.

## Show which hypotheses of a proposition a proof actually used
kind: enhancement
what: The two propositions proved here take (H.1) whole, but the proofs use only two of its four parts (no monotonicity), and of (H.2) only that the modulus is finite near 0. I found this by reading my own proof; nothing reports unused hypothesis fields of a structure-valued hypothesis.
why: Knowing that a printed claim holds under weaker hypotheses than stated is a standard audit finding (and tells reviewers which hypotheses matter for a possible refutation).
done when: `machinechecked check` (or a `usage` subcommand) lists, for each accepted theorem, the projections of each hypothesis that the proof term uses.
example: `theorem t (h : A ∧ B ∧ C) : P` proved from `h.1` only; report "uses h.1; h.2.1, h.2.2 unused".
context (private, will not be published): Remark 4.1 proofs use only the Lipschitz and integrability fields of Assumption H1.

## Warn when a needed library module is not yet built
kind: enhancement
what: A proof needed one lemma of a dependency that the project had never imported; seven modules of the dependency then had to be built. Nothing told me in advance that the lemma existed but was outside the built closure; I found it by grepping sources.
why: Agents searching for library lemmas waste time re-deriving results that exist in unbuilt modules of a dependency.
done when: a search command for declarations covers the dependency's full source and marks results outside the current build closure.
example: `machinechecked find "isometry on an interval"` lists `Lib.Cell.isometry_sub` with "(module not built; importing it builds 7 modules)".
context (private, will not be published): the Itô isometry on an interval was in a LevyStochCalc module not imported by the project.
