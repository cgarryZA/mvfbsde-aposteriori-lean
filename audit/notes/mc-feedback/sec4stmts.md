## Shared hypothesis prefixes cannot be factored without a reviewed definition
kind: enhancement
what: A section's statements all share a long hypothesis prefix (setting, assumptions, a given solution). Writing it out in every closed proposition (here 18 times) is the only way to avoid a new unprinted definition that would need its own review; there is no way to declare a "standing hypotheses" block once, have it reviewed against the paper's standing-assumption passage, and have the tool expand or check it in each statement.
why: Copy-pasted prefixes drift (one clause loses a hypothesis) and make reviews long; a reviewed standing block would be checked once.
done when: a project can declare a named hypothesis telescope, map it to a passage, review it once, and the tool verifies that each listed proposition begins with exactly that telescope.
example: Section "Standing assumptions: let X be a compact space and f continuous"; Theorems A, B, C each start with `∀ X [Compact X] f, Continuous f → …`.
context (private, will not be published): Section 4 statements, each repeating dimensions, space, Brownian setting, (H.1), (H.2), the solution.

## Detect a sub-claim whose corrected clause coincides with another claim's clause
kind: enhancement
what: The corrected clause of one printed display (bound with quantity A replaced by B) is literally the "as printed" content of a later sentence of the same theorem ("the same holds with B"). The tool does not notice that two claims' clauses state the same (or one implies the other) proposition, so reviewers check the same mathematics twice and the link is invisible.
why: Duplication across claims hides that a "correction" is in fact a printed claim, which matters when judging whether the paper is wrong or only mislabelled.
done when: check reports clauses of different claims whose propositions are definitionally equal or syntactically identical up to renaming, and the audit details cross-link them.
example: Theorem 1: "(a) f ≤ C g; (b) h ≤ C k. Moreover (a), (b) hold with k replaced by k'." (b) false as printed; its correction "h ≤ C k'" equals part of "Moreover".
context (private, will not be published): reliable_T_errGrid_adapted vs a_posterior_conts_errGrid_adapted.

## Record that a refutation is robust to a reading the formal class does not settle
kind: enhancement
what: A counterexample built from deterministic data is valid for any filtration, so it refutes the printed claim whichever reading of "the augmented filtration" is right; the formal statement fixes one reading, and the only place to say the refutation does not depend on it is prose. There is no field for "this refutation's instance meets the paper's class under every reading of X" or for the class conditions a refutation is checked against.
why: Whether a refutation earns its mark depends on class conditions (completeness, right-continuity, filtration identity) that are checked by hand.
done when: a refute clause can name class predicates (Lean declarations) that its instance satisfies, and check lists which class conditions of the paper's setting are proved for the instance and which are not.
example: Paper: "on a complete space with the usual filtration, P holds"; refutation instance: complete space, a filtration equal to the usual one only by an unproved theorem, data deterministic.
context (private, will not be published): refutation of the ERR bound of Theorem 4.2 on the completed Wiener space; S.filtration equals the paper's filtration only by Blumenthal.

## Warn when a definition linked to one passage carries a hypothesis printed in another
kind: enhancement
what: A trial-function predicate mapped to the passage defining the trial family also asked linear growth, which only a later corollary assumes; a reviewer caught it ("narrower"). The tool could flag, for a definition claim, conjuncts of a structure whose key words occur in a different passage but not in the mapped one.
why: Bundling a theorem's hypothesis into a definition hides it from the theorem's review and makes the definition narrower than printed.
done when: check (or review show) lists each structure field of a mapped definition with the passages where its key term occurs, highlighting fields whose term is absent from the mapped passage.
example: Passage 1: "let φ be a measurable function"; Corollary 2: "if φ is bounded". Lean `Admissible φ := Measurable φ ∧ Bounded φ` mapped to passage 1.
context (private, will not be published): Trial.Admissible split into measurability, linear growth moved into Cor. 4.3's statement.

## The spec layer is a module prefix as well as a namespace prefix; say so in the violation
kind: docs
what: A statement in namespace `Lib.PaperSpec` but in module `Lib2.PaperSpec.Part` was reported `outside-spec-layer`, although its name has the configured `spec_prefix`. The fix (a list `spec_prefix = ["Lib.PaperSpec", "Lib2.PaperSpec"]`, and the same for `accept_prefix`) is found only in a test; the violation message does not say whether the name or the module was outside.
why: Projects with a second Lean library (one per dependency footprint) meet this at once.
done when: the violation names the offending module and suggests the list form; ASSURANCE.md documents that layers are module prefixes.
example: `spec_prefix = "A.Spec"`; declaration `A.Spec.foo` in module `B.Spec.Bar` -> "module B.Spec.Bar is under no spec prefix; add it to spec_prefix (list form)".
context (private, will not be published): Section 4 statements in library MVFBSDEContinuous.

## Docstring number check flags the second (journal) number the project is required to give
kind: bug
what: The project convention cites "Theorem 4.2 of arXiv v3, Theorem 4.3 of the journal version"; the checker warns that 4.3 is not a theorem of the paper read, on every such docstring (dozens of warnings).
why: The warnings are noise that hides real misnumberings; the project rules require the second number.
done when: a number qualified by the name of another declared printing (or a configured phrase such as "of the journal version") is checked against that printing's map, or skipped.
example: docstring "Lemma 3 (Lemma 5 of the published version)" warned "the paper's 5 is not a lemma".
context (private, will not be published): every Section 4 docstring.
