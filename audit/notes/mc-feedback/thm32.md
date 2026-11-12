## Journal-number cross-references flagged as wrong numbers
kind: bug
what: `check` warns that a docstring "cites Remark 3.3: this version of the paper has no statement numbered 3.3" when the docstring says "Remark 3.1 of arXiv v3, Remark 3.3 of the journal version", the form the project's rules require. Every such docstring produces a warning, burying real ones.
why: Projects that audit one version but must name the statement in another printing are forced to choose between the convention and a clean check; warnings that are always false teach readers to ignore the list.
done when: a citation qualified as belonging to another version (e.g. "of the journal version", or a configured alias table mapping numbers between versions) is not reported, or is checked against that version's numbering.
example: docstring "Lemma 2.1 (Lemma 4.7 of the published version)" in a paper whose arXiv text has no Lemma 4.7 yields no warning.
context (private, will not be published): new module docstrings for Remark 3.1 in Section3Reliability/ReliabilityConstants triggered it.

## Show which claims a new proof changes, and why a proved clause is not "established"
kind: enhancement
what: After adding `accept` to four corrected clauses, `check` reported three of the claims still "formal: open" because their as-printed clause has neither `refute` nor `accept`, and the obligations listed were review obligations shared with many claims. Finding this required grepping the JSON and the obligation list by hand.
why: An author needs to know, per claim touched, what is still missing (review of a definition, refutation of the printed clause, a witness) to report status accurately.
done when: `check --claims ID…` (or a diff mode against the last check) prints, for each named claim, every clause's status and the list of obligations blocking it.
example: claim `T:thm:main` with clauses "as printed" (no link) and "corrected" (accepted): output "corrected: proved, blocked by review of `Foo.IsNice`; as printed: open (no refute/accept)".
context (private, will not be published): Theorem 3.2, Remark 3.1, the equivalence sentence.

## Record that a constant's dependence was established by a uniform proof
kind: enhancement
what: A remark that a constant "depends only on" listed parameters was proved via a uniform statement (constant chosen before dimensions and matrix, from norms only). There is no way to link the helper that makes the dependence explicit (the constant as a function of the parameters) to the claim, so reviewers cannot see which function was used without reading the proof.
why: Dependence claims are meta-claims about proofs; the explicit constant function is the evidence a reviewer wants to inspect.
done when: a clause may name a "constant" declaration (a definition of the constant as a function), shown beside the proposition in `review show` and the reader.
example: clause "dependence of the constants" with `"constant": "Toy.mainConst"` where `def mainConst (T L : ℝ) : ℝ := 2 * T * L`.
context (private, will not be published): `Stab.unifConst`, `Reliability.relConst` for Remark 3.1.

## A step-by-step proof map between printed proof steps and Lean lemmas
kind: enhancement
what: The inventory has `proof-step` units for each printed step of a proof, but nothing links a step to the Lean lemma or `have` that carries it; I wrote the table by hand in a notes file.
why: Reviewers of printed proof steps and of the formal proof could check correspondence step by step, and the reader could show the Lean beside each printed step.
done when: a proof-step unit may carry a `carried_by` list of declarations (or `decl#have-name`), checked to exist, and shown in the reader.
example: step `T:thm:main:triangle` carried_by `Toy.main_le` (have `htri`).
context (private, will not be published): `audit/notes/thm32-proof.md` table.
