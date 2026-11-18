## A part-of scope has no machine-readable target, so coverage cannot be checked
kind: enhancement
what: An out-of-scope claim of kind `part-of` names the claim that carries it only in free prose (`scope_note`), sometimes positionally ("the three entries below") or without an id. Nothing checks that the named claim exists, is in scope, or has a clause that carries the passage.
why: An auditor who wants to say "every assertion of the paper is covered" must check each part-of entry by hand; a target that changed scope (became literature or expository) silently leaves a hole.
done when: the inventory accepts `part_of: {claim: <id>, clauses: [<name>...]}`, `check` refuses a part-of entry without it, warns when the target is out of scope or has no clause, and shows the link in the reader.
example: claim `toy:intro:summary` is `part-of` with note "carried by the theorems below"; one of those, `toy:rmk:rate-cited`, is `literature`, so the summary's rate sentence is carried by no clause.
context (private, will not be published): 22 part-of entries checked by hand; none had a structured target; two named their targets positionally, one of the targets is literature.

## Report definitions used by in-scope statements that no definition entry links
kind: enhancement
what: A statement can depend on a library definition that no definition entry of the inventory links, so that definition is never reviewed against a passage. MachineChecked does not list such definitions.
why: The audit can then claim every statement is reviewed while a definition it uses (e.g. the estimator of the introduction) has no reviewed passage.
done when: `check` lists, for each in-scope clause, the project definitions in its statement's dependency closure that are linked from no definition entry, and the release gate can require the list to be empty or each item to be dismissed with a reason.
example: `Toy.PaperSpec.main_bound` uses `Toy.introNorm`; the entry `toy:eq:intro-norm` is "not yet stated" and links nothing; nothing reports it.
context (private, will not be published): found by a script over PaperSpec bodies against the defs lists; several such definitions, including the one for the Introduction's estimator and the paper's-setting solution notion.
