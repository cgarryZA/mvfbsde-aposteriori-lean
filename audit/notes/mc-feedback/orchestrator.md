## One correction for two printings of the same claim

kind: enhancement
what: A claim has two printed clauses (two printings of one statement that differ, say in a
  parenthesis) and both are refuted. One corrected clause fixes both, but `corrects` names a
  single clause, so the claim reads "refuted as printed" with no correction, although one is
  proved.
why: The status under-reports what is established, and the author is tempted to duplicate the
  corrected clause only to point a second `corrects` at the other printing.
done when: `corrects` may name a list of original clauses, and the claim reads "refuted as
  printed; corrected statement proved" when every refuted original is corrected.
example: Synthetic: claim with clauses "arXiv printing" (refuted), "journal printing" (refuted),
  "corrected" (accepted, `corrects: ["arXiv printing", "journal printing"]`).

## A status for optional claims (enhancement)

- **What:** a way to mark a claim as in scope but optional (a stretch goal), with its own line
  in `check`'s summary, so that work on proof steps, cited results or experiments can be tracked
  without making each an obligation.
- **Why:** an inventory has many claims out of scope (`proof-step`, `literature`, `empirical`).
  A project may want to formalise some of them later. Today the only choices are out of scope
  (invisible to progress) or `formal` (an obligation that fails the release gate while open).
- **Example:** a claim with `"scope": "proof-step"` and `"stretch": true`; `check` prints
  `stretch: 3 of 122 proved` and the release gate ignores the rest.
- **Done when:** `check` reports optional claims separately and the release gate does not
  require them.

## A numerical check of a refutation as a recorded workflow (enhancement)

- **What:** a way to attach to a `refute` clause a script that re-implements the counterexample
  from its mathematical description and checks the quantities the refutation rests on, with the
  command, its output and the date recorded in the evidence, and `check` reporting whether the
  record is current for the refuting declaration.
- **Why:** a refutation of a printed claim is the place where a wrong reading costs most. A
  simulation written from the mathematics, not from the Lean, is an independent check that the
  mechanism is what the account says. Here it was done by hand (a script and a note in
  `audit/verify/`), and nothing ties the note to the declaration it checks.
- **Example:** a clause `{"refute": "Toy.Acceptance.lem1_false", "numeric_check":
  "audit/verify/lem1.py"}`; `machinechecked verify-numeric` runs the script, stores its output
  with the fingerprint of `lem1_false`, and `check` warns when the declaration changed since.
- **Done when:** `check` lists, for each refutation, whether a numerical check is recorded and
  current.

## A statement whose constant precedes the grid admits per-grid data (docs)

- **What:** the quantifier report of a statement should say, for each universally quantified
  object, which constants are chosen before it. A reviewer or author looking for a
  counterexample needs to see at once that a generator may depend on `N`.
- **Why:** two statements of one paper looked alike, but in one the constant came before the
  generator and the grid, so a coefficient made for a single grid was admissible; this was
  noticed only late, in prose.
- **Example:** for `∀ ε, ∃ C, ∀ gen, ∀ N, P ε C gen N` report "`gen` and `N` may depend on `C`".
- **Done when:** `review show` or the reader prints the dependency order of the quantified
  objects of a proposition.
