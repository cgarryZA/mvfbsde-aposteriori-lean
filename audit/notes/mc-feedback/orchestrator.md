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
