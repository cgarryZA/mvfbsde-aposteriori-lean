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
