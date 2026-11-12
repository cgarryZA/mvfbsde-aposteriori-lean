# Supplemental reviewer feedback — 2026-11-12

These are candidates for deduplication by the orchestrator, not newly filed issues. No public issue was created during this review.

## Link interpretation-ledger rows to changing declarations

kind: enhancement
what: An interpretation ledger can retain statements that a definition or regularity theorem does not exist after those declarations have been added.
why: Readers may mistake an obsolete coverage note for an outstanding mathematical obligation, or assume a translation has been justified when only a related theorem was added.
done when: A ledger row can reference declarations and a reviewed revision, and a report identifies relevant changes since that revision without automatically accepting the row.
example: A row says that process continuity remains unproved. A later commit adds a theorem about second-moment increments. The tool requests a fresh reading of the row and displays the theorem's exact conclusion; it does not equate the two properties.
context (private, will not be published): A supplemental reading found obsolete coverage and proof-status descriptions beside current source declarations.

## Preserve contextual qualifications in finding summaries

kind: enhancement
what: A short summary of a negated clause can lose the interpretation qualifier on which that clause was based.
why: A counterexample to one reasonable interpretation of an example can then appear to refute the unqualified example in the source.
done when: A reviewer can attach a required interpretation qualifier to a clause and have it displayed wherever the clause's refutation status is summarised.
example: A text mentions a two-point random walk. The formal clause reads this as a vector with independently two-valued coordinates. A dimension-two counterexample must retain that coordinatewise qualifier in summaries.
context (private, will not be published): The audit distinguished an explicitly selected multidimensional reading from the scalar reading. Check existing interpretation/refutation-scope issues before filing.
