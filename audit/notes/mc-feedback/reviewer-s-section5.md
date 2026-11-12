# Section 5 reviewer feedback — 2026-11-12

Candidate for deduplication; no public issue has been filed.

## Distinguish point evaluations from conditional time averages

kind: enhancement
what: A formalisation can replace a printed point evaluation by a conditional time average because the underlying process is usually an almost-everywhere equivalence class, even when the passage explicitly supplies a distinguished regular version.
why: The replacement changes the error quantity and can introduce a spurious first-order term into a claimed higher-order comparison.
done when: Review records identify which version a point evaluation uses and treat a change to time averaging as a separate variant unless equivalence is justified.
example: A displayed formula specifies a deterministic smooth control H(t). A later discrete error uses H(t_i). Replacing it by h^-1 integral H over a cell is not an encoding of the same expression.
context (private, will not be published): A second reading compared a numerical-error display with a shared error definition that used time averages. Check existing clause-variant and source-correspondence issues before filing.
