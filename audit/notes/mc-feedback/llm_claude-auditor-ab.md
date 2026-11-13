## `review show --json` has no plain-text view of a statement and its definitions
kind: enhancement
what: `review show UNIT --json` gives statements as segment trees and definitions with nested
structure JSON; reading it needed a hand-written script to print each declaration's text and
each definition's signature, value and doc, skipping definitions already seen in earlier units.
`review show` without `--json` was not tried for multi-unit batching.
why: reviewers of many units re-read the same shared definitions; a compact text view with
"definitions already shown to you in this workspace" collapsed would save time and attention.
done when: `review show UNIT --text` (or a flag) prints statement text, then each definition's
signature/value/doc once, with `--skip-seen` folding definitions shown in earlier units.
example: units `spec:Toy.bound` and `spec:Toy.bound_adapted` share a definition `Toy.Bound`;
the second `show --skip-seen` lists `Toy.Bound (shown with spec:Toy.bound)` instead of its body.
context (private, will not be published): six units sharing ~60 definitions.

## Show the diff between two clauses of the same claim
kind: enhancement
what: two units were the same statement except for one added hypothesis (an "adapted" clause
beside an "as printed" clause). I found the difference by diffing my own text dumps.
why: a reviewer judging "narrower" needs exactly the added or removed binders/hypotheses; the
tool knows both clauses belong to one claim (`corrects: as printed`).
done when: `review show` of a clause that `corrects` another prints the hypotheses added,
removed or changed relative to it (after the reading is locked).
example: clause "with positivity" of `Toy.thm` adds `0 < x →`; show prints "adds: 0 < x".
context (private, will not be published): Lemma/remark pairs with an adaptedness clause.

## `decide` with "narrower" refused without --detail; the brief only mentions it for representation choices
kind: docs
what: `review decide UNIT narrower comparison.md` was refused with "needs --detail". The
documented requirement (REVIEWING.md table, AGENTS.md examples) does not say which verdicts
require `--detail`.
why: batch reviewers waste a round-trip per unit.
done when: REVIEWING.md lists, per verdict, whether `--detail` is required, and `decide --help`
says so.
example: `decide link:thm:x narrower c.md` -> refused; docs should state it.
context (private, will not be published): two narrower verdicts.

## Flag a recorded reading (author's deviations list) that disagrees with the current statement
kind: enhancement
what: the author's deviation list described a threshold `exists N_0` for a bound whose current
Lean statement has `forall N >= 1`; I found the mismatch only by reading both by hand.
why: stale interpretations mislead later reviewers and readers.
done when: the tool can attach a deviation entry to declarations and mark it "statement changed
since this entry" when the declaration's fingerprint changes.
example: entry "Toy.bound read with N >= N0" linked to `Toy.bound`; after the statement drops
N0, the entry is marked stale.
context (private, will not be published): Remark 4.3 Euler clause.
