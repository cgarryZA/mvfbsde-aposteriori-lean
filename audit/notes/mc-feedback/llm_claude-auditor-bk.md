## `review lock` refuses a unit whose passages were read under a sibling unit
kind: enhancement
what: Several units shared one passage verbatim (variants of one claim). Reading the passage
  through one unit did not count for the others: `lock` was refused with "this needs step
  'read'" until `review read` was run on each unit separately.
why: A reviewer batching variants must run a no-op read for each; the refusal message does not
  say the passage is identical to one already read, which would help the reviewer confirm the
  variants differ only in the Lean.
done when: `lock` on a unit whose passages (by digest) the reviewer has read through another unit
  either succeeds, or the refusal names the identical passage and the one command to run.
example: units spec:Toy.thm_bound_a and spec:Toy.thm_bound_b both map to "Theorem 2.5"; after
  `review read spec:Toy.thm_bound_a`, `review lock spec:Toy.thm_bound_b reading.md` is refused.
context (private, will not be published): twelve variants of three claims (driver readings x
  adaptedness), four per passage.

## Show the textual difference between variant units of one claim
kind: enhancement
what: To compare four clauses of one claim I diffed their elaborated statements by hand (a
  script normalising whitespace and diffing). `review show` could offer a diff of the locked
  statement against the other clauses of the same claim the reviewer has locked.
why: Variant clauses (with/without a hypothesis, one quantifier moved) differ in a line or two
  of a long statement; a diff makes the review of each variant exact and quick.
done when: `review show UNIT --diff-against OTHER_UNIT` (or a field in --json) prints the
  hypothesis/quantifier difference of two locked statements of the same claim.
example: Toy.bound and Toy.bound_adapted differ only by an extra premise `IsAdapted F f`.
context (private, will not be published): Theorem 3.2 / Remark 3.1 / an equivalence sentence,
  each in four variants.

## Export file name with a reviewer id containing ':'
kind: docs
what: Briefs ask for `<name>.json`; with reviewer ids like `llm:model` the file name contains a
  colon, which some file systems and tools reject. The docs do not say which form to use.
why: Exports are passed between agents and committed; a portable default avoids copies.
done when: `review export` without --out writes a portable default name (':' replaced) and the
  docs show it.
example: `MACHINECHECKED_REVIEWER=llm:toy-reviewer machinechecked review export` writes
  `llm_toy-reviewer.json`.
context (private, will not be published): wrote both forms.
