## Record and check what a refutation's counterexample fixes before each threshold
kind: enhancement
what: A `refute` mark is accepted whenever the theorem's type is the negation of the spec. Nothing records, or checks, that the counterexample keeps fixed every object the statement quantifies before an existential threshold (e.g. one space for all `N ≥ N₀`), nor in which class of models (completeness, right-continuity, joint measurability) it lies. The author had to state these facts in a separate "setting" theorem and in prose.
why: A negation in a wider formal class than the paper's (e.g. a non-right-continuous filtration) refutes the Lean encoding, not the printed claim; reviewers need to see which side conditions the counterexample meets and which quantified objects it holds fixed.
done when: A clause can name, beside `refute`, an "admissibility" theorem whose type MachineChecked shows to the reviewer next to the refutation, and the reader displays "refuted in class X" with that theorem's statement.
example: Synthetic: `def P : Prop := ∀ (S : Space), Regular S → ∃ n₀, ∀ n ≥ n₀, Q S n`; refutation `¬ P` built on one `S₀`, with `admissible : Regular' S₀ ∧ Complete S₀` shown beside it.
context (private, will not be published): refutations of printed statements on the Wiener space with a prime-grid coefficient; admissibility collected in `printed_refutations_setting`.

## Show which refutations are kept in a weaker class beside a stronger one
kind: enhancement
what: Several clauses now have two negation theorems (one in the formal class, older; one in the paper's class, marked `refute`). Only the marked one is reported; the other is invisible to the reader and to `check`.
why: Auditors want to see that the older, weaker counterexample is superseded, not silently competing.
done when: `check` lists unmarked negation theorems of a clause's spec as "additional negations (not the mark)".
example: Synthetic: spec `Foo`; theorems `foo_toy : ¬ Foo` and `foo_real : ¬ Foo`, only `foo_real` in `refute`.
context (private, will not be published): coin-space refutations in Section2Refutations/Section3 kept beside the Wiener-space ones.
