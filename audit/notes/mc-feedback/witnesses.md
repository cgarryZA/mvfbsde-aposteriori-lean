## Check that a witness's type matches the proposition's hypotheses
kind: enhancement
what: A clause's `witness` is accepted as soon as the named theorem exists and uses only the allowed axioms. Nothing compares its type with the hypotheses of the proposition: a witness of a weaker conjunction, of another instance's hypotheses, or of `True` discharges the obligation. I had to keep each witness's conjunction in step with the proposition by hand (27 times).
why: The witness obligation exists to show a statement is not vacuous; an unchecked witness only shows that some theorem was written.
done when: `check` instantiates the proposition's leading binders with the witness's chosen values (or asks the author to name them) and verifies that each hypothesis is a conjunct of the witness's type, reporting the hypotheses not covered.
example: Spec `def foo : Prop := ∀ n : ℕ, 0 < n → Even n → P n`; witness `theorem foo_hypotheses : 0 < 2` is accepted although `Even 2` is not shown.
context (private, will not be published): witnesses for Sections 2, 3 and Lemma A.2.

## Record what a witness's instance covers (quantifier coverage)
kind: enhancement
what: For statements "∃ N₀, ∀ N ≥ N₀, ∀ driver …", a witness must say whether it covers every N (hence every N₀) or a single N. There is no field for this; I wrote it in docstrings.
why: A witness at a single N does not exclude vacuity for the N₀ the proof picks; reviewers need to see the coverage.
done when: a clause's witness can carry a coverage note (e.g. `covers: ["N ≥ 1", "λ ∈ [0,1]"]`) shown in the reader, or `check` reads the universal binders the witness keeps.
example: `theorem bar_hypotheses : ∀ N ≥ 1, Hyp N` versus `theorem bar_hypotheses : Hyp 5`.
context (private, will not be published): Section 2/3 witnesses quantify over every N ≥ 1 and every λ ∈ [0,1].

## Partial witnesses for hypotheses behind an expensive premise
kind: enhancement
what: Some propositions have a premise (e.g. "the system is uniquely solvable for all data") whose witness needs a whole theorem. There is no way to record a witness of the other hypotheses while marking the premise as open.
why: Without it the obligation stays fully open and the cheap hypotheses are not shown jointly satisfiable either.
done when: a clause can name a partial witness and the hypotheses it leaves open; `check` keeps the obligation open for those only.
example: `∀ x, A x → (∀ y, B x y) → C x`, witness shows `A 0` and leaves `∀ y, B 0 y` open.
context (private, will not be published): continuation step and λ = 1 implication of Section 2 skipped.

## Local instance capture inside an existential over a structure
kind: docs
what: Inside `∃ m : MeasurableSpace α, …`, `inferInstance` and instance arguments for `α` resolve to the bound `m`, not the ambient instance. A statement written with `inferInstance` silently means something else.
why: A proposition can say other than intended without any error; a `totalised`-style warning for binders of class type would help reviewers.
done when: `check` warns when a proposition binds a variable of a class type and later uses an instance argument of that class resolved to the bound variable.
example: `∃ m : MeasurableSpace Bool, m ≤ (inferInstance : MeasurableSpace Bool)` is `m ≤ m`.
context (private, will not be published): hit while writing the Remark 2.1 witness; the specs themselves name the ambient σ-algebra explicitly and are unaffected.
