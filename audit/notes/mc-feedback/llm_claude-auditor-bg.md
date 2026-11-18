## Pretty-printed definition values hide the type of numeric literals
kind: enhancement
what: `review show` prints a definition body such as `(∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2)` without the elaborated type of the literal `1 / 2`; whether it is a real exponent or natural-number division (which is 0) decides the meaning, and only the raw `lean_source` in the JSON showed `(1 / 2 : ℝ)`.
why: a reviewer cannot tell a square root from a constant 1 without digging into JSON; a natural-number 1/2 would silently change a Lipschitz hypothesis.
done when: the text and JSON displays annotate numeric literals in exponents/divisions with their elaborated type when it is not obvious, or flag `Nat` division of literals that evaluates to 0, in the list of totalised operations.
example: `def dist (a b : ℝ≥0∞) := (a + b) ^ (1 / 2)` shown as `^ (1 / 2)`; the reader should show `^ (1 / 2 : ℝ)` or warn "1 / 2 : ℕ = 0".
context (private, will not be published): checking a Wasserstein distance definition used by the Lipschitz hypothesis.

## Flag where a quantified "given" datum moves after an existential constant in a refutation target
kind: enhancement
what: for a clause that is refuted, a reviewer has to check by hand whether any universally quantified object that the paper treats as given data (here a driving process) sits after the existential constants, which makes the refuted proposition stronger than the printed claim. The review page could list, for a refuted proposition, the universally quantified variables that come after each existential, so the reviewer can check each against the paper's quantifier order.
why: a refutation whose counterexample chooses data after the constants may refute a straw man; the quantifier position is easy to miss among many binders.
done when: `review show` lists for each `∃` the `∀`-bound variables that follow it, and for a refuted clause asks the reviewer to confirm that each is allowed by the printed order; step 3's scope shows whether the counterexample's choice of each depends on the constants.
example: `∀ data, ∃ C, ∀ N, ∀ W, P(C, N, W)` vs printed "given W, there is C such that for all N": show "W after C".
context (private, will not be published): a nonuniform-grid reliability clause where the driver is quantified after the constant and mesh bound.

## A unit's reading note about "reveals" is confusing
kind: docs
what: `review read --json` reports `review.reveals: [def:...IsAdapted]` and `show` then warns that the Lean of that definition is shown without its reading locked. It is not documented how to lock the reading of a definition that several statement units reveal before the first `show`, or whether a `--with` lock suffices.
why: reviewers who review only statements cannot tell whether to stop and lock the definition first.
done when: REVIEWING.md / AGENTS.md say what `reveals` means and how to lock the revealed definitions with `--with` before `show`.
example: units `spec:Toy.thm_a` and `spec:Toy.thm_b` both reveal `def:Toy.IsNice`.
context (private, will not be published): nine statement units all revealing the adaptedness definition.
