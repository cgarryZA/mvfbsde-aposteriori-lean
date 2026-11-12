## `review show` drops the sigma-algebra argument of Measurable[m] / StronglyMeasurable[m]
kind: bug
what: The elaborated statement and the definition bodies that `review show` prints write `Measurable f` and `StronglyMeasurable X` where the source says `Measurable[m] f` or `StronglyMeasurable[𝓕 t] X`; the explicit sigma-algebra is lost in the rendering, so a reviewer cannot tell from the page which sigma-algebra a measurability or adaptedness condition uses.
why: Adaptedness is exactly a choice of sigma-algebra; a reviewer judging it from `show` alone would see "measurable" where the Lean says "measurable for F_t", and could pass a wrong condition or flag a right one.
done when: `review show` (text and JSON) prints the explicit instance argument, e.g. `Measurable[(𝓕 t).prod _] f`, whenever it is not the ambient instance.
example: `def IsAdaptedFn (𝓕 : Filtration ℕ m0) (f : ℕ → Ω → ℝ) := ∀ n, Measurable[𝓕 n] (f n)` is shown as `∀ n, Measurable (f n)`.
context (private, will not be published): had to read the source of eleven definitions (generator adaptedness, grid-adapted L^2, grid martingale) to see the sigma-algebras.

## Compare sibling clauses of one claim
kind: enhancement
what: For a claim with several clauses (as printed, with an added hypothesis, a uniform-order version), there is no command that shows the difference between their elaborated statements; I diffed the statement texts with a script.
why: The key question for an "added condition" clause is whether it is the printed clause plus exactly that condition; a structural diff answers it immediately and reliably.
done when: `review show UNIT` (after lock) offers, for each sibling clause of the same claim, a diff of the elaborated statements (binders and hypotheses added, removed or moved), e.g. `--against CLAUSE`.
example: clauses `foo` and `foo_extra` of "Theorem 1": the diff shows exactly one added hypothesis `Extra x →` and no other change; for `foo_uniform` it shows `∃ c` moved before `∀ x`.
context (private, will not be published): three adapted/as-printed pairs and one dependence-order clause.

## A compact text rendering of `show` with definitions
kind: enhancement
what: `review show --json` for a statement with many definitions is about 170 KB (segment-level JSON for every term); the plain-text output does not unfold structure fields of the definitions. I wrote a script to print each definition's signature, body or fields as text.
why: Reviewers read definitions line by line; a compact listing (name, docstring, signature, body or fields with types) is what they need and keeps an agent's context small.
done when: `review show UNIT --definitions text` (or similar) prints every definition used, once, with its fields' types, without the segment JSON.
example: a statement using `structure Good (x : ℕ) : Prop where pos : 0 < x; even : Even x` lists `Good` with `pos : 0 < x` and `even : Even x`.
context (private, will not be published): ten units sharing about sixty definitions.

## Prose claims inside a numbered remark show an empty number
kind: bug
what: `review read` gives `"number": ""` for prose claims that are sentences of a numbered remark; the remark's number appears only on the remark's own claim.
why: Reports and issue drafts then cannot name the claim as "Remark 2.1, last sentence"; the reviewer must find the enclosing environment by hand.
done when: a prose claim inside a numbered environment carries the environment's number (e.g. "Remark 3 (sentence 2)") in `read`, `show` and reports.
example: `\begin{remark} ... First claim. ... Second claim. \end{remark}` numbered Remark 3: its two sentence-claims report number "Remark 3".
context (private, will not be published): the three clauses of Remark 2.1.

## Help with vacuity: show whether a statement's hypotheses are known to be satisfiable
kind: enhancement
what: To check that a statement is not vacuous I had to argue by hand that its hypotheses are jointly satisfiable (an example generator, a driving process with the required covariance, a filtration of the required form). The review page does not show whether the project has a witness theorem for the hypotheses.
why: Vacuity is one of the verdicts; a reviewer would decide it faster and more reliably if the page listed any declaration proving the hypotheses satisfiable (an instance, an example) or said that none exists.
done when: `review show` lists, for the statement's hypotheses, the project's declarations whose type is an existence of data satisfying them (or a declared witness), and says "no witness recorded" otherwise.
example: `theorem t : ∀ x, Good x → Nice x` with `example : ∃ x, Good x` in the project: the page shows the example as a non-vacuity witness.
context (private, will not be published): the well-posedness and remark clauses; I relied on an example module I could not open during the blind steps.
