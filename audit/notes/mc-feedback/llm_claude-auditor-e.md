## Review page drops explicit sigma-algebra arguments of measurability predicates
kind: bug
what: The comparison stage prints `Measurable[m] f` and `StronglyMeasurable[m] f` as `Measurable f` / `StronglyMeasurable f`, losing the sigma-algebra. Two predicates that differ only in that argument print identically.
why: Whether a condition is measurability for the full sigma-algebra or adaptedness to a filtration is exactly what a reviewer must check; the reviewer has to leave the protocol and read the source, which the blind protocol otherwise forbids.
done when: `review show` (text and JSON `text` fields) prints the explicit sigma-algebra, e.g. `Measurable[(F t).prod _] f`, whenever it is not the instance.
example: `structure A (F : Filtration ℕ m0) (f : ℕ → Ω → ℝ) where h : ∀ t, Measurable[F t] (f t)` and `structure B ... where h : ∀ t, Measurable (f t)` both show `∀ t, Measurable (f t)`.
context (private, will not be published): two generator predicates (measurability vs adaptedness) in the review of a module of definition units.

## Numerals' types not visible in pretty-printed values
kind: enhancement
what: A value such as `x ^ (1 / 2)` is printed without the type of the exponent; only the source text inside the JSON shows `(1 / 2 : ℝ)`. If the exponent were a natural number, 1/2 = 0 and the definition would be junk.
why: Natural-number division and power elaboration are a classic source of silently wrong definitions; a reviewer cannot tell from the shown statement.
done when: the comparison flags or annotates numeric literals in exponents/divisions with their elaborated type (or warns on `ℕ` division by a literal that evaluates to 0).
example: `def rootNorm (x : ℝ≥0∞) := x ^ (1 / 2)` vs `x ^ (1 / 2 : ℝ)` print the same.
context (private, will not be published): checking a Wasserstein distance definition used by a Lipschitz predicate.

## Constructor and projection units duplicate the whole review
kind: enhancement
what: A structure, its constructor `.mk` and each field projection are separate definition units with identical passages; the reviewer reads, locks, decides and submits each, copying the same reading and comparison.
why: Half the units of a definition-heavy module are mechanical copies; the effort adds no independent evidence and invites copy errors.
done when: `review` offers to review a structure together with its constructor and projections as one unit (or carries the structure's verdict to them with an explicit confirmation), recorded in each report.
example: `structure Pair where fst : ℕ; snd : ℕ` yields units `Pair`, `Pair.mk`, `Pair.fst`, `Pair.snd`, all with the same passage.
context (private, will not be published): 23 units of which 13 were constructors or fields.

## No batch mode for read/lock/decide/submit
kind: enhancement
what: Each step must be run per unit; there is no way to pass a manifest (unit -> reading file, verdict, comparison, detail, coverage).
why: Scripted reviewers write ad-hoc shell loops, which is error prone (e.g. units with non-ASCII names such as `Foo.σ`).
done when: `review lock|decide|submit --manifest FILE` applies a list of steps with the same checks and reports per-unit results.
example: a manifest `[{"unit": "def:Foo", "verdict": "faithful", "comparison": "foo.md", "coverage": "full"}]`.
context (private, will not be published): batch review of a module.

## Help to check that a hand-claimed implication between a definition and the printed text holds
kind: enhancement
what: For a "broader" verdict on a definition, the reviewer argues by hand that the printed condition implies the Lean predicate (e.g. joint measurability implies sectionwise measurability). The tool could let the reviewer state that implication as a Lean proposition to be checked.
why: Turns the reviewer's argument for "broader" into a checked bridge rather than prose.
done when: `review decide --basis checked_bridge` accepts, for definition units, a lemma `printed_form -> lean_predicate` the reviewer names, and the report records it.
example: `lemma joint_implies_sections (h : Measurable (uncurry4 f)) : SectionMeasurable f`.
context (private, will not be published): verdict "broader" on a measurability predicate and the assumption bundling it.
