## `review show` drops the explicit σ-algebra of measurability in rendered field types
kind: bug
what: For a structure whose field is `StronglyMeasurable[m] (U i)` (or `Measurable[m] f`), the
constructor signature printed by `review show --json` reads `StronglyMeasurable (U i)`: the
σ-algebra argument given with the bracket syntax is lost, so the field looks like measurability
for the ambient σ-algebra. A reviewer has to open the Lean source to see which σ-algebra it is,
which the blind protocol otherwise forbids.
why: Adaptedness (measurability for a sub-σ-algebra) is exactly the kind of condition a
reviewer must check; showing the ambient one silently changes the meaning of the definition.
done when: `show` prints `StronglyMeasurable[m] (U i)` (or the explicit
`@StronglyMeasurable _ _ _ m (U i)`) whenever the instance argument is not the one inferred.
example: `structure IsAdaptedSeq (P : Measure Ω) (F : ℕ → MeasurableSpace Ω) (U : ℕ → Ω → ℝ) :
Prop where adapted : ∀ i, StronglyMeasurable[F i] (U i)`; `show` renders the constructor as
`(∀ i, StronglyMeasurable (U i)) → IsAdaptedSeq P F U`.
context (private, will not be published): definition units for grid martingales; I read the
one declaration's source after locking, as instructed.

## `review show` gives no source text for a structure unit
kind: bug
what: For a definition unit that is a `structure` (a Prop-valued predicate with fields), the
declaration's `lean_source` is empty and no field list is given; only the constructor unit
shows the fields (as a curried signature, without field names). For a `def`, `lean_source`
holds the declaration text.
why: The reviewer judges a structure by its fields; their names and exact types (with
σ-algebras, see the item above) are the definition. Reading them only through the `.mk`
signature is error-prone.
done when: `show` of a structure unit includes its declaration text, or a `fields` list (name,
type as elaborated, with explicit instance arguments where not inferred).
example: `structure IsBounded (f : ℕ → ℝ) : Prop where bound : ∃ C, ∀ n, |f n| ≤ C`; `show
def:IsBounded` returns `lean_source: null`.
context (private, will not be published): the grid-martingale and driving-martingale
structures.

## Mark the passage that defines a notion among the passages that use it
kind: enhancement
what: `review read` of a definition unit returns every passage of every claim that names the
definition (17 passages, several of 2-3 thousand characters, for the type of real vectors). The
passage that actually defines the notion (a notation paragraph) is not singled out from those
that merely use it.
why: For basic objects the reviewer must find the defining sentence by hand in a long list; a
flag would make readings of the many small definition units faster and more uniform, while
keeping the uses available to check fit.
done when: each passage in `read --json` for a definition unit carries a role (`defines` /
`uses`), and the human output lists the defining passages first.
example: unit `def:Foo.stepSize`; passages: "Notation: h = T/N" (defines) and Theorem 2.1,
Lemma 3.4 (use h).
context (private, will not be published): 24 definition units of the basic modules.

## Batch decide / submit from a manifest
kind: enhancement
what: Reviewing many small definition units means running `decide` and `submit` once per unit
with a verdict, a comparison file, an optional detail file, coverage and basis; I scripted a
loop by hand.
why: Reviewers of a formalisation's basic layer face dozens of units; a manifest keeps the
protocol (each unit still needs its lock and show first) and removes shell scripting errors.
done when: `review decide --manifest FILE` (and `submit --manifest FILE`) reads a JSON list of
{unit, verdict, comparison, detail, coverage, basis} and applies each with the usual refusals,
reporting per unit.
example: a manifest with `def:Foo.Vec` faithful and `def:Foo.Mat` "faithful with representation
choices" with its detail file.
context (private, will not be published): 24 units, looped in bash.

## Constructor units duplicate their structure's review
kind: enhancement
what: A structure `Foo` and its constructor `Foo.mk` are separate units in the queue with the
same passages; the reviewer writes two readings, two comparisons and two verdicts that say the
same thing.
why: Duplicated work, and a risk that the two verdicts diverge for no mathematical reason.
done when: the queue offers `Foo.mk` (and field projections) as part of the unit `Foo`, or
`decide` on `Foo` can record the same verdict for its constructor and projections in one step.
example: `def:Foo.IsMart` and `def:Foo.IsMart.mk`.
context (private, will not be published): two structures with constructors in my units.

## Surface the author's written account of a definition in `review author`
kind: enhancement
what: `review author` returned no author review for any of my definition units, although the
project keeps an author's table of deviations from the printed text, with a row for most of
them. I had to open that file and match rows to units by hand.
why: Step 3 of the protocol is to compare with the author's account; if it lives in a project
file the tool does not know, the step is empty and the comparison is done off the record.
done when: a project can declare (in its configuration) a file of per-declaration accounts, and
`review author` shows the rows that name the unit's declaration.
example: a table row "`stepSize T N = T / N` ... N = 0 gives 0" shown in `review author
def:Foo.stepSize`.
context (private, will not be published): audit/READINGS.md rows for the basic definitions.

## Help check that a discrete representation of a continuous-time object is exact
kind: enhancement
what: Twice I had to argue by hand whether representing a process on [0,T] by its grid values
loses a condition of the paper: for the driving noise it does not (every grid martingale is the
grid restriction of a continuous-time one), for a piecewise-constant martingale it does (the
continuous-time property constrains conditional expectations between grid times). Nothing in
the review page prompts this question.
why: "Only grid values enter" is a common justification in formalisations of discrete schemes,
and it is not always sufficient; a checklist item would make reviewers and authors address it.
done when: the definition checklist has an item "representation: does every object of the paper
give one of the Lean, and every Lean object come from one of the paper?" with a field for the
argument, kept in the report.
example: paper: "M is a martingale on [0,1], constant on [0,1/2) and [1/2,1]"; Lean: "E[M_1 |
F_0] = M_0". The Lean admits M with E[M_1 | F_{1/4}] ≠ M_0.
context (private, will not be published): grid martingale vs driving martingale units.
