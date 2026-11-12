## `review show` drops the sigma-algebra argument in structure-field types
kind: bug
what: In the `structure.fields[].type.text` rendering of `review show --json` (and in the definitions list), a field `adapted : ∀ i, StronglyMeasurable[𝓕 (t i)] (U i)` is printed as `StronglyMeasurable (U i)`, losing the explicit measurable-space argument. Definitions with a body show `lean_source`, but structures (inductives) have none, so the reviewer cannot see the sigma-algebra without opening the source file.
why: Adaptedness to a sub-sigma-algebra is often the whole content of a measurability condition; a reviewer who sees only `StronglyMeasurable (U i)` would read it as measurability for the ambient sigma-algebra and could accept or reject a definition wrongly.
done when: field types print explicit `[m]` arguments (pp.explicit for instance-implicit-overridden binders), and structures carry `lean_source` like defs do.
example: `structure Adapted (F : ℕ → MeasurableSpace Ω) (U : ℕ → Ω → ℝ) : Prop where meas : ∀ i, Measurable[F i] (U i)` renders as `meas : ∀ i, Measurable (U i)`.
context (private, will not be published): definition units InSN, IsGridMartingale, Sources.Admissible; I read the declarations in the shared review directory's sources to see the sigma-algebra.

## Structure constructor and field-projection units duplicate the structure's review
kind: enhancement
what: Each constructor (`Foo.mk`) and each field projection (`Foo.x`) is a separate review unit with the same passages as the structure, so a 4-field structure costs 6 full read/lock/show/decide/author/submit cycles for one judgement.
why: Reviewers either repeat the same text six times or are tempted to skip units; the extra units add no independent evidence.
done when: the queue groups a structure with its constructor and projections into one unit (or lets one decision cover them, recorded per declaration).
example: `structure Pair where a : ℕ; b : ℕ` yields units `Pair`, `Pair.mk`, `Pair.a`, `Pair.b`, all citing the same "Definition 1" passage.
context (private, will not be published): Tuple (6 units), Sources (6), InSN/SolvesScheme/SolvesLambda/Admissible constructors.

## No batch mode for the review protocol
kind: enhancement
what: Each step must be run per unit; with 28 units I scripted loops over `read`, `lock`, `show`, `decide`, `author`, `submit` and wrote my own extractor to turn `show --json` into readable source text.
why: Batch reviewers (scripts, agents) all reimplement the same loop and the same JSON flattening; a mistake there (wrong file for a unit) would silently attach a reading to the wrong unit.
done when: `review lock/decide/submit` accept a manifest (unit -> file, verdict, coverage), and `review show --format text` prints declarations, fields with full types and `lean_source` compactly.
example: a manifest `{"def:Foo": {"reading": "foo.md"}, "def:Bar": {"reading": "bar.md"}}` passed to `review lock --manifest`.
context (private, will not be published): 28 definition units of one review assignment.

## Hand search for unused components (an index that enters no passage)
kind: enhancement
what: To judge that dropping a component (a value at the last grid index) is harmless, I grepped the whole paper source for any use of that symbol.
why: "this component enters no statement" is a recurring justification for a representation choice; a tool that lists every passage mentioning a symbol would make it checkable and recorded.
done when: `review read` (or a query) can list the passages of the paper that mention a given symbol pattern, and a detail file can cite that result.
example: checking that `u_K` never appears where `u_0..u_{K-1}` are used, in a paper with `\sum_{k=0}^{K-1}` everywhere.
context (private, will not be published): Z_N dropped by the Tuple structure.
