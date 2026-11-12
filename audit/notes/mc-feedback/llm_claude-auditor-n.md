## Definition units for structures and their constructors/projections duplicate the work
kind: enhancement
what: A structure, its constructor and each projection are separate definition units with the same passages; the reviewer must lock a reading, decide and submit four times for one object.
why: Repetition invites copy-paste readings and verdicts, and makes the queue look larger than the work; a single unit with sub-verdicts per field would be more honest and faster.
done when: `review` offers to review a structure together with its constructor and projections in one unit (or auto-derives the constructor's report from the structure's, with an explicit confirmation).
example: structure `Pair` with fields `fst`, `snd` gives units `def:Pair`, `def:Pair.mk`, `def:Pair.fst`, `def:Pair.snd`, all showing the same passage.
context (private, will not be published): 17 Section 4 units included Trial, Trial.mk, Trial.y0, Trial.z and Trial.Admissible, Trial.Admissible.mk.

## `read` gives no context window around a passage, and no statement numbers for prose claims
kind: enhancement
what: `review read` returns the passage only, with `number` empty for prose claims; the reviewer must open the LaTeX to find the standing assumptions, the notation section and which numbered statement (e.g. a corollary) later uses the definition.
why: Definitions are judged against every use; a definition whose condition comes from a later corollary hypothesis cannot be judged from the passage alone, and reviewers guess equation/statement numbers wrongly.
done when: `read --json` can include (a) the enclosing section heading and preceding/following paragraphs, (b) the numbered statements that cite the same equation label or term, and (c) the printed equation number of a labelled display.
example: a definition `loss` given in prose before `Corollary 5.2`, whose hypothesis "functions of linear growth" constrains the objects; `read def:loss` shows only the prose paragraph.
context (private, will not be published): Trial.Admissible bundles linear growth from the later corollary; I had to locate it in the LaTeX and initially guessed wrong equation numbers.

## `show --json` is very verbose for a terminal reviewer; no compact text view of bodies and fields
kind: enhancement
what: `review show --json` is tens of KB per unit (segment/term trees); structure fields are only inside nested JSON. I wrote a script to print name, signature, body and field types.
why: A reviewer needs the elaborated body and the field types at a glance; a compact mode avoids ad-hoc scripts that may drop information.
done when: `review show UNIT --format text` (or `--compact`) prints each declaration's signature, body, and for structures every field with its type, and for each Measurable/StronglyMeasurable the explicit sigma-algebra.
example: `structure Good (f : A -> B) : Prop where meas : Measurable f` printed as `field meas : Measurable[instA, instB] f`.
context (private, will not be published): reviewing 17 Section 4 definitions; also needed to read one source declaration to confirm the sigma-algebra of `Measurable`.

## Verdict for a definition that drops a condition from the paper's object is under-specified
kind: docs
what: REVIEWING.md defines broader/narrower for statements; for a type or set definition that omits a condition the paper puts on its elements (e.g. measurability), and for one that bundles a condition from another statement, it is unclear whether to use broader, narrower, or representation choice.
why: Different reviewers will classify the same pattern differently, and the maintainer cannot aggregate.
done when: REVIEWING.md has a short section with examples: a carrier type without the paper's invariant (broader, instantiation = subtype), a predicate bundling a later hypothesis (narrower against the linked passage), a totalised function (representation choice).
example: paper: "a measurable map h : R -> R"; Lean: `structure Cand where h : R -> R` plus a separate `Cand.Good` with measurability and boundedness.
context (private, will not be published): Trial (no measurability), trialFamily, Trial.Admissible (measurability + linear growth from the corollary).
