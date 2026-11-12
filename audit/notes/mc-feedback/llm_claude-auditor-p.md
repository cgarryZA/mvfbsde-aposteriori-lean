## `review show --json` is too large to read; offer a compact text view of definitions
kind: enhancement
what: `review show UNIT --json` for a statement with ~80 definitions is 4-6 MB, almost all
token segments ("exact") of every definition; a reviewer has to write a script to extract
each definition's docstring, signature, value and structure fields as plain text.
why: the comparison step is about reading definitions; a reviewer that cannot read them in
one pass either skips them or works around the tool with ad-hoc scripts.
done when: `review show UNIT --format text` (or `--json --compact`) prints, per definition,
name, kind, docstring, elaborated signature, body or structure fields, without segment data,
and stays a small multiple of the source size.
example: a unit `spec:Demo.bound` using 60 definitions `Demo.norm`, `Demo.Space`... prints
one block per definition: "Demo.norm : def\n  doc ...\n  := fun x => ..." .
context (private, will not be published): five Section 4 units; I wrote a Python filter over
the JSON to read the definitions.

## Show the source sigma-algebra of `Measurable[m]` / `StronglyMeasurable[m]` in `review show`
kind: bug
what: the elaborated statement text printed by `review show` drops the explicit measurable-space
argument (`StronglyMeasurable[m] f` appears as `StronglyMeasurable f`), so adaptedness
conditions look like plain measurability; the reviewer must open the source file to see the
sigma-algebra.
why: adaptedness to a filtration is often the whole content of a hypothesis; hiding the
sigma-algebra can make a reviewer accept a wrong filtration or miss one.
done when: `review show` prints the `[m]` argument whenever it is not the ambient instance.
example: `structure Adapted (F : Filtration ...) (U : ...) : Prop where meas : forall t,
StronglyMeasurable[F t] (U t)` is shown as `StronglyMeasurable (U t)`.
context (private, will not be published): `InM2`, `MemL2At`, `IsGridMartingale` in this
project; the orchestrator warned of it and I checked the sources by hand.

## Let a reviewer see the witness model of a refutation after the verdict, with its class
kind: enhancement
what: for a refuted clause the reviewer must judge whether the refutation is of the printed
claim; when the Lean hypotheses are weaker than the paper's (no completeness, weaker
measurability) this depends on the class of the witness model, which `review show` and
`review author` do not report. There is no field linking a refutation to lemmas stating that
its witness satisfies the paper's stronger standing assumptions.
why: a refutation of a statement broader than the paper's may refute only the encoding; the
tool should make it checkable that the witness lies in the paper's class.
done when: a refutation can declare "witness class" lemmas (e.g. completeness, joint
measurability) and `review show`/`author` list them with their statements; a refutation of a
spec whose hypotheses were reviewed as broader without such lemmas is flagged.
example: `Spec.bound` is refuted on a non-complete space; `refute_witness_complete :
IsComplete P0` is shown next to the refutation.
context (private, will not be published): reliable_T and a_posterior_conts; I argued transfer
by hand (the failure is model-independent) instead of from Lean.

## Check that a quantity in an inequality ignores components the other side uses
kind: enhancement
what: the decisive defect here (an error functional that never reads the terminal value of the
approximation, while the estimator it is meant to bound does) was found by reading; a simple
automated check would have flagged it: for each argument of a bound "A(u) <= C (... + B(u))",
report components of u that A depends on and B does not (dependency analysis on the
definitions, or a Lean lemma `B (update u k x) = B u`).
why: reliability/efficiency bounds fail exactly when one side is blind to a component; this is
a frequent off-by-one in index ranges of papers.
done when: `review show` (or an inspect query) lists, for an inequality between two functionals
of the same object, the components read by one side only.
example: `err u = sup_{i<N} |x i - u i|`, `est u = |u N - g| + ...`; the check reports
"est reads u N; err does not".
context (private, will not be published): ERR versus E_pi in Theorem 4.2.
