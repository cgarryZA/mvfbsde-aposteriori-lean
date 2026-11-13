## review show --json is too large to read; offer a compact text view of statement and definitions
kind: enhancement
what: `review show UNIT --json` for one statement was several MB (segment/term maps of every
definition and structure field). I had to write a script to extract each declaration's statement
text and each definition's signature, value and docstring.
why: a reviewer needs the elaborated statement and definitions in readable form; a huge JSON
pushes reviewers to ad hoc scripts, which may drop parts (e.g. structure fields).
done when: `review show UNIT` (text) or a `--compact` flag prints statement text, binders, and
every used definition's signature/value/fields with their sigma-algebra arguments, in a size a
reader can scan.
example: a statement `Toy.Spec.bound` using `Toy.InL2` and `Toy.Solves`: the compact view lists
the statement, then `Toy.InL2` fields in full text, then `Toy.Solves` constructor.
context (private, will not be published): three Section 5.1 statement units; show output was ~1 MB each.

## show drops the sigma-algebra argument of StronglyMeasurable[m] / Measurable[m]
kind: bug
what: field types printed by `show` read `StronglyMeasurable (U t)` where the source says
`StronglyMeasurable[F t] (U t)`; I had to open the source to see the filtration.
why: adaptedness to the right sigma-algebra is often the whole content of a measurability
hypothesis; dropping it can make an adapted condition look like plain measurability.
done when: `show` prints explicit instance arguments of measurability predicates whenever they are
not the ambient instance.
example: `structure Adapted (F : Filtration ℝ m) (U : ℝ → Ω → ℝ) : Prop where meas : ∀ t,
StronglyMeasurable[F t] (U t)` is shown with `[F t]`.
context (private, will not be published): known pitfall, recurred on InM2 and IsItoIntegrand.

## Corrected clause: help the reviewer judge an added hypothesis against what is necessary
kind: enhancement
what: for a clause that adds a hypothesis to correct a printed claim (here a sign condition so a
denominator cannot vanish), I computed by hand the exact parameter range where the printed
formula is defined, to judge whether the added hypothesis is minimal.
why: a correction that is stronger than needed under-claims silently; reviewers should see the
printed clause, the correction, and the gap between them side by side.
done when: `review read/show` of a corrected clause names the clause it corrects and its stated
reason, and the review checklist has an item "is the added hypothesis necessary / minimal?".
example: printed `f(a) = 1/(1+a)` for all real a; corrected clause adds `0 <= a`; checklist asks
whether `a > -1` would suffice.
context (private, will not be published): c_g >= 0 corrections of three Section 5.1 claims.

## Totalised-operation finding hidden until the author stage
kind: enhancement
what: the assessment's `totalised` finding (Bochner integral 0 for non-integrable function) was
only visible in `review author`; I checked the totalisations by hand before.
why: Lean-only mechanical findings (totalised division, integral) are not interpretations and
would guide the comparison step without breaking blindness.
done when: `review show` lists the engine's mechanical findings on the statement (totalised
operations and their positions).
example: `Toy.Spec.mean : ∫ ω, X ω ∂P = 1` shows "Bochner integral, 0 if X not integrable".
context (private, will not be published): Section 5.1 units, mean-of-Y integral.
