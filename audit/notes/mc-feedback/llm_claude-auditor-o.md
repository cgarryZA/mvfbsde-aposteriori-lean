## `review show` should print the σ-algebra of `Measurable` and the instance it resolves to
kind: enhancement
what: `review show` prints `Measurable f` with no σ-algebra, so a reviewer cannot tell whether
the default instance (e.g. Borel on a Euclidean space) or an explicit sub-σ-algebra is meant,
and must open the source file, which also exposes neighbouring declarations.
why: Measurability against the wrong σ-algebra is a classic silent mismatch; opening source
files breaks the blindness the protocol is built to keep.
done when: `show` prints `Measurable[inst] f` or `Measurable[m] f` with the instance named
(e.g. `borel (EuclideanSpace ℝ (Fin n))`), and the abbreviations of the types involved.
example: `structure Foo.Good (f : Vec n → Vec m) : Prop where meas : Measurable f` shows as
`Measurable f`; it should show `Measurable[borel (Vec n), borel (Vec m)] f` with
`Vec n := EuclideanSpace ℝ (Fin n)`.
context (private, will not be published): reviewing the measurability predicate on Deep BSDE
trial functions; I read the source lines to confirm Borel.

## `show` should expand type abbreviations used in a definition's fields
kind: enhancement
what: `show` gave `Vec n`, `Mat m d` without their bodies; I grepped the sources for them.
why: Whether a matrix type carries the Frobenius or operator norm, or which σ-algebra it has,
decides whether a norm or measurability condition matches the paper.
done when: `show --json` includes the bodies of `abbrev`s that occur in the unit's types.
example: `abbrev Mat k l := EuclideanSpace ℝ (Fin k × Fin l)` appears in a field type; `show`
lists it under `definitions`.
context (private, will not be published): Trial and Admissible fields use Vec/Mat.

## A definition unit's reading should be told which conditions printed in the passages belong to it
kind: enhancement
what: `read` for a predicate gave every passage of four claims, including a corollary's extra
hypothesis (linear growth). Blind, I could not know whether the predicate was meant to carry
it; the declaration's doc string (which says what it is meant to be) is withheld until `show`.
why: A reviewer writes the reading against the wrong target, and a missing condition can be
judged either "faithful" (to a narrower notion) or "broader" (as the corollary's hypothesis).
done when: the read stage can show, without the Lean, the author's one-line intent of the
definition (e.g. "the measurability of trial functions"), or the queue records which printed
condition the definition is meant to render, and the comparison stage then flags conditions of
the passages that no linked declaration renders.
example: passages: "Let f be measurable. ... Corollary: if f is bounded then ..."; predicate
`Good f := Measurable f`. Is `Good` the corollary's hypothesis (then broader) or "f
measurable" (then faithful)?
context (private, will not be published): Trial.Admissible vs Corollary 4.3's linear growth.
