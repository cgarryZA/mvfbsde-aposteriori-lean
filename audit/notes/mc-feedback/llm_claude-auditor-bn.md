## Show the exponent and literal types in a displayed statement
kind: enhancement
what: `review show` prints `|t - s| ^ (1 / 2)` without saying whether the exponent is a real or
a natural number. I had to infer it from the totalisation note ("division in R: x / 0 = 0")
attached to `1 / 2`. With a natural-number exponent `1 / 2 = 0` and the hypothesis would be
trivial.
why: a numeral exponent defaulting to N is a classic way for a Hölder or rate hypothesis to
become vacuous or a conclusion to become trivial; the reviewer must be able to see the type.
done when: the statement view marks the type of every numeric literal and of each `^` (Monoid
power vs real power), or flags `x ^ (a / b)` with a natural exponent that evaluates to 0 or 1.
example: `theorem Toy.holder (f : R -> R) (h : forall s t, |f t - f s| <= |t - s| ^ (1 / 2)) : ...`
— shown today without the exponent's type.
context (private, will not be published): Remark 4.1 decoupling-field unit.

## Offer "faithful to the correction" visibly before decide, per unit
kind: enhancement
what: The help says this verdict is offered only for a correction clause, but `review show`
does not say whether the unit is a correction (that is revealed only by `review author`). I
recorded "narrower" for a clause that the inventory files as a correction (it omits a printed
conjunct that is false), and "faithful to the correction" for another, without knowing which
ones qualified.
why: the reviewer's choice between a problem verdict and the correction verdict should not
depend on guessing; a misfiled "narrower" creates a defect draft for something that is an
agreed correction.
done when: `review show --json` states for each unit whether its clause corrects a printed
clause (naming the printed clause by its place, without the author's reason), so the reviewer
can choose the correction verdict knowingly.
example: synthetic paper Theorem 3 prints "A and B"; clause 2 states only "A" as a correction.
`show` should say "clause 2 corrects clause 1 (as printed)".
context (private, will not be published): Theorem 4.2 whole statement and its constant-dependence
clause.

## A shared-preamble mechanism for readings of units with one setting
kind: enhancement
what: 13 units shared one long setting (probability space, assumptions, quantities); I wrote it
once and concatenated it into each reading and comparison file by hand.
why: repeated text bloats reports and diverges when edited; the reviewer reads a setting once.
done when: `review lock`/`decide` accept a shared section file referenced from several units
(locked with the first of them), and the report stores it once.
example: Toy paper Section 2 defines a setting used by Theorems 2.1-2.4; one preamble file is
locked and cited by all four readings.
context (private, will not be published): Section 4 units of this review.

## Check that a quantity reads the endpoint values it is compared with
kind: enhancement
what: I found by hand that one printed inequality bounds an estimator that reads the
approximation at the final grid point by an error quantity that never reads it, so the
inequality fails by moving that one value. A tool could list, for each side of an inequality
between functionals of the same argument, which components of the argument each side reads.
why: an inequality "A(u) <= C B(u) + const" over all u fails when A depends on a component of u
that B ignores; detecting it is mechanical from the definitions.
done when: `review show` (or `inspect`) lists, for each functional of the trial argument in a
bound, the argument components it reads (by index ranges), and flags components read by the
bounded side only.
example: Toy: `E(u) = |u_N - 1|`, `Err(u) = max_{i<N} |u_i|`; claim `E(u) <= C Err(u)` — flagged:
`u_N` read by E only.
context (private, will not be published): Theorem 4.2's (4.reliable_T) with ERR.
