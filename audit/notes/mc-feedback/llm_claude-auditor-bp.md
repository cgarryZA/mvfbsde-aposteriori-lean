## `review show` does not expand definitions from dependency libraries
kind: enhancement
what: When a unit's Lean uses a definition from a non-Mathlib dependency (for instance a filtration
augmentation operator or a simple-predictable-process type), `review show` prints its name but not its
body, so the reviewer cannot check what it means and must rely on the name.
why: A verdict on a definition that rests on an unseen definition is weaker than it looks; the reviewer
cannot open the dependency's sources under the blindness rules.
done when: `review show` expands (or offers `--expand NAME` for) every non-Mathlib constant a unit uses,
down to Mathlib, or lists those it did not expand as "not shown" so the report records the gap.
example: a unit `Toy.SolvesEq` uses `OtherLib.aug F P`; show prints `OtherLib.aug (rawF t) m0 P` and nothing
about `aug`.
context (private, will not be published): Section 4 solution and setting definitions use an augmentation and
an Ito simple-process type from an external stochastic-calculus library.

## Check the journal printing of a display from the PDF during a review
kind: enhancement
what: To compare a parenthesis in a display between two printings I had to render a PDF page to an image
by hand (text extraction loses the parentheses).
why: Printing differences that change a statement's meaning (an unclosed or misplaced parenthesis) are
exactly what a reviewer must judge; the tool knows both versions.
done when: `review read UNIT --context` can show the passage's region of a second printing (an image crop of
the PDF page) beside the LaTeX.
example: Lemma 3's bound `lambda(a - b + c|^2` in version 1 and `lambda(a - b + c)|^2` in version 2.
context (private, will not be published): the drift term of Proposition 2.1 in arXiv v3 vs the journal.

## Show where a definition's universally quantified objects sit relative to its parameters
kind: enhancement
what: For a predicate taking a constant C as a parameter and quantifying over dimensions, spaces and
generators inside, the uniformity of C is easy to miss; I had to read the body to see that C is chosen
before everything else.
why: Constant dependence (what C may depend on) is a frequent source of a statement being stronger than
printed.
done when: `review show` summarises, for each parameter of a definition, which bound variables of the body
it is chosen before (e.g. "C: before d, Omega, P, F, gen; N0: after them").
example: `def Unif (C : R) : Prop := forall d (S : Setting d) (g : Gen S), exists N0, Bound S g N0 C`.
context (private, will not be published): the uniform stability predicate of Proposition 2.1.
