## Show the source lines around a passage, with comment lines marked
kind: enhancement
what: `review read` gives a passage's text with LaTeX comments flattened into one line, so a
commented-out line (`%...`) inside a display cannot be told apart from live text without opening
the source file by hand.
why: a reviewer has to know exactly which terms are printed; a commented-out term that looks live
(or the reverse) changes the statement being checked.
done when: `review read --json` either strips comment lines from the passage text or marks them,
and gives the passage's raw line range.
example: a display `a \le b % + c` followed by `+ d` reads as `a \le b % + c + d` in the passage
text; the reader cannot tell whether `+ d` is printed.
context (private, will not be published): Lemma A.3 display contains `%\\ %&\quad` fragments; I
checked tex lines 5450-5490 by hand.

## For a definition unit, list where its arguments' side conditions will come from
kind: enhancement
what: a definition unit that is a bare predicate (an inequality over real parameters) relies on
the claims using it for sign and integrability conditions; `review show` does not say which
hypotheses those claims supply, so a reviewer cannot tell whether a totalised operation
(ofReal clipping, Bochner integral of a non-integrable function) is harmless.
why: the verdict "representation choice, harmless" depends on hypotheses outside the unit.
done when: `review show` for a definition lists the hypotheses (by name, not body) of the
specifications that apply it, so the reviewer can cite them without opening those units.
example: `def Bound (c : R) (f : R -> R) := ofReal c * integral f <= 1` used by
`spec foo : 0 <= c -> Integrable f -> Bound c f`; show the two hypotheses' names on Bound's page.
context (private, will not be published): AprioriTimeErrorBound review; I could not open the
claim units without breaking blindness.
