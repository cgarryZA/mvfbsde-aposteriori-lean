## `review read` joins LaTeX lines, so a `%` comment appears to swallow the rest of the passage
kind: bug
what: The passage text given by `review read` (and `--json`) has the source's newlines replaced by spaces, but LaTeX `%` comments are kept. A comment that in the source ends at its own line (for example a commented-out line break `% \\`) then appears to comment out everything after it on the joined line, so a reader sees terms of a display as removed when they are printed.
why: A reviewer reading only the passage can conclude that a term is not in the printed statement and record a wrong reading (and then a wrong verdict "broader"/"narrower") against a correct Lean statement. The reader has to open the raw source to check.
done when: `review read` either strips `%` comments to end of line before joining lines, or keeps the line breaks in the passage text; a test passage with a commented-out line break inside a display shows the following term as live text.
example: A source passage with lines `a + b` / `% \\` / `+ c \le d` is rendered as `a + b % \\ + c \le d`; it should render as `a + b + c \le d`.
context (private, will not be published): reviewing a lemma's display whose diffusion term follows a commented-out `\\` and `&\quad`.

## Let a definition unit's reading say which claim clause it serves, and record coverage for definitions
kind: enhancement
what: For a definition unit, `decide --coverage full|partial` is phrased for claims. A definition that captures only the conclusion (or one notion used by several claims) has no natural coverage value; I recorded `partial` and explained it in prose.
why: Coverage reported for definition units is ambiguous for the maintainer: `partial` may mean "the definition is incomplete" or "the definition is one ingredient of the claim".
done when: definition units get a coverage vocabulary of their own (for example `object` = the definition states the object the passage defines, `ingredient` = used inside a claim), or the docs say which value to use.
example: A definition `IsBound a b c` naming the inequality of "Lemma 9" (whose hypotheses live in a theorem) is reviewed; the reviewer must choose between `full` and `partial`.
context (private, will not be published): three definition units (a matrix norm, an estimate predicate, an a.s. equality of tuples).

## Show the paper's own identification/norm when reviewing an equality relation
kind: enhancement
what: For a definition unit that is an equivalence relation used in "unique solution" claims, `read` gives the uniqueness statements but not the place where the paper fixes the identification (here a norm defined inside a later proof). I searched the source by hand.
why: Whether a relation compares a boundary value (a component at the last grid time, say) decides whether "at most one solution" is true; the decisive text is often in a proof, not in the claims that name the definition.
done when: `read` for a definition unit can list (or `--query` can find) other passages that define a norm or quotient on the same space, or the reviewer can add a passage to the reading by line range and have it pinned.
example: A paper says "the equation has at most one solution in S" and, in a proof two pages later, "S is a Banach space with the norm max_i E|x_i|^2 + sum_{i<N} E|z_i|^2"; the second passage decides whether z_N is compared.
context (private, will not be published): reviewing the a.s. equality of 4-tuples underlying uniqueness claims.
