## Definition-unit read should include the paper's definitions of the notation its passages use
kind: enhancement
what: `review read` for a definition unit returns only the passages of claims that use the definition. The paper's own definition of the space or object being formalised (a notation paragraph, the displayed equation it solves, the standing assumption giving the coefficients' domain) is not returned, so the reviewer greps the source by hand.
why: a definition is judged against its definition in the paper, not against the theorems that use it; without that passage the reading can miss the printed sense.
done when: `review read` on a definition unit lists the passages that define each notation the using passages cite (by \eqref/\ref and macro), marked as context.
example: unit `def:Toy.Solution` is used by "Theorem 3 (let u in H be the solution of (1.2))"; read shows Theorem 3 but not the line defining H or display (1.2).
context (private, will not be published): reviewing the continuous-time solution notion; M^2 is defined in notation l.806, the equation at l.354, coefficient domain in (H.1). Probably the same as upstream #69.

## `review author --json` buries the unit's own account under all neighbouring claims' review records
kind: enhancement
what: for a definition unit with no account of its own, `author --json` returns the review records of every claim and definition the using claims depend on (thousands of lines) and no plain statement that the unit itself has no author account.
why: the reviewer has to dig to learn that there is nothing to disagree with.
done when: the output begins with the unit's own account (or "no author account for this unit") and puts related records under a separate key.
example: `author def:Toy.Solution --json` prints records of `Toy.Assumption`, `Toy.Setting`, ... before saying nothing about `Toy.Solution`.
context (private, will not be published): this unit's author stage.
