## Say which part of a display a definition unit captures
kind: enhancement
what: `review read` for a definition unit gives the whole passage of the claim that uses it
  (a full display with both sides and the surrounding prose), with no indication of which
  sub-expression the definition is meant to formalise. The reviewer has to guess (here: one side
  of an equation) before the reading is locked.
why: a blind reading should be of the object the definition stands for; without a pointer the
  reviewer may read the wrong part, or the whole claim, and the comparison is then off target.
done when: a definition unit's `read` can carry an author-supplied, Lean-free pointer to the
  sub-region (e.g. "left side of display (3)", or a source sub-range), shown before the lock.
example: a definition `Toy.gapAt` used in "Lemma 2: A(n) = B(n) + O(1/n)" formalises only A(n);
  `read` shows the whole lemma.
context (private, will not be published): definition unit for the left side of a displayed
  error identity in the numerical section.

## A compact text form of `review show --json` definitions
kind: enhancement
what: `review show --json` nests each binder's type as a deep math tree with segment ids; the
  definitions a unit uses (and their source text) are only reachable by scripting over the JSON.
  A flat "definitions used: name := body" list per unit, in the JSON and the text output, would
  let a reviewer follow the definitions down without a script.
why: following every used definition to its body is the core of a definition review; burying
  it costs time and invites skipping.
done when: `review show UNIT` prints, for the unit and each definition it uses, the signature
  and body as one-line Lean text (or `lean_source.text`) in a top-level list.
example: a unit `Toy.err` using `Toy.meanSq` and `Toy.step`: the output lists all three bodies
  first, before the structured trees.
context (private, will not be published): I extracted `lean.definitions[].lean_source.text`
  with a short script for the grid-error definition.
