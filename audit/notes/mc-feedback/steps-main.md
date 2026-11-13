## Record a verdict for each printed proof step
kind: enhancement
what: Claims scoped `proof-step` are counted as out of scope and have no place for a reading's
  verdict. A reader who checks a printed step can only write a free-form file outside the review
  files. The verdict would be "holds", "holds with a gap" (with the correct justification),
  "false" (with a counterexample) or "true only under an unstated assumption" (naming it).
why: Proof steps are where an audit finds gaps and the assumptions the paper uses but never
  states. Without a recorded verdict, `check` cannot report how many steps were read, which are
  false, or which depend on an assumption missing from the statement, and the findings drift
  away from the inventory.
done when: A step claim can carry a verdict, a reason and an optional link to a declaration,
  `check` prints counts per verdict for the steps, and a false or dependent step is listed with
  its statement.
example: Theorem 1's proof has steps `toy:thm1-step1` ("the cross terms vanish") and
  `toy:thm1-step2`. A reader records step1 as "depends: the integrand is adapted" and step2 as
  "holds". `check` then shows "Theorem 1: 2 steps read, 1 depends on an unstated assumption".
context (private, will not be published): reading 75 printed proof steps of Sections 2–4 and
  the appendix; the verdicts went into a markdown table under audit/reviews/proof-steps/.

## Link each proof step to the statement whose proof it belongs to
kind: enhancement
what: A step claim in the inventory carries a location and a title, but no field naming the
  statement it helps prove. The reader has to infer it from line numbers. Several steps also
  share one source region exactly, and are told apart only by their titles.
why: A step's verdict matters through the statement it supports. Grouping by statement is what
  a reader and `check` both need: "Theorem 1's proof has a false step". Identical regions make the
  pinned passage useless for telling such steps apart.
done when: Step claims have a `parent` (statement id), the inventory tool fills it when a step
  is found inside a proof, and steps sharing one region are flagged or given sub-anchors.
example: `toy:thm1-step1` and `toy:thm1-step2` both pin lines 40–42. With `parent = toy:thm1`
  and a sub-anchor per sentence, they can be read and reported separately.
context (private, will not be published): three steps of one proof share one three-line region,
  and two steps of a corollary share another; the parents were inferred by hand from line
  ranges.

## Propagate a false step to the steps and statements that use it
kind: enhancement
what: When a printed step is false, later steps that cite it inherit the defect, even when
  their own inference is right. There is no way to record "the inference is correct, but its
  premise is the false step X", nor to see which statements rest on a false step.
why: Without it a reader must choose between calling a correct inference false and calling an
  unproved inequality true. A dependency edge between steps would make the inherited status
  explicit and computable.
done when: A step verdict can name the steps it uses, and `check` marks a step (and the
  statement) "rests on a false step" when one of them is false.
example: Step 3 ("expand the product") omits a term, so it is false. Step 4 ("apply
  monotonicity to step 3") is a correct inference. It is shown as "rests on step 3", not as
  "holds".
context (private, will not be published): one display omits a cross term, and the next
  display's inequality inherits it.

## Check a step against the repaired argument in a formalisation
kind: enhancement
what: Many printed steps are carried, often in corrected form, by named lemmas of the Lean
  project, or are bypassed by a different route. Linking a step to that lemma is manual, and
  there is no field to say "formalised by another route".
why: An auditor wants to see, per step, whether the formal proof follows the printed route,
  repairs it, or avoids it. That is the strongest evidence that a gap is real or harmless.
done when: A step can link to declarations with a relation (follows / repairs / bypassed), and
  the reader shows the link beside the step.
example: `toy:lem2-step5` (an energy identity) links to `Toy.energy_identity` with relation
  "repairs: factor 2 on the cross term".
context (private, will not be published): about forty of the 75 steps were linked to Lean lemmas
  by grepping proof files; the appendix steps of one lemma have no formal counterpart because
  the proposition was proved by another route.
