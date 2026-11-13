## Record a verdict on a printed proof step, with its reason and the Lean that carries it
kind: enhancement
what: Units with scope `proof-step` are out of scope of the assessment, so a reader's verdict
on each step (holds / holds-with-gap / false / depends on an unstated assumption) can only be
kept in a hand-written Markdown table. Nothing links the verdict to the unit's pinned passage,
detects when the passage changes, or counts verdicts per proof.
why: Most findings about a published paper are about proof steps, not statements. An auditor
needs to record "this step is false, here is the counterexample" or "this step needs
assumption A" against the step itself, and see the counts beside the statement the proof
supports.
done when: a command records a step verdict (one of a fixed set, a reason, optional Lean
declaration names, optional pointer to a counterexample) against a `proof-step` unit, stores it
with the passage digest, flags it stale when the digest changes, and `check` reports the counts
per proof without changing any status.
example: proof of `Lemma 9` in a synthetic paper has steps `s1`, `s2`; the reader records
`s2: false — drops a cross term; counterexample in file X` and `s1: depends — needs f
measurable`; `check` shows "proof of Lemma 9: 1 false, 1 depends".
context (private, will not be published): reading 47 printed steps of the appendix by hand.

## Show a proof step's passage together with its enclosing proof and the definitions it uses
kind: enhancement
what: To judge one printed step, the reader needs the step, the surrounding proof, and the
definitions and assumptions it relies on. The inventory gives only the step's line and extent;
I read the source with `awk` over line ranges, filtering commented lines, and looked up the
assumptions by hand.
why: Steps are not self-contained; reviewing one without its context leads to wrong verdicts.
done when: `machinechecked review read UNIT` (or a reader view) shows a `proof-step` unit with
its parent proof highlighted and links to the definitions and assumptions it cites.
example: step `s3` of the proof of `Theorem 2` cites "Assumption 1(2)"; the view shows `s3`,
the proof around it, and the text of Assumption 1(2).
context (private, will not be published): Appendix A of the paper.

## Attach a numerical check to a step verdict
kind: enhancement
what: A step was shown false by a closed-form counterexample, supported by a small quadrature
script kept in a scratch directory. There is no place to attach such a script to the verdict,
nor to rerun it.
why: Numerical support is easy to lose and hard to re-check; it should travel with the verdict
and be reproducible.
done when: a step verdict can reference a script stored under the audit directory, and a
command reruns it and records its output and exit status.
example: `check_s2.py` prints the two sides of a claimed identity for a synthetic example;
the verdict on `s2` references it, and rerunning it reproduces `0.37 != 0`.
context (private, will not be published): the dropped cross-term counterexample in the proof
of the time-discretisation error.
