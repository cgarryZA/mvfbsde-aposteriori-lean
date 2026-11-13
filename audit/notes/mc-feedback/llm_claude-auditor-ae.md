## A proof-step verdict for "holds only under an unstated assumption"
kind: enhancement
what: The step vocabulary has holds / holds with a gap / false / cannot determine. A step that is true only under a hypothesis the paper never states (and false without it) has to be filed as "holds, with a gap in the argument", which the issue draft then labels an "explanatory note". That rounds a substantive dependency up to a presentational gap.
why: An auditor needs to see, per proof, which steps depend on a missing hypothesis, and that hypothesis's name, to decide whether the enclosing statement needs it added; a gap note hides this among harmless omissions.
done when: A step report can carry a structured "relies on unstated assumption: <text>" field (or a verdict "holds only under an added assumption"), shown beside the step and grouped across steps by assumption, with an issue draft classed as a finding.
example: Synthetic paper, Lemma 3 proof, step "E[f(X_i) dW_i] = 0" is true only if f is adapted, which Assumption A never says; today it can only be recorded as "holds, with a gap".
context (private, will not be published): 11 of 76 appendix steps in a review depend on coefficient adaptedness.

## Batch pass-1/pass-2 for large step queues
kind: enhancement
what: Reviewing 76 proof steps required scripting read, lock, show, decide, author and submit in loops; the CLI has no batch mode (lock many units from a directory of readings, decide from a manifest).
why: Proof-step units come in dozens per proof; one command per unit per stage makes blind two-pass reviewing slow and error-prone.
done when: `review lock --dir DIR` and `review decide --manifest FILE` (unit, verdict, comparison, detail) exist with the same order/stale refusals per unit.
example: A synthetic proof with 40 numbered equations, each a step unit; one manifest records all 40 verdicts.
context (private, will not be published): wrote a Python driver for 76 units.

## Show that no Lean is linked before the reading is locked, for step units
kind: enhancement
what: `review show` for every one of 76 step units returned "no Lean is linked to this step"; this is only learned after locking. For a step, knowing in pass 1 that no Lean exists would let the reviewer go straight to judging the printed step.
why: Saves a full pass and makes clear the verdict is purely on the mathematics; it reveals nothing about others' interpretations.
done when: `review read --json` for a step says whether Lean is linked (a boolean, no names), or `review status` lists it.
example: Synthetic step unit `step:T:eq:energy` with no linked declaration shows `"lean_linked": false` at the read stage.
context (private, will not be published): all 76 units had no Lean.

## Numerical counterexample attachments for false steps
kind: enhancement
what: Counterexamples for two false steps and one assumption-dependent step were checked with a separate Monte Carlo script; the report can only carry them as prose in --detail.
why: A reviewer's numerical check is evidence a maintainer would want to rerun; prose loses the parameters.
done when: `review decide` accepts `--witness-file script` (stored with the report, hash pinned, flagged as unexecuted by the tool) and the reader shows it beside the step.
example: Synthetic step "E|a+b|^2 = E|a|^2 + E|b|^2" refuted by a 10-line script with correlated a, b.
context (private, will not be published): numerics/checks.py items 1-3.

## Step context cut at display boundaries
kind: bug
what: Several step passages begin or end inside an align environment (the engine itself reports source-region "cuts-environment" findings at the author stage), so the step text shown at read time starts mid-display (e.g. with "\\ \Delta ... &="), and the reader must reconstruct the display from the paper.
why: A reviewer judging an equation needs the whole display it belongs to; a cut display can hide a premise.
done when: For a step whose region cuts an environment, the read stage shows the whole environment (marking the step's own lines) or warns at read time, not only at the author stage.
example: Synthetic align with two lines, each a separate step; reading the second shows only "\\ y &= ..." without the align's first line.
context (private, will not be published): delta_Y_lambda, exp_Sigma, difference_bwd units.
