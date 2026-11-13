## Declare a statement as another statement under listed substitutions
kind: enhancement
what: A family of new propositions was produced by applying the same three textual substitutions
to reviewed propositions (a setting type, one accessor, one predicate). Checking that each new
proposition is exactly the old one under those substitutions was done with a script and by eye.
why: A reviewer could then review the substitution once (is the replaced object the paper's?)
instead of re-reading every derived proposition, and the tool could confirm mechanically that
nothing else differs.
done when: a clause can be marked `derived_from: <spec>` with a substitution list, and the
assessment checks (on the elaborated or pretty-printed terms) that the derived proposition equals
the source under the substitutions, reporting any other difference.
example: `Spec.bound_on` is `Spec.bound` with `Setting` replaced by `SettingOn` and `S.grid T N`
by `S.grid N`; the tool shows "derived from Spec.bound: 2 substitutions, no other change".
context (private, will not be published): restating the Section 4 theorems for a finite-horizon
Brownian setting (issue #13).

## Record that a hypothesis has two readings and which bridge theorems relate them
kind: enhancement
what: A hypothesis of many statements admits two readings (pointwise in time versus integrated
in time). Lean bridge theorems relate them under extra hypotheses; which statements are covered
by which bridge, and in which direction, was tracked by hand in the readings ledger.
why: An auditor needs to see, per claim, whether its proof and its refutation survive the
alternative reading, and a missing direction should show as an open obligation.
done when: a reading can be declared with its alternative predicate and bridge theorems
(direction, extra hypotheses), and the claim view lists for each clause whether the alternative
reading is covered by a bridge and which one.
example: `HypA` (pointwise) vs `HypA'` (integrated); bridge `hypA_of_hypA' : Reg → HypA' → HypA`;
clause `thm_main` assumes `HypA` and `Reg`, so the view says "holds under HypA' via
hypA_of_hypA'".
context (private, will not be published): issue #10, the two readings of the square-integrability
condition on the coefficients.

## List the concrete instances a refutation uses
kind: enhancement
what: To check every refutation witness against an alternative reading of one hypothesis, the
generator families used by all refutation theorems were found with grep, one by one.
why: Checking that counterexamples satisfy a stricter or different reading of the hypotheses is a
routine audit step; it needs the list of definitions each refutation instantiates.
done when: `inspect` (or the claim view) lists, for each refute theorem, the definitions of the
project it instantiates its universally quantified hypotheses with.
example: `refute_thm : ¬ Spec.thm` uses `exampleGen` and `exampleSpace`; the view shows
"instances: exampleGen, exampleSpace".
context (private, will not be published): issue #10, checking every refutation generator against
the integrated-in-time reading.
