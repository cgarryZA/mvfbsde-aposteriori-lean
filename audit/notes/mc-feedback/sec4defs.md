## Report the axioms of a library's proof chain behind a definition's helper lemmas
kind: enhancement
what: I ran `#print axioms` by hand on every theorem of a new library that depends on an external Lean dependency, to confirm that the dependency's proof chain has no `sorryAx`. The check only lists axioms for acceptance theorems, not for the bridge lemmas and definitions that statements rely on.
why: A definition (for example a stochastic integral) may take proofs from a dependency whose chain contains `sorryAx`; a statement using it is then trusted on an unproved lemma without any warning.
done when: `check` reports, for every declaration named in a `definition` clause, the axioms of its closure, and flags any outside `allowed_axioms`.
example: `def itoIntegralFoo (h : IsIntegrandFoo H) := Lib.integral H h.meas h.prog` where `Lib.integral`'s well-definedness lemma uses `sorry`; `check` should show "definition Foo.itoIntegralFoo depends on sorryAx".
context (private, will not be published): Section 4 definitions built on LevyStochCalc's Itô integral; checked by a scratch `#print axioms` file.

## Flag a definition that needs a hypothesis it does not state, when the hypothesis is passed as a proof argument
kind: enhancement
what: A definition whose body applies a library function to proof arguments (here: integrability proofs extracted from a structure field) hides a reading choice (which conditions the integrand must satisfy). I recorded it in the readings ledger by hand.
why: A reviewer comparing a definition with the paper should see which side conditions the definition imports from the library, since they restrict what the definition applies to.
done when: the reader shows, beside a definition, the hypotheses consumed as proof arguments of library functions in its body.
example: `def intFoo (h : CondA H) := Lib.int H (h.toLibCond)` — shown as "uses Lib.int's conditions via CondA".
context (private, will not be published): `BrownianSetting.itoIntegral` takes `IsItoIntegrand` and derives LevyStochCalc's three conditions.

## A docstring that cites only "Section N" produces a reference finding per occurrence
kind: cleanup
what: Every docstring citing "Section 4" yields an `exact` reference record in `check --json`; they are noise when scanning for findings about a new module.
why: Scanning the JSON for findings on new modules (which I did with a script) is harder when informational records are mixed with warnings.
done when: `check --json` separates informational reference records from warnings, or a `--module` filter lists the findings for one module.
example: `/-- The error of Section 4 … -/` gives `{"kind":"section","status":"exact",…}` beside real warnings.
context (private, will not be published): filtering the check output for `MVFBSDEContinuous`.

## Identifiers with combining accents (X̂, ω̄) are rejected by Lean; the ledger maps names by hand
kind: docs
what: The paper's names `X̂`, `ω̄` cannot be Lean identifiers; I renamed them (`Xh`, `ρ`) and recorded the mapping in docstrings and the ledger by hand.
why: Reviewers need a reliable map from the paper's symbols to Lean names.
done when: the guides recommend a convention for such names and the reader can show a declared symbol alias.
example: a paper modulus `ω̄` stated as `ρ`, docstring "(the paper's `ω̄`)".
context (private, will not be published): (H.2) and `ERR` arguments.
