## Show a definition's value at the paper's printed parameter values
kind: enhancement
what: For small numeric definitions (a formula in an integer index, e.g. `numSteps j = round (2 * sqrt 2 ^ (j - 1))`), the review page shows only the body. The reviewer evaluated the formula by hand at each printed parameter value (j = 2..9) and compared with the paper's intended values.
why: Evaluating a closed form at the paper's parameter range catches off-by-one exponents, wrong rounding and truncated subtraction quickly; doing it by hand is slow and unrecorded.
done when: `review show` (or a `compare --query`) can evaluate a computable definition at reviewer-given arguments (via `#eval`/`decide` where possible, or numerically) and record the table in the report.
example: A paper prints "M = [3 * 2^{k/2}] for k = 1..6"; the Lean `def bigM (k : ℕ) : ℤ := round (3 * Real.sqrt 2 ^ k)` would be shown with its values at k = 1..6 beside the passage.
context (private, will not be published): reviewing nkN/nkK/nkΛ of (5.7); I computed the values by hand.

## Flag division and real powers whose parameter range the definition does not restrict
kind: enhancement
what: Definitions such as `odeRHS (γ : ℝ) a := a^2 / (2*γ)` or `kernel (β : ℝ) := (1+r)^(-β)` accept parameter values the paper excludes (γ = 0, β < 0). The reviewer had to find each totalised operation by reading the body.
why: Junk values at excluded parameters are harmless only if every statement that uses the definition assumes the paper's range; the tool could list the totalised operations in a definition and, for each use, whether the range hypothesis is present.
done when: `show` lists, per definition, divisions, `rpow`, `Real.log`, `sSup`/`sInf` and Bochner integrals with the variables they depend on, and an `impact`-style query reports uses lacking a hypothesis on them.
example: `def rate (c : ℝ) (x : ℝ) := x / c` is used by `theorem decay (c : ℝ) ...` with no `0 < c`; the tool shows "division by c; `decay` has no hypothesis on c".
context (private, will not be published): csReduced, IsCsRiccati (γ), csKernel (β), indicatorBasis (K < 3).

## Let a reviewer record a hand derivation as a checked side condition
kind: enhancement
what: For a definition the paper describes but does not print (a reduced system derived from a printed one), the reviewer derived it by hand before `show` and compared term by term. The protocol has no place for "derived independently, coincides" other than prose, and no way to ask Lean to confirm the derivation (e.g. that the reduced coefficients equal the full ones restricted to a subspace).
why: Derived definitions are where silent errors hide; a bridge lemma "full generator at (0, y) restricted = reduced generator" would turn the reviewer's hand derivation into a checked fact.
done when: `decide` accepts a `--derivation FILE` for unprinted definitions, and the queue proposes the bridge proposition (stated from the reviewer's derivation) as a target for the author.
example: Paper: "setting u = 0 reduces the system to one in w". Lean: `def reduced ...`. Reviewer writes the expected reduced coefficients; the tool proposes `theorem full_restrict : ∀ w, fullGen (0, w) = embed (reduced w)` for proof.
context (private, will not be published): csReduced of Section 5.2.

## Line references in docstrings are not checked against the source
kind: enhancement
what: A docstring cited a source line number that is off by a few lines from the passage it names. Nothing flags it.
why: Line references are how readers find the passage; stale ones mislead and drift with revisions.
done when: The build warns when a docstring's "line N" or "lines N-M" does not fall within the passage pinned to the claims that name the declaration.
example: `/-- The cutoff of line 120. -/ def cutoff` linked to a claim whose passage is at lines 131-133 produces a warning.
context (private, will not be published): extendedField cites l.3427, passage at l.3432.
