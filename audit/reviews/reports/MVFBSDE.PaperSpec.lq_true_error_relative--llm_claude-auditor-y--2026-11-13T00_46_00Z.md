### RSZ:eq:TrueError: MVFBSDE.PaperSpec.lq_true_error_relative
Pins: manuscript RSZ 2007.07731v3; project f27b6eba63eeb254c1c11ffd47b403e8d40bb0d5; hash ed839d34f480cba1403751fdfd2a5c27 (pl-fp-v1:57b2a6a5e8fe0df2245ffb6a6a4a2c6f8e6ca1b80ecddecd130a2f50a20d93ca); source source=RSZ:eq:TrueError@24387a1a0148f1c3d9678f36ef8fd3cf82347812b34066b6841e21a250a56aca
Reviewer: llm:claude-auditor-y (model, claude-auditor-y, self-declared); 2026-11-13T00:46:00Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T00:39:14Z):
# Reading for the corrected rate clause of (5.5) (eq:TrueError, Section 5.1)

My interpretation, from the paper alone. The passage is the same as for the printed clause
(see my reading of spec lq_true_error): LHS_N (true squared grid error with X_{t_i}, Y_{t_i},
pointwise Z_{t_i}) and RHS_N (the computable surrogate with Euler X^MS, eta_{t_i} X^MS_i +
xi_{t_i}, sigma eta_{t_i}) as defined there, in the setting of (5.1)-(5.3).

## What is false and what a correction should keep
- In my reading, (5.5) "LHS_N = RHS_N + O(N^{-2})" fails because of the cross terms
  2E[(X^MS_i - Xhat_i)(X_{t_i} - X^MS_i)] (and the analogous Y term), of order N^{-1} times
  the size of the surrogate error. The Z-sums agree exactly under the pointwise reading.
- A correction that changes only what is false should:
  * keep the setting (5.1), the true eta, xi, Z = sigma eta, the same Euler X^MS driven by the
    same W, the same LHS and RHS (max over 0..N of X+Y terms; Z-sum over 0..N-1 times tau_N),
    the same class of numerical solutions (no added hypothesis on Xhat, Yhat, Zhat beyond
    square integrability on the grid);
  * replace only the remainder O(N^{-2}) by a true one, e.g. a relative bound
    |LHS_N - RHS_N| <= C (N^{-1} sqrt(RHS_N) + N^{-2}) or <= C (N^{-1} sqrt(LHS_N) + N^{-2}),
    or eps RHS_N + C_eps N^{-2}; which preserves the paper's evident intent that for errors
    much larger than N^{-1} the surrogate is accurate to leading order.
  * have C depend only on the model constants (x0, T, c_a, sigma, c_x, hbar, c_g), uniform in N
    and in the numerical solution (this is attainable); a constant depending on the family is
    weaker (acceptable as under-claiming, but should be said).
- Things a correction must not do: add hypotheses that make the remainder trivial (e.g. Xhat
  O(1/N)-close to X^MS), switch Z_{t_i} to Zbar_i, change index ranges, or replace the true
  X, Y by something else. Whether the monotonicity condition -c_x + hbar^2/(4c_a) < 0 is assumed
  is harmless (the text assumes it for well-posedness) but it is an added hypothesis relative to
  the display if the equation's solution is otherwise given.
- Whether the solution (X,Y,Z) is given as a hypothesis (with Y = eta X + xi, Z = sigma eta)
  or constructed: either is acceptable if the hypotheses are exactly the paper's facts.

Comparison (verdict recorded 2026-11-13T00:45:32Z):
# Comparison: spec lq_true_error_relative (clause "corrected remainder, c_g >= 0")

Same LHS, RHS, model, solution notion, X^MS, eta, xi, hybrid numerical solutions as the printed
clause (identical let-bindings; see my comparison of lq_true_error). Pointwise Z_{t_i} kept as
sigma eta_{t_i}.

What changes:
1. Remainder: rem = C (rhs^{1/2} / N + 1/N^2), two-sided: lhs <= rhs + rem and rhs <= lhs + rem.
   This is the relative bound I anticipated in my reading (|LHS - RHS| <= C(N^{-1} sqrt(RHS) +
   N^{-2})). It is true by my own argument: with a = X^MS_i - Xhat_i and e = X_{t_i} - X^MS_i,
   |E|a + e|^2 - E|a|^2| <= 2 ||a|| ||e|| + ||e||^2, ||e|| <= C/N (Euler for additive noise
   with C^1-in-time coefficients), ||a||^2 <= rhs; the Y term is the same with the factor eta
   and xi; the Z sums agree exactly.
   The exponent is real: the source has rhs ^ (1 / 2 : R) (rpow). The `show` text prints
   `rhs ^ (1 / 2)` without the ascription, which on its own would also parse as a natural-number
   power with exponent 0; I checked the source (PaperSpec/Section5.lean line 169).
2. Quantifier: C is chosen after the parameters and the solution and BEFORE the family and N,
   so C does not depend on the numerical solution. This is stronger than the printed reading
   (W), uniform as my reading asked, and achievable.
   Because C is uniform, the fixed-domain-per-family restriction of the printed clause no
   longer narrows anything (any per-N choice of domain is covered N by N).
3. Added hypothesis 0 <= c_g. The display does not state a sign of c_g (the paper's list of
   positive constants omits c_g), but the same paragraph asserts that (5.1) satisfies (H.1)
   with alpha = c_g, and (H.1) requires alpha >= 0 (with beta_1 = 0, alpha + beta_1 > 0 gives
   c_g > 0). So the paper's own setting of (5.5) has c_g > 0 and 0 <= c_g is no stronger than
   what it grants; it also keeps the denominator of (5.2) positive.
4. hbar > 0, x0 > 0 etc. as in the paper. No monotonicity hypothesis (the clause is more
   general there).

Does it correct only what is false? Yes: the only printed element changed is the remainder
O(N^{-2}), replaced by a true remainder of the same two-sided shape that reduces to O(N^{-2})
when rhs = O(N^{-2}); nothing on the left or right is altered, no hypothesis on the numerical
solution is added. The c_g >= 0 condition is from the paper's context. Representation choices as
for the printed clause (Z as sigma eta, deterministic weights, ENNReal).
Non-vacuity: a witness theorem for the hypotheses is named (lq_true_error_relative_hypotheses);
I did not inspect it. The `show` record lists no acceptance theorem for this clause, so this
review covers the statement only.

Verdict: faithful with representation choices, as a correction of (5.5); coverage partial (it is
the corrected clause, not the printed rate), basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices in spec lq_true_error_relative and why each is harmless:
1. The remainder O(N^{-2}) is replaced by C (N^{-1} rhs^{1/2} + N^{-2}): this is the correction
   itself, the only element of (5.5) changed; the rest of the display is kept verbatim.
2. 0 <= c_g: the paper asserts (H.1) for (5.1) with alpha = c_g, which requires c_g >= 0 (indeed
   > 0); so this is within the paper's setting of (5.5).
3. Z_{t_i} on the left as sigma eta_{t_i}: the paper's identity Z_t = sigma eta_t.
4. Deterministic weights on the indicator basis: the paper calls the weights deterministic.
5. Values in [0, infinity]; the exponent 1/2 is a real exponent (rpow) in the source.

Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T00:45:37Z): No author review is recorded. I agree with READINGS row 69 on the corrected clause. One
addition: the account does not justify the added hypothesis 0 <= c_g. The justification is in
the paper. Line ~3290 asserts (H.1) with alpha = c_g, and (H.1) requires alpha >= 0. Recording
this would show that the correction adds nothing beyond the paper's setting. The `show` text
prints `rhs ^ (1 / 2)` without its real-number ascription, so I had to read the source to
confirm that the exponent is real. I found no acceptance theorem linked for this clause.
