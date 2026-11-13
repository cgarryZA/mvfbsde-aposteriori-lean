# Follow-up review of equation (5.5)

Reviewer: reviewer-s. Date: 2026-11-13.

This is a non-blind AI supplemental review. It follows the earlier Section 5 report and
inspects main at `afeed4d07784f758116ce8800082d5d39561e50e`. It is neither a human
review nor a MachineChecked blind review. No acceptance or refutation marker is changed.

## Conclusion and scope

The revised counterexample resolves the earlier pointwise-control objection and the concern
that the example required weights growing with the number of steps. The general substitution
of the Euler reference path in (5.5) really can change the squared error by first order in the
step size. The bounded counterexample supplies substantive evidence for that failure, beyond
the earlier Cauchy–Schwarz upper bound.

Two distinctions remain:

1. The formal counterexample uses a degenerate computational interval. It transfers
   mathematically to an ordinary interval, as shown below; the inspected theorem does not
   contain that transfer.
2. Its weights define an approximation of the form (5.3). They have not been shown to be an
   output of the specified Picard/regression algorithm. Consequently the refutation addresses
   the general displayed approximation class. A reading restricted to actual algorithm
   outputs needs a separate argument.

The paragraph surrounding (5.5), on pages 19–20 of arXiv v3, supports the general error
comparison, but also refers to the hybrid algorithm just described. This scope qualification
should remain visible when communicating the finding.

## What changed correctly

`PaperSpec.lq_true_error` now uses `errGridAt` with the explicit version
`Z(t_i) = sigma * eta(t_i)`. The two control sums therefore agree. The earlier replacement
by a conditional time average is gone.

`Acceptance.lq_true_error_bounded` uses one Brownian setting and fixed model parameters:
`x0 = T = c_alpha = 1, sigma = 0.7, c_x = 4, h = 3, c_g = 2`.
These parameters have positive terminal cost and satisfy the printed strict inequality
`-c_x + h^2/(4*c_alpha) < 0`.
For every grid it uses three basis functions, Y weights all equal to -5 and Z weights all
equal to zero. Its functions are fixed; the time-discretised paths still depend on the grid.

The proof controls the maximum over all grid points, cancels the identical finite control
sums, and makes the reference error exceed the true error by at least `1/N` for arbitrarily
large N. It therefore addresses an eventual big-O assertion too, not merely failure at a
few coarse grids. Allowing the big-O constant to depend on this fixed family does not help.

## Ordinary-interval transfer

The theorem currently selects `indicatorBasis 0 0 3`. A conventional computational
interval has lower endpoint strictly below its upper endpoint.

For K = 3 on [0, 2], the three basis functions are the indicators of
`(-infinity,0)`, `[0,2)`, `[2,infinity)`. Their sum is one at every real argument,
including both endpoints. Hence weights (-5,-5,-5) give the constant function -5,
and weights (0,0,0) give zero. These are exactly the functions used by the counterexample.

All subsequent hybrid paths and both error expressions are therefore unchanged. This is
an elementary mathematical transfer, not a new counterexample or a new defect in the paper.
For a fully internal admissibility certificate, prove the partition identity for K = 3 and
instantiate the refutation at [0,2]. The present theorem directly proves the wider encoded
claim false; its interpretation on a proper interval currently uses this external argument.

READINGS row 69 should describe the **sum** of the indicators as one. Individual indicators
do not take the same values when the interval changes.

## Independent check of the first-order term

Write a = 2/(2+3 exp(5)), b = 1-a, s = 0.7, and

- p(t) = a exp(t) + b exp(-4t);
- q(t) = -p'(t);
- U_t = s times the Ornstein–Uhlenbeck stochastic convolution with decay rate 2.

Then X = p+U, Y = q+2U, Z = 2s solves this particular linear system. The mean equations are
p' = -q and q' = -4p-3q, with p(0) = 1 and q(1) = 2p(1). The centred equations follow from
dU = -2U dt + s dW. Thus the example is not relying on the separately unproved general
decoupling-field theorem.

For the constant trial fields, Xhat_N = 6+sW_1 and Yhat_N = 2Xhat_N.
Let P_N be the terminal mean of the Euler reference path and r = 1-2/N. Its centred part V_N
has

E[(V_N-sW_1)^2] = s^2 ((1-r^(2N))/(4(1-1/N)) + r^N).

The exact centred variance is s^2 ((1-exp(-4))/4 + exp(-2)).
Expanding the deterministic Euler recurrence gives

p(1)-P_N = k/N + O(N^-2),

where k = a(exp(1)-exp(-2))/6 + 4b(exp(-2)-exp(-4)).
Equivalently, k is one half of the integral of exp(-2(1-t))p''(t) over [0,1].

The difference between the reference and true terminal squared X,Y errors is therefore

5 ((12-2p(1))k + v)/N + O(N^-2),

where v = s^2 ((1+3exp(-4))/4 - 2exp(-2)).
The leading coefficient is positive: elementary exponential bounds give p(1)<0.05,
k>0.4 and v>-0.14. Its numerical value is approximately 27.91545.

The source proof separately handles the grid maximum by bounds on the preterminal errors.
This independent terminal calculation explains the mechanism and agrees with its first-order
lower bound. It is not an independent Lean certificate.

## What the corrected rate would establish

If A_N is the true squared error, B_N the reference squared error, and epsilon_N is the
L2 discrepancy between the exact and reference X,Y pairs, the triangle inequality gives

|A_N-B_N| <= 2 epsilon_N sqrt(B_N) + epsilon_N^2.

The identical control terms cancel; taking the maximum over the grid preserves this bound.
With epsilon_N = O(N^-1), this yields a remainder
O(N^-1 sqrt(B_N) + N^-2). It becomes O(N^-2) when B_N = O(N^-2).

Accordingly, “the remainder is N^-1” needs a scope: the example disproves a general N^-2
claim, while the rate for a particular approximation family depends on its error. Neither
this example nor the lower bound determines the accuracy of the paper's reported experiments.
The general corrected Lean clause remains a proof obligation.

## Status and follow-up

The reported total 24 adds claims with different outcomes, including one expressly labelled
“other clauses open.” It should be described as 24 claims with a proved or refuted outcome,
not 24 fully proved claims or 24 fully closed claims. Passing the checker is also compatible
with the explicitly reported open obligations.

Suggested next work:

1. Formalise the proper-interval transfer and retain the approximation-class qualification.
2. Finish the explicit-solution claims and corrected relative error bound.
3. Refresh FINDINGS item 15: its heading, pending-review wording and several earlier
   future-tense sentences lag behind the new refutation and promoted statement review.
4. Keep printed-proof reviews and Lemma A.3 separate from acceptance of alternative proofs.

Validation: compared the supplied arXiv PDF with the revised clause, indicator basis,
hybrid scheme definitions and bounded-counterexample proof; checked the deterministic mean
recurrence and Gaussian variance calculation independently. A floating-point diagnostic for
N = 32, 128, 512, 2048 gave N times the terminal discrepancy approximately
28.26365, 28.00379, 27.93761, 27.92099, consistent with the analytic limit above.
No Lean compiler is available in this review workspace, so the reported build and axiom checks
have not been independently rerun.

## Tooling feedback for deduplication

These observations appear to extend existing items rather than require new public issues:

- #653: a counterexample can satisfy the original domain by an elementary external transfer
  even while its Lean theorem selects an enlarged formal domain. Reports should distinguish
  the mathematical transfer from a checked bridge declaration. Synthetic example: an
  encoding permits a closed interval of length zero while the source requires positive
  length; a constant function transfers to a positive-length interval.
- #656: a headline count should distinguish a claim with one refuted clause and another open
  clause from a fully resolved claim. Synthetic example: one proposition has a disproved
  universal clause and an unproved restricted replacement.

The asymptotic calculation above is a supplemental mathematical check; the small numerical
diagnostic is supporting evidence only. Neither should be represented as a Lean acceptance
proof by an audit interface.
