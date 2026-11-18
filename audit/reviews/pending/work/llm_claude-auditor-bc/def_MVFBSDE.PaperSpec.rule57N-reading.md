Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the number of time steps in (5.7) — my interpretation
N(j) = [2 * sqrt(2)^(j-1)], [x] the nearest integer to x. Index j in {2,...,9} (the paper's range;
(5.7) is printed for these j only; any extension to all j is the formalisation's choice, needed if
an asymptotic claim in N is stated along the rule). N does not depend on l.
Ties: 2 * sqrt(2)^(j-1) is an integer for odd j and irrational for even j, so it is never a
half-integer; the tie convention of [x] never matters for j >= 1. Values for j = 2..9:
3, 4, 6, 8, 11, 16, 23, 32 (agree with Table 1: N = 23, 32 for j = 8, 9). N >= 3 > 0 on the range.
For j = 1: N = 2; j = 0: [sqrt 2] = 1 (outside the paper's range).
