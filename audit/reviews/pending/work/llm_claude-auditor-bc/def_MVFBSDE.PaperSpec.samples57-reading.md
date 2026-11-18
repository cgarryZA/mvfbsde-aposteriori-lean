Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the sample family under the (5.7) choices — my interpretation
(By its name, the samples (Delta W_i^lambda) indexed for the parameters of (5.7).) For given j (and
l), N = N(j), Lambda = Lambda(j,l) from (5.7): i in {0..N-1}, lambda in {1..Lambda}, (and possibly p
in {1..P}, see the sampleLaw reading: reuse vs fresh is open), each Delta W_i^lambda ~ N(0, T/N(j)),
all independent. Index ranges must match exactly: Lambda samples (not Lambda+1, not 10^4), N
increments. The variance uses the N of the same j. j in {2..9}, l in {3,4,5} (extension beyond is
the formalisation's choice). Joint law across j: not in the paper.
