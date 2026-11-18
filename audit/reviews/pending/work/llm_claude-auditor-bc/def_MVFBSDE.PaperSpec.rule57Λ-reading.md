Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the sample size in (5.7) — my interpretation
Lambda(j,l) = [2 * sqrt(2)^(l (j-1))], nearest integer; j in {2,...,9}, l in {3,4,5}.
Exponent is l*(j-1) (product), base sqrt(2), factor 2 outside the power and inside the rounding.
No ties (as for N: integer when l(j-1) even, irrational when odd). Table 1 check: (j,l) = (8,4):
32768; (8,5): 370728 (2*2^17.5 = 370727.6); (9,4): 131072; (9,5): 2097152. Lambda >= 2*2^3 = 16 > 0
on the range. Lambda is the number of regression samples per time step in each Picard iteration
(the family (Delta W_i^lambda)_{lambda=1}^Lambda), not the 10^4 evaluation paths.
