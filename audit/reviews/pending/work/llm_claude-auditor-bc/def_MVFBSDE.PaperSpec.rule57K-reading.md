Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the number of basis functions in (5.7) — my interpretation
K(j) = max{ ceil(sqrt(2)^(j-1)), 3 }, ceil the smallest integer not less than x; j in {2,...,9}.
K is the NUMBER OF BASIS FUNCTIONS gamma_1..gamma_K (not the number of interior cells, which is
K-2; the basis is defined "for each K >= 3", which the max with 3 guarantees).
Values j = 2..9: ceil(1.414)=2 -> 3; 2 -> 3; ceil(2.83)=3; 4; ceil(5.66)=6; 8; ceil(11.31)=12; 16.
So K = 3,3,3,4,6,8,12,16. Does not depend on l. Exactness at odd j: sqrt(2)^(j-1) integer, ceil
equals it (a formalisation must compute ceil of the real exactly, not of a float).
