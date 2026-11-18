Context (my reading of Section 5.1 of arXiv v3, lines 3265-3600; my interpretation throughout).
Model (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0; dY = -(c_x X + (hbar/c_a) E[Y]) dt + Z dW,
Y_T = c_g X_T; constants x0, T, c_a, sigma, c_x, hbar > 0 (c_g's sign is not stated in the list;
the experiments use c_g = 0.3). W one-dimensional Brownian motion. Exact: Y_t = eta_t X_t + xi_t,
Z_t = sigma eta_t with eta, xi from (5.2) (deterministic functions of t).
Grid pi_N: t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
(5.7) (line 3541) gives N, K, Lambda as functions of j in {2,...,9} and l in {3,4,5};
x_min = 0, x_max = 2; initial guess alpha^0_i = (1/K,...,1/K) for every i.

# Reading: the law of the regression samples (lines 3415-3420) — my interpretation
For each p in {1..P} (the text introduces the samples inside the p-th Picard iteration) and each
i in {0..N-1}, (Delta W_i^lambda)_{lambda=1}^Lambda is "a family of independent copies of the
Brownian increment Delta W_i": each Delta W_i^lambda ~ N(0, tau_N) = N(0, T/N), mutually
independent in lambda. Across i: for each lambda, X^{p-1,lambda} is a simulated path of (5.4)
driven by (Delta W_i^lambda)_i, which is a simulation of Brownian increments only if they are
independent across i too; the paper does not say so in words — my interpretation: i.i.d. N(0,tau_N)
over (i, lambda). Across p: OPEN. The family has no p index, which suggests one sample set reused
in every iteration; the sentence placing it inside the p-th iteration admits fresh samples per p.
Both readings are admissible; the paper's text does not decide.
Independence from the evaluation Brownian motion W driving X^P in (5.3): not stated; the weights are
called "deterministic", i.e. the numerical solution is treated as given (conditionally fixed) when
its error is evaluated. Independence across refinement levels (j,l) or across experiments: the paper
says nothing; each (j,l) is a separate run. Any joint law across levels is the formalisation's choice
and is harmless only if the claims using it depend on each level's marginal law alone.
A law with variance other than tau_N (e.g. 1, or T) or with the increments of a fixed-N grid used for
other N would not be the paper's.
