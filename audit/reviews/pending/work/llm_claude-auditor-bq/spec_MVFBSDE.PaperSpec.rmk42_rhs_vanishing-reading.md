# Reading: Remark 4.2 (arXiv v3 line 3000) (my interpretation)

Setting of Section 4: W a d-dim Brownian motion, F its augmented filtration with an
independent F_0; (H.1) and (H.2) hold; (X,Y,Z) the unique solution in M^2 of the
continuous MV-FBSDE (1.1). omegabar: the modulus of (H.2) (increasing [0,inf] -> [0,inf],
vanishing at 0, continuous at 0). R_pi(X,Y,Z) as in (4.3): max over i and t in
[t_i,t_{i+1}] of E|X_t - X_i|^2 + E|Y_t - Y_i|^2, plus sum_i E int |Z_t - Zbar_i|^2 dt with
Zbar_i = (1/tau_N) E_i int Z.

Assertions of the remark:
(a) omegabar(tau_N) -> 0 as tau_N -> 0 (i.e. N -> infinity, tau_N = T/N). This follows
    immediately from (H.2)'s "vanishing at 0 and continuous at 0".
(b) R_pi(X,Y,Z) -> 0 as tau_N -> 0, for the solution of (1.1) under (H.1)-(H.2) in the
    Brownian setting. ("As already mentioned above": Remark 4.1 argues it from M^2 membership
    and dominated convergence.)
(c) Both admit a first-order convergence rate "under suitable structural conditions":
    hedged, conditions unspecified. Remark 4.1 gives R_pi = O(tau_N) under specific
    conditions (b, sigma independent of Z; or decoupling fields with 1/2-Holder time,
    Lipschitz space/measure regularity). For omegabar, "first-order" is ambiguous (omegabar
    = O(tau) or omegabar^2 = O(tau)).
(d) Hence (4.4)-(4.5) "suggest" the estimator measures accuracy for small step sizes:
    heuristic, not a mathematical claim.
A natural formal content: (a) and (b), possibly combined as: the right-hand side terms
omegabar(tau_N)^2 + R_pi(X,Y,Z) of (4.4)/(4.5) tend to 0 as N -> infinity. The rate claim
(c) is too vague to state as printed; (d) is not a mathematical claim.
Points to check in Lean: the limit is along N -> infinity with tau_N = T/N (uniform grid);
R_pi is of the true solution (X,Y,Z) of (1.1), in the Brownian setting with (H.1)-(H.2) (or
whatever makes (b) true; (b) needs only that X, Y are L^2-continuous and Z in L^2(dt x dP)
— note: the paper's argument "M^2 and dominated convergence" is incomplete as stated: L^2
continuity of X, Y in t is needed, which holds for Ito processes); omegabar from (H.2) with
its properties; a Lean sup over t in [t_i,t_{i+1}] on R must not be trivialised by
unboundedness (sSup of unbounded set = 0).

For this unit (name suggests the right-hand side, (a)+(b) or (b)): expect R_pi(X,Y,Z) -> 0
(possibly plus omegabar(tau_N)^2) as N -> infinity for the solution of (1.1). If it states
R_pi -> 0 for an arbitrary process with given regularity hypotheses (e.g. L^2 continuity),
that is a fair formal content of (b) only if the hypotheses are ones the solution satisfies
under (H.1)-(H.2); hypotheses that the Lean adds and that the solution need not satisfy
would make it narrower. Rate (c) not expected.
