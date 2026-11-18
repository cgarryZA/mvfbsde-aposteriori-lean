# Comparison: PaperSpec.StabilityFromAdapted (P, F, T, gen, G, beta1, beta2, N0, C)

Lean: for all N >= 1 with N0 <= N, all grid drivers W (IsDrivingMartingale: grid-adapted L^2, grid
martingale, E_i[dW dW^*] = tau_N I_d), all lam in [0,1], all u in InSN, sources s Admissible
(phi_i, psi_i, gamma_i in L^2(F_{t_i}), eta in L^2(F_T)), xi0 in L^2(F_0; R^n) with u solving (2.3) for
(lam, xi0, gen, s, W); and all u' in InSN, gen' with IsMeasurable + CoeffIntegrability ((H.1)(3)) +
IsAdapted, s' Admissible, xi0' in L^2(F_0; R^n), u' solving (2.3) for (lam, xi0', gen', s', W):
errorSq(u,u') <= ofReal C * ( E|xi0-xi0'|^2 + E|lam(g-g')(X'_N, law) + eta - eta'|^2
  + sum_{i<N} [ E|lam(f-f')(t_i,Theta'_i,law) + gamma_i - gamma'_i|^2 tau_N
  + E|lam(b-b')(t_i,Theta'_i,law) + phi_i - phi'_i|^2 tau_N + E|lam(sigma-sigma')(...) + psi_i - psi'_i|^2 tau_N ] ),
all in [0, infinity] (lintegrals); errorSq = max_{i<=N}(E|dX_i|^2 + E|dY_i|^2) + sum_{i<N} E|dZ_i|^2 tau_N
+ E|dM_N|^2.

Against my reading:
- Quantifier block after (N0, C): N, lam, both solutions, the data, the second generator: matches; W is
  quantified per N (matches "for each N, W ..."), same W and F for both solutions: matches.
- Second generator: (H.1)(3) plus adaptedness (standing assumption) plus measurability. IsMeasurable is
  implied by IsAdapted (F_t <= the ambient sigma-algebra), so no hypothesis beyond the standing one.
- Estimate: every term matches, the max over {0..N}, Thetabar_i = (X'_i, Y'_i, Z'_i), laws of the barred
  solution, tau_N factors.
- Drift term: Lean takes reading (a) lam(b-b') + phi - phi' of the unclosed parenthesis. Reading (a) is
  the one parallel to the f, sigma, g terms and the one the appendix proof uses; it does not cover the
  other reading (b) lam(b-b'+phi-phi') (which, I understand, is how the journal typesets it; that
  printing needs its own clause).
- xibar_0 in L^2(F_0; R^m) printed: Lean has R^n (the only type-correct reading; a typo).
- S_N: Lean uses InSN, the grid version (R2): grid-adapted L^2 components, grid martingale M, grid
  strong orthogonality M_i W_i^*, and a grid driver. The printed S_N (LiteralInSN, R1, continuous-time W)
  is smaller: the grid values (literalTuple) of a literal S_N tuple with a continuous driver W lie in
  InSN with the grid driver gridValues W, and the scheme and estimate only read grid values. Since the
  definition quantifies universally over solutions and drivers, the Lean statement is stronger than the
  literal one: it implies the printed estimate by that instantiation.
- Sources: the paper's (phi,psi,gamma) in M^2(0,T) enter only through grid values; Lean quantifies over
  grid values in L^2(F_{t_i}): again at least as general.
- Totalisation: lintegral values in [0, inf]; an infinite right side makes the estimate trivially true,
  which is also the case in the paper's extended-real reading (the second generator is not Lipschitz,
  so its terms may be infinite); law = pushforward, measurable because InSN gives measurability.
- C enters as ofReal C; C <= 0 would give 0 (harmless: monotone in C; positivity is for the statement
  that quantifies C).
Verdict: broader (grid S_N and grid driver, universally quantified), with the drift term in reading (a).
Coverage: full for the arXiv clause in reading (a).
