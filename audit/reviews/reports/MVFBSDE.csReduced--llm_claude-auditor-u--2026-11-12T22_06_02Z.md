### RSZ:eq:cs_terminal_3d, RSZ:sec5.2:reduction: MVFBSDE.csReduced
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash f038492437be4207045350a4bf72be1a (pl-fp-v1:44d895c55814209e9385a175a67764c65d84ff482ae8c0b07c84c9ef7577959b); source —
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:25Z):
# Reading (my interpretation): csReduced

The paper does not print the reduced system. It says (l.4006-4011): for beta = 0, since
(Y^1,Z^1) = 0 and X is the time integral of V, (5.8) reduces to an n-dimensional linear
MV-FBSDE in (V, Y^2, Z^2), solved by the deep BSDE method; (5.12) is the terminal loss of that
reduced system (Y^1 term dropped). Derived by me from (5.8) with beta = 0 (kappa = v' - v):
  dV = (E[V] - V - Y^2/(2 gamma)) dt + sigma dW,   V_0 = v_0,
  dY^2 = -( -Y^2 + E[Y^2] + 2(V - E[V]) ) dt + Z^2 dW,   Y^2_T = 2(V_T - E[V_T]).
As a Section 4 generator with n = m = d (all n): b(v,y,z,mu) = E_mu[V'] - v - y/(2gamma),
sigma = sigma (constant), f(v,y,z,mu) = -y + E_mu[Y'] + 2(v - E_mu[V']),
g(v,nu) = 2(v - E_nu[V]), xi_0 = v_0. Checks: d_v kappa = -I gives -Y^2 (not +Y^2);
d_{v'} kappa = +I gives +E[Y^2]; E[Y^2] is the mean of the backward component, a law
dependence on Y. A version that already substitutes E[Y^2] = 0 (true for the solution, since
Y^2 = a(V - E V)) would be a different generator off the solution: it would change the
estimator for approximate solutions; I would call that a deviation. Also the Riccati check: with
Y^2 = a(V - EV), a' - 2a - a^2/(2gamma) + 2 = 0, a_T = 2, Z^2 = sigma a — consistent with (5.11),
so the printed reduction and reference solution are consistent with my derived system.

## Setting of Section 5 (my reading, shared by the units below)

Equation numbers by LaTeX source order (I checked): (5.1) the 1-d LQ MV-FBSDE (eq:fbsde_lq,
l.3268), (5.2) decoupling fields eta, xi (l.3317), (5.3) Euler scheme for X^P (l.3376), (5.4)
the sample paths X^{p-1,lambda} (l.3425), (5.5) true grid error (l.3481), (5.6) simplified
estimator (l.3498), (5.7) N, K, Lambda (l.3541), (5.8) Cucker-Smale MV-FBSDE (l.3840), (5.9) the
kernel kappa (l.3871), (5.10) terminal loss, 2-d (l.3939), (5.11) reference solution, beta=0
(l.3996), (5.12) terminal loss, reduced (l.4026). The display for E[Y_t] (l.3329) is unnumbered.

(5.8) is an instance of the continuous MV-FBSDE of Section 4 (dX = b dt + sigma dW,
dY = -f dt + Z dW, X_0 = xi_0, Y_T = g(X_T, law X_T)), with forward state (X,V) in R^{2n},
backward state (Y^1,Y^2) in R^{2n}, an n-dimensional Brownian motion (d = n), so Z = (Z^1,Z^2)
is 2n x n (the paper calls Z^1, Z^2 "n-dimensional", which is loose: each is n x n).
Coefficients, read off (5.8) in my words, with mu the joint law and (X',V',Y2') a copy under mu:
- b = ( v , E[kappa(x,v,X',V')] - y2/(2 gamma) ), depends on (x,v), y2 and the law of (X,V);
- sigma = the constant 2n x n block matrix (0 ; sigma), sigma in R^{n x n} a constant;
- f = ( E[d_x kappa(x,v,X',V')] y2 + E[d_{x'} kappa(X',V',x,v) Y2'] ,
        y1 + E[d_v kappa(x,v,X',V')] y2 + E[d_{v'} kappa(X',V',x,v) Y2'] + 2(v - E[V']) );
  f depends on the joint law of (X,V,Y^2), not only of (X,V);
- g((x,v), nu) = ( 0 , 2(v - E_nu[V]) );
- xi_0 = (x_0, v_0), square-integrable, later (x_0,v_0) ~ Unif([0,1]^{2n}).
Open points in the text: whether d_x kappa acting on y2 means the Jacobian or its transpose (for
beta>0 the Jacobian d_x kappa is v'-v times a gradient row; the Pontryagin adjoint would take the
transpose); for beta = 0 the point is moot since d_x kappa = d_{x'} kappa = 0. kappa is
R^n-valued and d_v kappa = -(1+|x-x'|^2)^{-beta} I_n, d_{v'} kappa = +(1+|x-x'|^2)^{-beta} I_n.
For beta = 0: drift of V is E[V] - V - Y^2/(2gamma); driver of Y^2 is
-Y^2 + E[Y^2] + 2(V - E[V]) (plus Y^1, which is 0); Y^1 has zero driver and zero terminal value.
Printed slips: l.3990 "gamma in {0,2, 0.3, 0.5}" (meant 0.2); l.3993 "Y^2_T = 0" (meant Y^1_T);
l.4002-4003 names the function alpha and then writes the ODE for a.

Comparison (verdict recorded 2026-11-12T22:04:19Z):
Not printed in the paper: l.4006-4011 only say that for β = 0, with (Y^1,Z^1) = 0 and X the time
integral of V, (5.8) reduces to an n-dimensional linear MV-FBSDE in (V, Y^2, Z^2); (5.12) is its
terminal loss. Lean: `Generator Ω n n n` with b(v,y,μ) = ∫ v' dμ - v - (1/(2γ)) y,
σ = σ constant, f(v,y,μ) = -y + ∫ y' dμ + 2(v - ∫ v' dμ), g(v,ν) = 2(v - ∫ v' dν).
This is exactly the system I derived before seeing the Lean: with κ = v' - v, d_vκ = -I gives
-y, d_{v'}κ = +I gives +E[Y^2], Y^1 = 0 drops, E[κ(x,v,X',V')] = E[V] - v; terminal value
2(V_T - E V_T); diffusion σ; Brownian dimension n so Z^2 is n x n. It keeps E[Y^2] as a law term
(not replaced by 0, which holds only at the exact solution), so the estimator of the reduced
system is the paper's (5.12) for a deep-BSDE approximation. With Y^2 = a(V - EV) it yields the
Riccati of (5.11) and Z^2 = σ a (checked by hand), consistent with the paper. So it follows from
what is printed. Representation choices as for csGenerator (laws as measures, totalised
integrals; t, ω unused); γ any real (γ = 0 gives 1/0 = 0 in Lean; the paper has γ > 0).

Witness: —
Verdict: faithful with representation choices — 1. A derived object: the paper describes but does not print this system; I derived it
   independently from (5.8) with β = 0 and Y^1 = Z^1 = 0, and it coincides term by term.
2. Laws as arbitrary measures with Bochner integrals: harmless on P_2 (all integrands linear).
3. γ is any real; at γ = 0 Lean's 1/0 = 0 gives a junk drift. The paper takes γ > 0 (its list
   "0,2" at l.3990 is a typo for 0.2); uses must assume γ > 0.
4. Coefficients ignore t and ω, as in the paper.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:30Z): None: READINGS row 72 calls it the author's derivation from (5.8); my independent derivation
gives the same coefficients, including the law term E[Y^2] kept in f.
