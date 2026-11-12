### RSZ:eq:commmunication_kernel, RSZ:eq:cs_3d, RSZ:eq:cs_terminal, RSZ:eq:fbsde_cs, RSZ:sec5.2:beta0-H1-H2, RSZ:sec5.2:beta0-Y1-zero, RSZ:sec5.2:reduction: MVFBSDE.csKernel
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 301b9e25a492f2b5fc16bc75e39991b2 (pl-fp-v1:c3ca36f68975aeb491594e7209ffcc3bfb54765c11bcca226b6a1c9089228882); source source=RSZ:eq:commmunication_kernel@01af68add261c655e008048ee776980ec410ca28f5f2277bae3f46e8fef7d80b
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:25Z):
# Reading (my interpretation): csKernel

(5.9), l.3871: kappa : R^n x R^n x R^n x R^n -> R^n,
kappa(x,v,x',v') = (v' - v) / (1 + |x - x'|^2)^beta, with a given beta >= 0, |.| the Euclidean
norm on R^n. Parameters: n, beta (real, beta >= 0). Argument order (x,v,x',v'): own position,
own velocity, other's position, other's velocity. Edge cases: beta = 0 gives v' - v (since
(1+r)^0 = 1, base >= 1 so the real power is well defined for every real beta; no division by
zero since the denominator >= 1). The restriction beta >= 0 is a side condition; a definition
for all real beta agrees with the paper on beta >= 0.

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
Lean: `κ β x v x' v' = (1 + ‖x - x'‖^2)^(-β) • (v' - v)`, Euclidean norm, real power. Since the
base is >= 1 > 0, (1+r)^(-β) = 1/(1+r)^β, so this equals (v'-v)/(1+|x-x'|^2)^β of (5.9) for every
β; argument order (x, v, x', v') as printed. At β = 0 it is v' - v. The only difference: β is
any real, while the paper fixes β >= 0; on β >= 0 the two agree. Verdict: faithful with that one
representation choice (domain of β enlarged).

Witness: —
Verdict: faithful with representation choices — - β ranges over all of ℝ rather than β >= 0. Harmless: the definition agrees with (5.9) at every
  β >= 0, and the base 1 + |x-x'|^2 >= 1 makes the real power well defined for every β, so no
  totalised junk value enters; statements using the kernel fix β (β = 0 in the linear case).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:29Z): none
