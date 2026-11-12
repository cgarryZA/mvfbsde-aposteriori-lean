### RSZ:eq:cs_3d: MVFBSDE.IsCsRiccati
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 6b312951de9241cbad72b37c00af9c9c (pl-fp-v1:40d6747d84ec7a6fde5d08ba447f24b312ef0f84c952fa57bdc38fefa8eb354b); source —
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:25Z):
# Reading (my interpretation): IsCsRiccati

(5.11), l.4001-4003: alpha : [0,T] -> R (written a in the ODE) satisfies
a'(t) - 2 a(t) - a(t)^2/(2 gamma) + 2 = 0 with a(T) = 2. Parameters: gamma > 0 (the paper's list
at l.3990 includes a typo "0,2"; gamma = 0 would make the ODE undefined), T > 0. Expected as a
predicate on a function a: differentiable on [0,T] (one-sided at the ends, or on an open
neighbourhood), with the ODE at each t in [0,T] and the terminal value 2. The ODE in the form
a' = 2a + a^2/(2gamma) - 2. Edge cases: what happens at the endpoints (one-sided derivative vs
derivative of an extension) and whether a solution on all of [0,T] exists. By my
computation it does: the right side 2a + a^2/(2gamma) - 2 has a positive root
a+ = -2gamma + 2 sqrt(gamma^2+gamma) < 2, and backward from a(T) = 2 the solution decreases
towards a+ and stays bounded; existence is not claimed in the text. I checked by hand that the ODE is what the ansatz
Y^2 = a(V-EV) requires (derivation in csReduced reading). Notation: a scalar function; Z^2 =
sigma a_t is a matrix.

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

Comparison (verdict recorded 2026-11-12T22:04:20Z):
Lean: for all t in [0,T], `HasDerivWithinAt a (2 a t + a t^2/(2γ) - 2) (Icc 0 T) t`, and
a T = 2. That is a' = 2a + a^2/(2γ) - 2, i.e. a' - 2a - a^2/(2γ) + 2 = 0 on [0,T] with
one-sided derivatives at the ends, and a_T = 2: my reading of (5.11). I verified by hand that
this ODE is the one the ansatz Y^2 = a(V - EV) produces from the reduced system. Representation
choices: derivative within [0,T]; γ and T unconstrained (γ = 0 makes a^2/0 = 0 in Lean; T < 0
makes the ODE clause vacuous). The paper has γ > 0, T = 1.

Witness: —
Verdict: faithful with representation choices — 1. Derivative within [0,T] (one-sided at 0 and T): the natural meaning of an ODE on a closed
   interval; harmless.
2. γ and T are arbitrary reals. For γ = 0 Lean's division by zero gives a different ODE, and for
   T < 0 only a T = 2 remains. Harmless for the paper's use (γ in {0.2, 0.3, 0.5}, T = 1) provided
   statements that use it assume γ > 0 and T > 0.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:31Z): none
