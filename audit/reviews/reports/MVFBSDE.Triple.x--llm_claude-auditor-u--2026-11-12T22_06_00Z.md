### RSZ:eq:TrueError, RSZ:eq:cs_3d, RSZ:eq:cs_terminal, RSZ:eq:cs_terminal_3d, RSZ:eq:decouple_lq, RSZ:eq:errorEstimate, RSZ:eq:fbsde_cs, RSZ:eq:fbsde_lq, RSZ:sec5.1:H1-verification, RSZ:sec5.1:H2-verification, RSZ:sec5.1:Z-formula, RSZ:sec5.1:mean-Y, RSZ:sec5.1:parameters, RSZ:sec5.2:beta0-H1-H2, RSZ:sec5.2:beta0-Y1-zero, RSZ:sec5.2:reduction: MVFBSDE.Triple.x
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 9936df4c31ec86e44d7056b968dd979a (pl-fp-v1:f4668278384400b7cb0f6033a40c4baae05afb9fabf79a84831fcd85f3f337ae); source —
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:00Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:24Z):
# Reading (my interpretation): Triple.x

The passages are every Section 5 passage that speaks of a solution triple (X,Y,Z) or
(X,V,Y^1,Y^2,Z^1,Z^2) and its numerical approximation. I read `Triple` as a container for a
triple (forward component, backward component, control/Z component), as in "the solution
triple (X,Y,Z)" (l.3341, l.3374), and `Triple.x` as its first field: the forward component X
(in Section 5.2, the forward state (X,V) in R^{2n}; in 5.1, X in R). Only expectation: the field
returns the X component, with the dimension/type of the forward state, nothing else; it must not
be confused with Y or Z. Nothing in the paper constrains a field projection further.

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

Comparison (verdict recorded 2026-11-12T22:04:17Z):
`Triple n m d` is the Euclidean space over `Fin n ⊕ Fin m ⊕ (Fin m × Fin d)`, i.e. R^n x R^m x
R^{m x d} with the sum inner product (the paper's L^2 norm of (x,y,z)). `Triple.x` returns the
`Sum.inl` block as an element of `Vec n` = R^n: the forward component X. Matches my reading (the
first component of the solution triple, with the forward state's type). In 5.2 it gives the
stacked (X,V) in R^{2n}. Nothing differs.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:26Z): none
