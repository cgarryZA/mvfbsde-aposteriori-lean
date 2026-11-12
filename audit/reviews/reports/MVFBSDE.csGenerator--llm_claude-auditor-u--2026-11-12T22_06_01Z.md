### RSZ:eq:cs_3d, RSZ:eq:cs_terminal, RSZ:eq:fbsde_cs, RSZ:sec5.2:beta0-H1-H2, RSZ:sec5.2:beta0-Y1-zero, RSZ:sec5.2:reduction: MVFBSDE.csGenerator
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash a604a39ea0fb0c473b1884f24f229650 (pl-fp-v1:0f79586b8d35630dacf0042ceff104f98deef21eb574381f1d65ce8de991048e); source source=RSZ:eq:fbsde_cs@1fe27b58f212720ba1ddf386921333f45267b500be6158d09aa1e6d78a085bf1
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:25Z):
# Reading (my interpretation): csGenerator

The generator (b, sigma, f, g) of (5.8) as an instance of the Section 4 continuous MV-FBSDE,
with parameters n, gamma > 0, beta >= 0, sigma in R^{n x n}. Line by line (see the setting
below): b = (v, E[kappa(x,v,X',V')] - y2/(2 gamma)); sigma = (0; sigma); f = (E[d_x kappa(..)]y2 +
E[d_{x'} kappa(X',V',x,v) Y2'], y1 + E[d_v kappa(..)]y2 + E[d_{v'} kappa(X',V',x,v)Y2'] +
2(v - E V')); g = (0, 2(v - E_nu V)). Signs: dY = -f dt + Z dW, and (5.8) prints
dY^i = -( ... ) dt, so f is the bracket itself. Mean-field terms are expectations under the
current joint law, with the "own" variables frozen (|_{(x,v)=(X_t,V_t)}). b does not depend on
y1 or z; f does not depend on z. Expected points to check: 1/(2 gamma) not gamma/2; the factor 2
in f and g; E[V] taken under the law of the forward state at time t (resp. T for g); the
transpose question for d_x kappa when beta > 0; for the law argument the expectations must be of
the corresponding components of mu (a measure on R^{n+m+md} = R^{2n+2n+2n*n}); and the paper's
derivatives are classical derivatives of the explicit kernel (which is smooth for all beta >= 0
since the base 1+|x-x'|^2 >= 1). Integrability of the expectations: for mu in P_2 the
integrands are of linear growth in (v',Y2') and bounded in x', so the expectations are finite.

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
Lean: a `Generator Ω (n+n) (n+n) n` (forward R^{2n}, backward R^{2n}, Brownian dimension n, so
Z in R^{2n x n}), coefficients independent of ω and t; the law argument μ is a measure on
triples, expectations are Bochner integrals over θ' ~ μ.
- b = pairVec(v, ∫ κ(x, v, x'_θ', v'_θ') dμ - (1/(2γ)) y^2): matches (5.8): dX = V dt, drift of
  V = E[κ(x,v,X',V')] at own (x,v) minus y^2/(2γ). b ignores y^1 and z, as printed.
- σ = csDiffusion σ, constant (0; σ): matches.
- f, first block: ∫ ∇_x⟨κ(x,v,x',v'), y^2⟩ dμ (own y^2 frozen) + ∫ ∇_x⟨κ(x',v',x,v), y^2'⟩ dμ
  (derivative in the third argument, own (x,v) in arguments 3-4, integrated (x',v',y^2') in the
  others): this is E[d_xκ]^T y^2 + E[d_{x'}κ(X',V',x,v)^T Y^2']. Second block: y^1 +
  ∫ ∇_v⟨κ(x,v,x',v'), y^2⟩ + ∫ ∇_v⟨κ(x',v',x,v), y^2'⟩ (derivative in the fourth argument)
  + 2(v - ∫ v' dμ). This matches (5.8) term by term (the drift of Y is -f, the printed bracket
  is f), with the paper's "d_x κ ... Y^2" read as the transpose (gradient of ⟨κ, y^2⟩).
- g((x,v), ν) = pairVec(0, 2(v - ∫ v' dν)): matches Y^1_T = 0, Y^2_T = 2(V_T - E V_T).
- 1/(2γ), factor 2, E[V] taken from the law of the forward state: all as printed.
Differences, each a representation choice (detail): (1) the transpose reading of d_xκ Y^2 and
d_{x'}κ Y^2; it coincides with the Jacobian-times-vector reading whenever n = 1 (the only
dimension used with β > 0, l.3912) or β = 0 (both terms vanish), and it is the reading the
Pontryagin derivation (l.3877) requires; (2) laws as arbitrary measures with totalised Bochner
integrals instead of P_2; on P_2 laws all integrands are integrable (κ bounded by |v'-v|,
gradients of linear growth in (v', y^2')); (3) t ranges over ℝ, coefficients are constant in t
and ω. I found no sign, factor or argument-order error.

Witness: —
Verdict: faithful with representation choices — 1. "E[d_x κ(x,v,X,V)] Y^2" and "E[d_{x'} κ(X,V,x,v) Y^2]" are formalised as gradients of
   x |-> ⟨κ(...), y^2⟩, i.e. the transposed Jacobian applied to y^2. The paper's notation leaves
   the transpose implicit. Harmless: for n = 1 (the β > 0 experiments) the Jacobian is 1x1; for
   β = 0 (the linear experiments and the (H.1)/(H.2) claim) both terms are 0; and the transpose is
   what the stated Pontryagin origin gives. A reader who insists on Jacobian-times-vector would
   get a different f only for n >= 2 and β > 0, a case the paper never computes.
2. The law argument is any `Measure` on triples, expectations are Bochner integrals (0 for a
   non-integrable integrand). Harmless on the paper's domain P_2: every integrand is integrable
   for square-integrable laws (κ and its derivatives grow at most linearly in (v', y^2'), and the
   x-dependence is bounded).
3. Time and ω arguments are present (Section 4's random, time-dependent generator) but unused,
   as in (5.8).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:30Z): None in substance: READINGS row 71 resolves the d_x kappa ambiguity by the transpose, as I did.
I would add to the author's account the observation that the two readings coincide for n = 1,
the only dimension in which the paper uses beta > 0, so the choice affects no computation the
paper reports.
