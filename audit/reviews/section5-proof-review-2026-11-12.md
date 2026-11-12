# Section 5: second reading and solution proofs

Reviewer identifier: reviewer-s  
Date: 2026-11-12  
Section 5 revision reviewed: fa3148e125a42259dd7d492f300158276bd1ed05  
Review type: supplemental non-blind AI review

## Status and result

This note checks the new Section 5 account against the supplied arXiv v3 PDF, especially pages 18–20 and 23–25, and the new Lean definitions/types. It supplies mathematical proofs for the solution formulas, including constructive witnesses. **These proofs have not been implemented or checked in Lean.** No Lean compiler is available in this review workspace; no acceptance/refutation mark is added.

The six solution claims have direct proofs below: the three LQ claims under the explicit domain restriction \(c_g\ge0\), and the three linear Cucker–Smale claims. The seventh pending claim, the true-error expansion, first needs a faithful statement and then a separate rate argument. Thus the Section 5 work is not complete merely because every claim has a statement.

The two reported hypothesis defects are supported. The rate claim is not established as a further paper defect by the argument currently in the account. In particular, the current encoding introduces a different control error.

## 1. Fix the reading of (5.5) before a proof or refutation

[PaperSpec/Section5.lean](../../MVFBSDEContinuous/PaperSpec/Section5.lean), declaration \(\mathrm{lq\_true\_error}\), uses \(\mathrm{errGrid}\). Its control term therefore contains \(\bar Z_i\), the conditional time average.

The printed (5.5) instead uses \(Z_i=Z_{t_i}\). In this example the preceding explicit formula supplies the deterministic smooth version \(Z_t=\sigma\eta_t\). The two control terms printed on opposite sides of (5.5) are then **identical**. In general
\[
 \bar Z_i=\frac{\sigma}{\tau_N}\int_{t_i}^{t_{i+1}}\eta_s\,ds
 \ne \sigma\eta_{t_i}.
\]
The difference is not resolved by saying that an arbitrary Itô integrand is defined only almost everywhere: the paper has selected a particular deterministic version here.

**Required change to row 69 and the clause:** state the pointwise-grid error using that canonical version. If the time-average variant is useful, keep it as a separately labelled variant. A failure caused by the difference between these two controls would be a failure of the encoding, not of printed (5.5).

There is a second scope issue. Arbitrary indicator-basis weights for every \(N\) describe a larger collection than outputs certified by the stated Picard/least-squares procedure. Choosing \(C\) after an arbitrary family does not make this the weakest possible reading: a family may grow without bound as \(N\) grows. Record which family and boundedness/convergence assumptions are actually asserted. For a literal computational interval also use \(x_{\min}<x_{\max}\).

### What the squared-error argument proves

Use the canonical \(Z\) above. Write \(A_N\) for the exact squared-error expression and \(B_N\) for the reference expression with \(X^{MS}\). Suppose
\[
 \epsilon_N^2=\max_i(1+\eta_{t_i}^2)\mathbb E|X_{t_i}-X_i^{MS}|^2<\infty.
\]
At each grid point, regard the two \(X,Y\) error pairs as elements of the Hilbert space \(L^2(\Omega;\mathbb R^2)\). The difference of their squared norms has absolute value at most
\[
 2\epsilon_N\sqrt{B_N}+\epsilon_N^2.
\]
Indeed, write the exact error vector as the reference error vector plus its difference, expand the square and apply Cauchy–Schwarz. The same bound holds for the difference of the maxima, because
\(\lvert\max_i a_i-\max_i b_i\rvert\le\max_i|a_i-b_i|\).
The identical control terms cancel. Hence
\[
 \boxed{|A_N-B_N|\le2\epsilon_N\sqrt{B_N}+\epsilon_N^2.}
\]
If a separate strong-error proof gives \(\epsilon_N\le K/N\), this becomes
\[
 |A_N-B_N|\le \frac{2K}{N}\sqrt{B_N}+\frac{K^2}{N^2}.
\]
It gives the advertised \(O(N^{-2})\) remainder if, for example, \(B_N=O(N^{-2})\). If \(B_N\) is merely bounded it gives \(O(N^{-1})\); without boundedness it does not even give that uniform conclusion.

This is an upper bound, not a lower bound demonstrating failure of the sharper rate. A counterexample must establish a nonzero first-order cross term for an admissible approximation family and handle the maximum over time. The existing account's labels “false step” and “harmless for the experiments” outrun the argument supplied there. Neither is established by Cauchy–Schwarz. Keep the rate undecided pending that work.

## 2. The two hypothesis defects: mathematical checks and scope

### The first example

With the paper's chosen constants \(G=1,\alpha=c_g,\beta_1=0\), the strict condition \(\alpha+\beta_1>0\) is exactly \(c_g>0\). Thus \(c_g=0\) already refutes that particular asserted parameter choice. The numerical value \(c_g=0.3\) used in the experiments avoids this omission.

The new Lean negation theorem concerns the **specified constants**. Its type alone should not be summarised as excluding every other choice of constants. There is a further elementary argument for that stronger statement in the scalar example: varying only \(z\) forces \(\beta_1=0\), since the generator is independent of \(z\); varying only \(y\) then forces the nonzero scalar \(G\) to be positive. The terminal inequality requires \(c_gG\ge\alpha G^2\), while \(\alpha>0\). Consequently \(c_g>0\). This additional argument is mathematical here, not a newly checked theorem.

For the explicit formulas, \(c_g\ge0\) suffices for the construction below, even though the strict (H.1) parameter claim needs \(c_g>0\). These are different claims.

### The Cucker–Smale example

For the full state \((x,v)\), the generator has constant diffusion and is independent of \(z\). Compare deterministic triples with the same \(x,y\) and different \(z\). The coefficient monotonicity left side is zero, so nonzero full-rank \(G\) forces \(\beta_1=0\).

Next compare deterministic states with \(y=z=0\), each with its own Dirac law. The backward driver vanishes: the adjoint terms have zero \(y\), and \(v-\mathbb Ev=0\). The other terms are paired with zero \(y,z\) differences. Thus monotonicity forces \(\beta_2=0\). This contradicts \(\beta_1+\beta_2>0\).

This verifies the stated obstruction at interaction parameter \(\beta=0\); the same argument does not use that restriction. The generator is time-independent, so (H.2) still holds. The published text also explicitly asserts (H.1)–(H.2) at \(\beta=0\); see [the published paper](https://doi.org/10.1093/imanum/drad060), Section 5.2.

The consequence is that the paper's theorem under (H.1) cannot be applied to this example by that assertion. It does not show that the example is ill-posed, its explicit formulas are wrong, or its numerical observations fail. The following proof supplies the linear solution independently of (H.1).

## 3. Cucker–Smale reduction, explicit solution and uniqueness

Here \(\beta=0,\gamma>0,T>0\), and the initial data are square-integrable and measurable at time zero. All stochastic statements use the paper's usual Brownian filtration. Equalities of controls are in \(dt\otimes dP\); the explicit formulas choose continuous deterministic versions.

### Reduction

The kernel is \(v'-v\). Its position derivatives vanish, while its two velocity derivatives are \(-I\) and \(I\). The first backward equation has zero driver and terminal value zero. Conditional expectation gives \(Y^1_t=0\). Itô isometry then gives \(Z^1=0\) in \(dt\otimes dP\).

Put \(Y=Y^2,Z=Z^2\). The remaining system is
\[
 dV_t=(\mathbb EV_t-V_t-Y_t/(2\gamma))\,dt+\sigma\,dW_t,
\]
\[
 dY_t=(Y_t-\mathbb EY_t-2(V_t-\mathbb EV_t))\,dt+Z_t\,dW_t,
 \qquad Y_T=2(V_T-\mathbb EV_T).
\]
These signs and means agree with \(\mathrm{csReduced}\) in
[Examples5/CuckerSmale.lean](../../MVFBSDEContinuous/Examples5/CuckerSmale.lean).
This checks the proposed derived system directly against (5.8).

The linear growth of these coefficients, the time-integrated \(L^2\) solution assumptions and the integral equations justify the expectations: the drifts have finite time-integrated squared moments by Jensen; the forward equation then gives all-time \(L^2\) moments, and the terminal relation and backward equation give the same for \(Y\). Continuous versions have the usual \(L^2\) maximal bounds. This is a formal proof obligation, not an extra assumption to insert silently.

Taking expectations now yields \(\mathbb EY_t=0\) and
\(\mathbb EV_t=m_0:=\mathbb Ev_0\). For \(U=V-m_0\),
\[
 dU_t=(-U_t-Y_t/(2\gamma))\,dt+\sigma\,dW_t,\qquad
 dY_t=(Y_t-2U_t)\,dt+Z_t\,dW_t.
\]

### Global Riccati solution

Let
\[
 r=\sqrt{1+1/\gamma},\qquad a_+=2\gamma(r-1),\qquad
 a_-=-2\gamma(r+1),
\]
\[
 q(t)=\frac{2-a_+}{2-a_-}e^{-2r(T-t)},\qquad
 a(t)=\frac{a_+-q(t)a_-}{1-q(t)}.
\]
Since \(0<a_+=2/(r+1)<1<2\) and \(a_-<0\), we have \(0<q(t)<1\) on \([0,T]\), and \(a_+\le a(t)\le2\). Direct differentiation gives
\[
 a'=2a+a^2/(2\gamma)-2,\qquad a(T)=2.
\]
No pole occurs. If two \(C^1\) functions solve this terminal-value problem, their difference \(w\) satisfies
\[
 w'=\left(2+\frac{a+\widetilde a}{2\gamma}\right)w,\qquad w(T)=0.
\]
An integrating factor proves \(w=0\). Thus the explicit \(a\) is also the unique function quantified over by \(\mathrm{IsCsRiccati}\).

### Constructive solution

Set \(A(t)=\int_0^t(1+a(s)/(2\gamma))\,ds\) and
\[
 U_t=e^{-A(t)}
 \left(v_0-m_0+\int_0^t e^{A(s)}\sigma\,dW_s\right).
\]
Then define
\[
 V_t=m_0+U_t,\quad Y^2_t=a(t)U_t,\quad Z^2_t=a(t)\sigma,
 \quad X_t=x_0+\int_0^tV_s\,ds,\quad Y^1=Z^1=0.
\]
The coefficients on the finite interval are deterministic and bounded. The Itô isometry gives square integrability, and \(\mathbb EU_t=0\). The deterministic product rule verifies the two reduced equations and their terminal condition. This is an explicit witness for the three solution claims, with nonzero stochastic data when \(\sigma\ne0\).

### Identification of every solution

For any solution of the reduced system, define \(D_t=Y_t-a(t)U_t\). Substituting its equations and the Riccati equation gives
\[
 dD_t=(1+a(t)/(2\gamma))D_t\,dt+(Z_t-a(t)\sigma)\,dW_t,
 \qquad D_T=0.
\]
Therefore \(e^{-A(t)}D_t\) is a square-integrable martingale with terminal value zero. Conditional expectation gives \(D_t=0\) for every \(t\), and Itô isometry gives \(Z=a\sigma\) almost everywhere. The forward equation then has the unique integrating-factor solution displayed above.

This proves the content of \(\mathrm{cs\_Y1\_zero}\), \(\mathrm{cs\_reduction}\) and \(\mathrm{cs\_3d}\) in ordinary mathematics. It requires only the deterministic product rule for an Itô process, martingale conditional expectation, isometry and elementary ODE algebra. It does not require a general FBSDE uniqueness theorem under (H.1).

## 4. Linear example: formulas and witnesses for \(c_g\ge0\)

Write \(c=c_\alpha>0,\ h=\bar h>0,\ c_x>0,\sigma>0\). The following argument covers the other printed positive parameters and \(c_g\ge0\). It does not assign artificial values to rational expressions at poles when \(c_g<0\).

### Denominators and deterministic equations

The printed \(\eta\) is smooth on \([0,T]\): writing \(r=\sqrt{c_x/c}\), its denominator is
\[
 cr-c_g+(cr+c_g)e^{2r(T-t)}
 =2cr+(cr+c_g)(e^{2r(T-t)}-1)>0.
\]
It solves \(\eta'=\eta^2/c-c_x,\ \eta(T)=c_g\).

For \(\bar\eta\), use \(B=1/c,\ C=c_x\) and the printed \(\delta^\pm\). We have \(\delta^-<0<\delta^+\). With \(E=e^{(\delta^+-\delta^-)(T-t)}\ge1\), its denominator
\[
 \delta^-E-\delta^+-c_gB(E-1)
\]
is strictly negative. Direct differentiation gives
\[
 \bar\eta'=\bar\eta^2/c-(h/c)\bar\eta-c_x,\qquad \bar\eta(T)=c_g.
\]
Both functions are bounded and smooth on the compact interval.

Define
\[
 m_X(t)=x_0e^{-(1/c)\int_0^t\bar\eta(s)\,ds},\qquad
 m_Y(t)=\bar\eta(t)m_X(t),\qquad
 \xi(t)=(\bar\eta(t)-\eta(t))m_X(t).
\]
Differentiating gives
\[
 m_X'=-m_Y/c,\qquad m_Y'=-c_xm_X-(h/c)m_Y,
\]
\[
 \xi'=(\eta/c)\xi-(h/c)m_Y,\qquad \xi(T)=0.
\]
The last linear terminal-value problem yields exactly the integral formula
\[
 \xi(t)=\frac h c\int_t^T m_Y(s)
       e^{-(1/c)\int_t^s\eta(u)\,du}\,ds.
\]

### Constructive solution

Set \(J(t)=c^{-1}\int_0^t\eta(s)\,ds\) and
\[
 U_t=e^{-J(t)}\int_0^t e^{J(s)}\sigma\,dW_s,\qquad
 X_t=m_X(t)+U_t,\qquad Y_t=m_Y(t)+\eta(t)U_t,\qquad Z_t=\sigma\eta(t).
\]
The deterministic coefficients are bounded on the horizon; all processes have the required integrability. The Itô product rule and the displayed ODEs give
\[
 dX_t=-Y_t/c\,dt+\sigma\,dW_t,\qquad
 dY_t=-(c_xX_t+(h/c)m_Y(t))\,dt+Z_t\,dW_t.
\]
Also \(X_0=x_0,\ Y_T=c_gX_T\) and \(\mathbb EY_t=m_Y(t)\). Thus the process is a solution with the printed decoupling field and mean.

### Identification of every solution

The linear growth bound and the integral equations first supply all-time \(L^2\) moments, as in the preceding section. For an arbitrary solution let \(p=\mathbb EX,\ q=\mathbb EY\). Their ODEs are the displayed mean equations, with \(p(0)=x_0,\ q(T)=c_gp(T)\). The difference \(q-\bar\eta p\) solves
\[
 (q-\bar\eta p)'=((\bar\eta-h)/c)(q-\bar\eta p),\qquad
 (q-\bar\eta p)(T)=0.
\]
Hence \(p=m_X,q=m_Y\).

For \(D=Y-\eta X-\xi\), the product rule gives
\[
 dD_t=(\eta(t)/c)D_t\,dt+(Z_t-\sigma\eta(t))\,dW_t,\qquad D_T=0.
\]
The square-integrable martingale \(e^{-J(t)}D_t\) has zero terminal value. Conditional expectation and Itô isometry give \(D_t=0\) and \(Z=\sigma\eta\) almost everywhere. This proves the three explicit-solution claims for the \(c_g\ge0\) clauses and supplies their witnesses without invoking (H.1) uniqueness.

The existing clauses quantify over unrestricted \(c_g\). Add distinct domain-restricted clauses and keep the unrestricted/pole issue visible. Lean's value for division by zero is not a faithful extension of an undefined printed formula.

## 5. Additional readings and completion criteria

| Row | Disposition |
|---|---|
| 65 | The scalar generator and signs match (5.1). The missing \(c_g\) condition must remain explicit. |
| 66 | The formulas transcribe correctly, but add non-pole/domain-restricted clauses. The deterministic control version is available; distinguish it from arbitrary representatives. |
| 67 | The hybrid recursion is appropriate. An interval intended as a partition should have \(x_{\min}<x_{\max}\). |
| 68 | Conditioning on fixed samples gives a deterministic optimisation problem. Re-use of a bound summation index is at most a notational issue, not a mathematical error. |
| 69 | Requires correction: \(Z_{t_i}\) was replaced by \(\bar Z_i\), and arbitrary families need an explicit scope assessment. |
| 70 | The estimator cancellation is valid for fixed coefficients; distinguish this exact identity from the statistical error of estimating the law. |
| 71 | The adjoint transpose convention should remain declared. At \(\beta=0\) it causes no ambiguity in the reduction checked above. |
| 72 | The proposed reduced system is correct, and the Riccati/solution proof above removes reliance on (H.1) uniqueness. |
| 73 | The cube has unit volume. The initial-law representation is reasonable; the initial measurability and independence belong to the setting. |
| 74 | The exact-law loss identities are algebraic. They do not certify particle-estimation accuracy or numerical convergence. |

Equations (5.1)–(5.12) were checked against the PDF: the Cucker–Smale system is (5.8). Do not retain the conflicting inventory title.

The supplied [symbolic check](section5-algebra-check.py) verifies the two LQ Riccati identities and terminal values, and the Cucker–Smale Riccati identity and terminal value, by rational symbolic simplification. It was run successfully with SymPy 1.14.0. This is an algebra cross-check, not a replacement for Lean, regularity or stochastic arguments.

**Next deliverables are proofs, not more declaration coverage:**

1. Correct the (5.5) reading and add explicit non-pole LQ variants.
2. Formalise the deterministic integrating-factor product rule and the zero-terminal \(L^2\) martingale consequence once.
3. Implement the Riccati identities, denominator bounds, and explicit stochastic witnesses above.
4. Close the six corresponding solution clauses with exact types and the appropriate almost-everywhere statements.
5. Resolve the rate using the corrected reading: prove the required cross-term cancellation or produce an admissible counterexample. The mixed-error estimate in Section 1 is already proved mathematically here.
6. Run the full Lean build and axiom checks, then obtain statement reviews. General acceptance of the printed Section 5 text remains distinct from acceptance of repaired clauses.

The outstanding Lean work remains outstanding after this review. The mathematical arguments supplied here are intended to make that work concrete and to prevent a translation error or a weak upper bound from being reported as a further paper refutation.
