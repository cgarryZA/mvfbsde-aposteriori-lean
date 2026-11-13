# The missing strong Euler bound for the corrected (5.5)

Reviewer: reviewer-s. Date: 2026-11-13.

This is a non-blind AI supplemental derivation against main at
`ee438e646a070cd3dfe84c82fe333e0c864065b3`. It supplies the mathematical proof and a Lean
handoff for `Acceptance.LqStrongBound`. It is not a kernel-checked proof, a blind statement
review, or a change to any MachineChecked marker. No Lean compiler is available in this
review workspace.

The proof below completes the mathematical implication from the decoupling identity to the
strong bound, including the moment bootstrap, local-error cancellation, and a constant valid
for every `N >= 1`. Section 6 also derives the decoupling identity mathematically; its
deterministic product-rule bridge remains a Lean task in the explicit-solution work stream.

## 1. Exact target and dependencies

Use the scalar coordinates of the one-dimensional processes. Put

\[
c=c_\alpha>0,\quad h=\bar h>0,\quad g=c_g\ge0,\quad
k=\sqrt{c_x/c},\quad a=ck,\quad m(t)=\mathbb E Y_t.
\]

The other parameters have the positivity required by `PaperSpec.lq_true_error_relative`.
Fix one solution of (5.1) on `[0,T]`. Write `eta`, `xi` for the repository's `lqEta`, `lqXi`
with this actual mean `m`. The Euler reference in `Examples5/Hybrid.lean` is exactly

\[
U_0=x_0,\qquad
U_{i+1}=U_i-\frac{\tau}{c}(\eta_iU_i+\xi_i)+\sigma\Delta W_i,
\qquad \tau=T/N,\quad t_i=i\tau.
\]

Assume initially the decoupling identity, for each deterministic `t` almost surely:

\[
Y_t=\eta_tX_t+\xi_t. \tag{D}
\]

We will prove, with one finite `K > 0` independent of `N` and `i`,

\[
\mathbb E|X_{t_i}-U_i|^2+
\mathbb E|Y_{t_i}-(\eta_iU_i+\xi_i)|^2\le (K/N)^2.
\tag{SB}
\]

This is precisely `Acceptance.LqStrongBound`, after the scalar/`Vec 1` conversions.
No closed formula for `m`, no `lqEtaBar`, no general pointwise formula for `Z`, and no
monotonicity inequality involving `h` are needed in this implication. In particular, the
argument includes `g=0`. It does not settle negative terminal coefficients.

The constant may depend on the fixed solution through its finite time-integrated second
moment. That is allowed: both `LqStrongBound` and the corrected rate clause choose the constant
after the solution and before the approximation family. There is no claim here of uniformity
over solutions or parameter sets.

## 2. Deterministic coefficient bounds without a circular moment argument

For `0 <= t <= T`, set `E_t = exp(2k(T-t))`. The repository's formula simplifies to

\[
\eta_t=a\frac{(a+g)E_t-(a-g)}{(a+g)E_t+(a-g)}.
\]

The denominator is at least `2a > 0`. The numerator inside the fraction is nonnegative.
With `H=a+g`, the identity

\[
H\big((a+g)E+(a-g)\big)
-a\big((a+g)E-(a-g)\big)
=2a^2+g(a+g)(E-1)
\]

proves `0 <= eta_t <= H`. Differentiating gives

\[
\eta'_t=\eta_t^2/c-c_x,\qquad \eta_T=g.
\]

Thus `eta` is Lipschitz on `[0,T]` with constant

\[
L_\eta=H^2/c+c_x.
\]

Let

\[
Q=\int_0^T\mathbb E|Y_r|^2\,dr<\infty.
\]

At this stage finiteness holds for almost every time; do not infer a supremum bound from
`InM2`. Joint measurability, Tonelli, and Jensen give a measurable integrable `m` with

\[
\int_0^T |m(r)|\,dr\le\sqrt{TQ}.
\]

The repository uses a totalised Bochner integral for `m(r)`; on any exceptional time section
where integrability has not yet been proved, this causes no problem for these time integrals.

Because `eta >= 0`, its exponential kernel has absolute value at most one. Consequently

\[
|\xi_t|\le B_\xi:=\frac{h}{c}\sqrt{TQ}
\qquad(0\le t\le T). \tag{1}
\]

The forward equation and the constant-integrand Itô identity give

\[
X_t=x_0-c^{-1}\int_0^tY_r\,dr+\sigma(W_t-W_0),
\]

at each deterministic time almost surely. Time Cauchy--Schwarz yields the uniform bound

\[
\mathbb E|X_t|^2\le
B_X^2:=3\left(x_0^2+\frac{TQ}{c^2}+\sigma^2T\right).
\tag{2}
\]

Now, and only now, use (D) and (1) to obtain

\[
\mathbb E|Y_t|^2\le B_Y^2:=2H^2B_X^2+2B_\xi^2
\qquad(0\le t\le T). \tag{3}
\]

Take `B_X`, `B_Y` to be the nonnegative square roots. This also proves
`|m(t)| <= B_Y` at every time, including both endpoints.

For `0 <= t <= u <= T`, splitting the defining integral of `xi` gives

\[
\xi_t=e^{-c^{-1}\int_t^u\eta_v\,dv}\xi_u
+\frac{h}{c}\int_t^u m(r)e^{-c^{-1}\int_t^r\eta_v\,dv}\,dr.
\]

Using `0 <= 1-exp(-v) <= v` for `v >= 0`, it follows that

\[
|\xi_t-\xi_u|\le L_\xi|t-u|,
\qquad L_\xi=\frac{HB_\xi+hB_Y}{c}. \tag{4}
\]

This obtains the needed Lipschitz bound without differentiating `m`, solving its ODE, or
assuming a uniform second moment at the beginning of the argument.

## 3. Local errors and the one cancellation that must be retained

Set `e_i=X_(t_i)-U_i` and `q_i=1-tau*eta_i/c`. Subtract the Euler recursion from the exact
forward equation, insert (D), and split the increment of `X` using its original forward
equation. The result is

\[
e_{i+1}=q_i e_i+S_i+J_i,
\tag{5}
\]

where the two local terms are

\[
S_i=-\frac1c\int_{t_i}^{t_{i+1}}
\left[(\eta_r-\eta_i)X_r
-\frac{\eta_i}{c}\int_{t_i}^rY_v\,dv
+\xi_r-\xi_i\right]dr,
\]

\[
J_i=-\frac{\sigma\eta_i}{c}
\int_{t_i}^{t_{i+1}}(W_r-W_{t_i})\,dr.
\]

For `r >= t_i`, (3) implies

\[
\mathbb E\left|\int_{t_i}^rY_v\,dv\right|^2
\le B_Y^2(r-t_i)^2.
\]

Using `(u+v+w)^2 <= 3(u^2+v^2+w^2)`, then time Cauchy--Schwarz and (2)--(4), gives

\[
\mathbb E S_i^2\le D_0\tau^4,
\qquad D_0=\frac{L_\eta^2B_X^2+H^2B_Y^2/c^2+L_\xi^2}{c^2}.
\tag{6}
\]

The factor `3` cancels the `1/3` in the integral of `(r-t_i)^2`. For the Brownian term, the
same time Cauchy--Schwarz inequality and `E|W_r-W_(t_i)|^2 = r-t_i` suffice:

\[
\mathbb E J_i^2\le J_0\tau^3,
\qquad J_0=\frac{\sigma^2H^2}{2c^2}.
\tag{7}
\]

The exact Brownian integral variance would replace `1/2` by `1/3`, but is unnecessary.
This proof therefore needs neither stochastic Fubini nor a new exact covariance formula for
integrated Brownian motion.

Crucially, `e_i` is square-integrable and `F_(t_i)`-measurable. The latter follows from
adaptedness of `X` and induction on the Euler recursion. The Brownian martingale property
therefore implies

\[
\mathbb E[e_iJ_i]=-
\frac{\sigma\eta_i}{c}\int_{t_i}^{t_{i+1}}
\mathbb E[e_i(W_r-W_{t_i})]\,dr=0. \tag{8}
\]

Ordinary Fubini is justified, for example, by
`E|e_i(W_r-W_(t_i))| <= ||e_i||_2 sqrt(r-t_i)`. No independence of `S_i` and `J_i` is asserted
or required. Bounding the sum of the Brownian local terms by the triangle inequality alone
would lose the desired order.

## 4. Global bound for every grid, with an explicit constant

Let `v_i=E e_i^2` and `A=H/c`. Apply the weighted square inequality to
`(q_i e_i+J_i)+S_i`, with weight `tau`, and use (8) inside the first square:

\[
\begin{aligned}
v_{i+1}
&\le(1+\tau)(q_i^2v_i+\mathbb EJ_i^2)
 +(1+\tau^{-1})\mathbb ES_i^2\\
&\le(1+\tau)(1+A\tau)^2v_i
 +(1+\tau)(D_0+J_0)\tau^3\\
&\le e^{(1+2A)\tau}v_i+F\tau^3,
\end{aligned}
\tag{9}
\]

where `F=(1+T)(D_0+J_0)`, since `0 < tau <= T`. The bound
`|q_i| <= 1+A*tau` does not require a small-step stability restriction. With `v_0=0`,
induction and `i*tau <= T` give

\[
v_i\le F\tau^3\sum_{j=0}^{i-1}e^{(1+2A)j\tau}
\le FT e^{(1+2A)T}\tau^2.
\tag{10}
\]

At each grid point, (D) makes the `Y` error exactly `eta_i e_i`. Hence (SB) follows with

\[
K=1+\sqrt{(1+H^2)F T^3e^{(1+2H/c)T}}>0.
\tag{11}
\]

All constants in (11) are fixed before `N`. The unused extra `1` ensures strict positivity
even in a degenerate instance. The bound is for `max_i E|e_i|^2`, as the target requires;
there is no need to prove the stronger and different quantity `E max_i |e_i|^2`.

## 5. Almost-sure identities and integrability in the Lean translation

The `SolvesMVFBSDE` equations and (D) are stated as `forall t, ae omega`, not as one pathwise
identity simultaneously at every real time. A valid implementation can keep that form:

1. At the finitely many grid times, intersect the finitely many null sets.
2. For the time integrals in (5), use joint measurability and Fubini to obtain the identities
   for `dt x dP`-almost every pair. This is enough to replace their integrands.
3. The nested integral of `Y` is well-defined almost surely by its time-integrated second
   moment. Bounds (2), (3), and (6) provide the later square-integrability statements.
4. For (8), use the original adapted `X_(t_i)` and the adapted Euler values. There is no need
   to prove adaptedness of an auxiliary continuous modification of `X`.
5. If the existing library works with `contW`, replace it by the coordinate of `S.gridW` only
   at the required deterministic grid times, using their almost-sure equality.

In particular, do not interchange `forall t` with `ae omega` by taking an uncountable
intersection, and do not use a continuous representative to silently change the grid values.

## 6. The decoupling bridge does not need the explicit mean formula either

This is the ordinary mathematical derivation for the dependency (D), not a claim that its
Lean bridge already exists.

Before using (D), the forward equation already gives (2). Also, the original `InM2` bounds
for `X,Y` imply that `f_r=c_x X_r+(h/c)m(r)` is in time-probability `L2`. This identification
of the law integral is needed only for almost every time, where the triple is square
integrable. The terminal value `g X_T` is square-integrable by (2). The backward equation
and the Itô isometry then give `Y_t` square-integrable for each `t`.

Taking expectations in the backward equation is now justified and gives

\[
m(t)=g\mathbb EX_T+\int_t^T\left(c_x\mathbb EX_r+(h/c)m(r)\right)dr.
\]

Its integrand is integrable, so `m` is absolutely continuous, in particular continuous.
The defining integral of `xi` then gives

\[
\xi'_t=\eta_t\xi_t/c-(h/c)m(t),\qquad \xi_T=0.
\]

The deterministic product rule applied to `R=Y-eta*X-xi` yields

\[
dR_t=(\eta_t/c)R_t\,dt+(Z_t-\sigma\eta_t)\,dW_t,
\qquad R_T=0.
\]

Set `p(t)=exp(-c^(-1) integral_0^t eta)`. This is deterministic, strictly positive and bounded.
The process `p(t)R_t` is a square-integrable martingale: its drift is zero and its stochastic
integrand `p(t)(Z_t-sigma*eta_t)` is square-integrable. Therefore

\[
p(t)R_t=\mathbb E[p(T)R_T\mid\mathcal F_t]=0,
\]

which proves (D) at each deterministic time. One can first construct the continuous
semimartingale representatives from the integral equations and then transfer these equalities
back at each time. This only needs the deterministic product rule, not a full nonlinear
Itô formula, an explicit formula for `m`, or a new uniqueness theorem for the FBSDE.

## 7. Concrete Lean handoff

The names below are proposed new lemmas unless explicitly described as existing.

1. In a new `MVFBSDEContinuous/Examples5/LQStrong.lean`, prove the coefficient bounds:
   `lqEta_nonneg_le`, `lqEta_lipschitzOn`, and the integral-splitting identity for `lqXi`.
   Keep their constants independent of the grid.
2. Prove the moment bootstrap (1)--(3), then `lqXi_lipschitzOn`, from `hsol` and (D).
   Existing `ItoStep.lintegral_meanSq_lt_top` in `TimeError/Solution.lean` and
   `itoIntegral_oneMat_const` in `Examples5/LQSolution.lean` are relevant starting points.
3. Prove `lqXMS_adapted` and `lqXMS_memLp` by `Fin.induction`. The existing
   `Acceptance.measurable_lqXMS` proves ambient measurability only; (8) needs measurability
   with respect to `S.filtration (gridTime T N i)`.
4. Prove the local recursion and (6)--(8), then the elementary finite induction (9)--(10).
   Existing `ItoStep.sq_setLIntegral_le` in `TimeError/Drift.lean` supports the time
   Cauchy--Schwarz estimates. No exact integrated-Brownian variance lemma is required.
5. Expose a theorem, schematically:

   ```lean
   -- Proposed interface, not compiled Lean.
   theorem lqStrongBound_of_decouple
       (hT : 0 < T) (hc : 0 < cα) (hcx : 0 < cx) (hh : 0 < h)
       (hg : 0 ≤ cg)
       (hsol : SolvesMVFBSDE S T (lqInit x0)
         (lqGenerator Ω cα s cx h cg) X Y Z)
       (hdec : ∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
         Y t ω 0 = lqEta cα cx cg T t * X t ω 0
           + lqXi cα cx h cg T (fun r => ∫ ω', Y r ω' 0 ∂P) t) :
       Acceptance.LqStrongBound S x0 T cα s cx h cg X Y
   ```

   Arrange imports so the module defining `LqStrongBound` does not import a module that
   imports it back. Either place this wrapper in a new acceptance module importing
   `Acceptance/Section5Relative.lean`, or move only the predicate to a lower-level module.
6. Apply the general decoupling result for `cg >= 0` to discharge `hdec`, then feed the result
   into the existing `lq_true_error_relative_of_forall_strongBound`. That existing theorem
   supplies `C=2K+8K^2` and already puts `C` before all approximation choices.
7. Build, check the final theorem's type, inspect `#print axioms`, and obtain the appropriate
   review before adding any acceptance status. Do not strengthen a `cg >= 0` theorem into
   the unrestricted printed `lq_decouple` clause.

## Checks and scope

The coefficient Riccati identity, terminal value, numerator identity for the bound `H`, the
drift of `R`, and the local-error splitting were independently simplified with SymPy 1.14.0;
all residuals were exactly zero. These are algebra checks, not checks of the measure-theoretic
arguments or a substitute for Lean. No simulation is used as proof of the rate.

This handoff proves the corrected comparison mathematically once the displayed stochastic
arguments are carried out, and identifies the exact remaining Lean obligations. It neither
proves a convergence rate for the paper's Picard/regression outputs nor enlarges the scope of
the existing counterexample. In particular, it preserves the distinction between arbitrary
approximations of the displayed form and the outputs of a specific algorithm.
