# Rereading the findings with the paper presumed correct

Reviewer: reviewer-s. Date: 2026-11-13.

This is a non-blind AI supplemental review of main at
`3ace5a142e301bf6fe9f564a186d76691806c833`.
It deliberately looks for stronger charitable readings of the paper and weaknesses in the
audit. It does not replace a blind review or change any MachineChecked marker. There is no
Lean compiler in this review workspace; the mathematical and source checks below are not a
fresh kernel rebuild.

## Assessment

Several findings can be understood as missing conventions or restrictions rather than
failures of the intended mathematical framework. The strongest surviving literal objection is
the terminal-insensitive continuous error in (4.1), when combined with the unrestricted
quantifier in Theorem 4.2 (journal Theorem 4.3). Even this estimate has a valid restricted
version for familiar recursive approximation classes.

The audit should distinguish a formula false under its literal quantifiers, an intended result
recoverable by a routine convention, and an allegation about an algorithm's actual outputs.
These are materially different conclusions.

## 1. Could the terminal counterexample be outside the paper's class?

The supplied arXiv v3 PDF was checked visually at (4.1) and read together with Definition 2.1,
Theorem 4.2 and its proof.

- Definition 2.1 makes S_N a space of adapted square-integrable grid tuples, with a martingale
  condition on M. It says the processes are constant on [t_i,t_(i+1)), for i<N.
- It separately defines what it means for a member of S_N to solve the discrete equations.
  Membership alone therefore does not impose those equations.
- S_N^0 imposes M=0. It does not add a terminal constraint or a last-step recursion.
- Equation (4.1) compares the exact process at times t in [t_i,t_(i+1)] with the fixed grid
  values Xhat_i,Yhat_i for i<N. Including T in the last interval includes X_T,Y_T, but still
  does not include Xhat_N,Yhat_N.
- Theorem 4.2 explicitly quantifies over every triple in S_N^0.
- The proof's (4.6) uses the maximum of the grid errors through index N; the later passage
  to ERR does not supply control of those two missing values.

The corresponding Lean definitions agree on this point:
`InSN0` adds only M=0 to `InSN`; `errCont` uses `Fin N` and
`i.castSucc`; `PaperSpec.reliable_T` quantifies over every such triple.

The current Lean refutation uses b=-y, sigma=-z, f=x, g=x, initial value zero, the zero exact
solution and Xhat_N=1 with all other approximate values zero. Its generator satisfies the
full monotonicity and Lipschitz conditions, is adapted, and has zero time modulus. The
completed Brownian setting and the filtration identification now have explicit source
declarations. This inspection found no new probability-space obstruction. The deterministic
counterexample also works directly on ordinary completed Wiener space, independently of the
library's construction.

### Exact terminal conditions do not suffice

The particular Lean example fails the terminal condition, but that is not essential.
Set Xhat_i=Yhat_i=0 for i<N, Xhat_N=Yhat_N=a, and Zhat=0. With the same generator:

- the initial condition and Yhat_N=g(Xhat_N) hold exactly;
- ERR=R_pi=0 and the coefficient time modulus is zero;
- the final cumulative forward and backward residuals are both a, so E_pi=2a^2.

This uses one space, filtration and generator for every N. Taking a=a_N tending to zero
also gives a convergent family, yet the printed bound fails at every N with a_N nonzero.
Thus neither exact boundary data nor mere convergence removes the problem.

Càdlàg regularity would not exclude a jump at T. Requiring Xhat_N=Xhat_(N-1) and
Yhat_N=Yhat_(N-1), or including the endpoint values in the error, would remove this
counterexample, but neither convention occurs in the displayed definition.

### The issue does not require a zero solution or zero effective diffusion

A further ordinary mathematical example uses T=1, x0=0, b=-y, sigma=1, f=x, g=x.
It satisfies H.1 with G=1, alpha=1, beta_1=0, beta_2=1, L=1, and H.2 with modulus zero.
The solution is the Ornstein–Uhlenbeck process
dX=-X dt+dW, Y=X, Z=1.

Use its exact grid values before T, Zhat_i=1, and shift both terminal values by a nonzero
constant a. Again the initial and terminal conditions hold. ERR=R_pi=O(1/N):
the control error is zero and the OU increments have uniformly O(1/N) second moments
on each cell. Each final cumulative residual is

a + sum_i integral_(t_i)^(t_(i+1)) (X_(t_i)-X_s) ds.

The integral sum has mean zero, so E_pi is at least 2a^2. The printed right-hand side
tends to zero. This example is not formalised here; it checks that the mathematical
objection is not an artefact of the zero instance.

## 2. A genuine way to recover the endpoint estimate

There is an important narrower approximation class for which omitted terminal terms can be
controlled rather than added to the error definition.

Suppose the coefficients are adapted, satisfy the paper's Lipschitz/time assumptions, and
the approximation obeys the forward Euler step. Write i=N-1 and delta X_N=Xhat_N-X_T.
Subtracting the continuous equation over the last cell gives

delta X_N = Xhat_i-X_(t_i)
  + integral_(t_i)^T (b(t_i,Thetahat_i,Law(Thetahat_i))-b(s,Theta_s,Law(Theta_s))) ds
  + integral_(t_i)^T (sigma(t_i,Thetahat_i,Law(Thetahat_i))
                      -sigma(s,Theta_s,Law(Theta_s))) dW_s.

Cauchy–Schwarz, the Itô isometry, Lipschitz continuity, the synchronous law coupling
and H.2 bound its second moment by C(ERR+omega(tau)^2), for bounded tau.
The starting error is in ERR; the integrals of the state, value and control discrepancies
over the last cell are also controlled by ERR.

There are then two ways to control the terminal value error:

1. If Yhat_N=g(Xhat_N,Law(Xhat_N)), the terminal Lipschitz bound gives
   E|Yhat_N-Y_T|^2 <= 4L^2 E|Xhat_N-X_T|^2.
2. If the approximate backward component obeys its forward Euler recursion, subtraction
   of the exact backward equation over the last cell gives the analogous bound directly,
   using ERR to control the Z error.

Consequently ERR_pi is bounded by C(ERR+omega(tau)^2) for these restricted classes.
The already valid grid-error efficiency estimate therefore gives the corresponding
efficiency estimate with ERR, with the usual path-regularity remainder.

The hybrid approximation (5.3) has the first structure, and the deep BSDE recursion (4.7)
has the second. This does not retroactively add hypotheses to the theorem's universal
quantifier. It does show why the literal counterexample need not undermine the estimators
used in the numerical experiments.

This recovery argument is supplied as mathematics, not a new Lean acceptance theorem.

## 3. Other findings under a charitable reading

### Adaptedness

The proof of Theorem 3.1 explicitly invokes adaptedness of the coefficients. Treating
non-anticipation as part of the intended meaning of random SDE coefficients excludes the
anticipating-coin examples. The printed measurable-function assumption does not by itself
imply that property, but the counterexamples concern the omission, not the intended adapted
theory. Multiple affected clauses should remain grouped as one omission.

### Positive terminal cost in Section 5.1

The prose lists the positive parameters but omits c_g. Reading c_g as a positive terminal
penalty restores the stated H.1 verification, and the reported experiments use c_g=0.3.
At c_g=0 the literal claimed constants fail alpha+beta_1>0. This is best communicated as a
missing parameter qualification, not evidence that the reported LQ example is invalid.

### Bernoulli representation

The scalar Bernoulli walk has the representation property. The refutation concerns the
specific multidimensional interpretation with independent two-valued coordinates, whose
products introduce additional martingale directions. The wording need not have intended
that interpretation. It does not refute the conditional assertion that the representation
property forces M=0.

### The first-order discrepancy in (5.5)

The fixed-field counterexample shows that an arbitrary approximation of the form (5.3)
need not have the displayed O(N^-2) reference substitution. It has not been shown to be a
Picard/regression output. The surrounding algorithm discussion makes that narrower reading
a serious qualification, not a negligible formality.

The printed rate can hold when the approximation's squared error is O(N^-2), or when an
additional cancellation controls the mixed term. Neither condition follows for all arbitrary
displayed weights. The bounded-family refutation does not determine the accuracy of the
reported experiments. The proper-interval transfer described in the preceding review remains
external to the inspected Lean counterexample.

### Cucker–Smale

The beta=0 coefficients are affine and deterministic. The full stated H.1 monotonicity
condition nevertheless fails: constant diffusion forces beta_1=0, while deterministic
state inputs with their own Dirac laws and zero backward/control inputs force beta_2=0.
Changing the full-rank matrix G does not avoid that contradiction.

The model can still be solvable, and a separate argument can exploit its reduced or centred
structure. Remark 2.2 already acknowledges a broader monotonicity framework for control
problems, but leaves its discrete a posteriori analysis to future work.

## 4. One definite correction to our audit

FINDINGS item 4 says that no theorem of the paper applies to the Cucker–Smale example.
That is too strong.

Theorem 3.1 assumes only the Lipschitz part H.1(2), conditional on a discrete solution.
At beta=0 the coefficients are affine in the state and first moments, independent of z,
with constant diffusion; they are globally Lipschitz and adapted. Full monotonicity is not
needed for this efficiency direction.

The correct limitation is that H.1-based well-posedness, reliability and two-sided coverage
do not follow directly from the paper's general monotonicity theorems. This correction does
not prove the same statement for the nonlinear beta>0 experiments, nor establish the missing
reliability bound.

## Interpretation and validation limits

The defensible conclusion is that the intended method may be sound on its intended adapted,
recursive classes while some printed general statements require qualifications. I found no
reading already contained in Definition 2.1 and (4.1) that makes the unrestricted endpoint
inequality true. I would describe it as a discrepancy between the displayed error and the
generality of the theorem, with a straightforward repair or restriction.

Checks: paper pages 5–7, 10–12, 14–20 and 23–24; the definition of ERR was also visually
inspected. Lean checks covered the error and solution-space definitions, Section 3/4
specifications, endpoint acceptance proof, linear generator, Brownian filtration bridge,
Section 5 generator/refutation definitions and the bounded-rate proof's final statements.
The supplied PDF was the detailed primary text; journal full-text retrieval was blocked
during this pass. A primary-author seminar slide deck repeats the endpoint-insensitive
definition and two-sided assertion, but cannot resolve an intended convention. Searches
did not locate a correction; that is not evidence that none exists.

Tooling feedback continues the scope/admissibility questions already tracked under #653:
an external recovery proof for a restricted algorithm class must not be confused with the
literal theorem, and failure of one hypothesis must not be propagated to other theorems
that do not require it.
