# Comparison: lq_true_error_output_ae (clause 3)

## Common to the three (5.5) units (checked against the definitions shown)
- Model and solution as in the mean-of-Y units (lqGenerator, SolvesMVFBSDE, paper's parameter list,
  c_g free, no (H.1)).
- Grid: t_i = i T/N, tau = T/N; w_i = W_{t_i} of the setting's Brownian motion, the same w drives
  the scheme (hybridX: X^_0 = x_0, X^_{i+1} = X^_i - (1/c_a) y^_i(X^_i) tau + s (w_{i+1} - w_i);
  hybridY: Y^_N = c_g X^_N, Y^_i = y^_i(X^_i); hybridZ: Z^_i = z^_i(X^_i)) and X^MS (lqXMS: explicit
  Euler for drift -(1/c_a)(eta_t x + xi_t), diffusion s, X^MS_0 = x_0). Matches (5.3) and the sentence
  after (5.5); same driving path, as the paper's simultaneous simulation implies.
- eta = lqEta (printed (5.2) symbol by symbol); xi = lqXi with m(s) = E[Y_s] of the given solution
  (printed (5.2)). lqEta's denominator is not guarded (vanishes for c_g < -sqrt(c_x c_a) and large T,
  where Lean's division gives 0); whether a solution exists there is unclear; for c_g > -sqrt(c_x c_a)
  it has no zero.
- LHS = errGridAt with X_{t_i}, Y_{t_i} of the solution and **Z_{t_i} replaced by s eta_{t_i}**: the paper's
  Z_i is the solution's Z at t_i. Representation choice: Z is only a dt x dP class, so a value at t_i
  needs a version; the paper itself states Z_t = sigma eta_t. Consequence: the Z sums on both sides
  are identical, so the units say nothing about the Z part; that is what the paper's equation says
  given Z_t = sigma eta_t, but it means the claim Z_t = sigma eta_t is assumed, not stated.
- RHS = the printed right side without O(.). The O(N^-2) is rendered as: exists C, for all N >= 1,
  lhs <= rhs + C/N^2 and rhs <= lhs + C/N^2 in [0, infinity]. Harmless (both sides finite here: bounded
  piecewise-constant drift, Gaussian increments, X in M^2 with the integral form at each t).
- The decoupling-field basis is the indicator basis of the paper (index shifted to start at 0),
  weights a, b give y^ = a* gamma, z^ = b* gamma (weightField); the Picard step (IsPicardUpdate) is the
  printed least-squares backward pass with the new iterate at i+1, y^_N(x) = c_g x, the empirical mean
  in the alpha-regression, and the forward pass (5.4) on the training increments: matches.
- An argmin is expressed as "is a minimiser" (any one); the units quantify over the selection as
  noted per unit.

## My reading of (5.5), which the units are compared with
(5.5) is stated for "a given numerical solution" of the form (5.3), with N the grid size; the
paper does not restrict to the algorithm's output, does not involve (5.7) (introduced afterwards
"for our numerical experiments"), and holds the decoupling fields fixed (E over the evaluation path,
conditional on the training sample). The paper gives no proof. My analysis: with a = X^MS - X^ and
b = X - X^MS, ||b||_2 = O(1/N), the difference of the two sides contains 2E[ab] = O(N^-1 ||a||), so the
printed O(N^-2) follows only for solutions whose own error is O(1/N); for a fixed-quality solution
(fixed K, fixed number P of Picard steps: the Picard error does not vanish as N grows) the remainder
is generically of order N^-1. So the printed rate is doubtful in every reading below; this bears on
whether the units can be proved, not on their faithfulness.

## This unit
Object: for any K(N) >= 3, Lambda(N) >= 1, P(N) >= 1, x_min < x_max, initial guesses alpha0_N:
exists C, for every N >= 1, for almost every training sample (independent N(0, tau_N) increments,
sampleLaw) **there exist** Picard iterates from alpha0_N (a minimiser selection) whose output satisfies
|lhs - rhs| <= C/N^2.
Differences from the paper's text (under the "algorithm output" reading):
1. almost surely in the training sample: matches "the training sample is random" and is weaker
   than every realisation; acceptable reading.
2. C is chosen before N and before the samples: uniform over almost every training sample. The paper
   says nothing of what the constant depends on; uniformity is one admissible reading (the remainder
   comes from X - X^MS, which does not depend on the training sample), and it claims more than a
   per-realisation constant.
3. **The minimiser selection is existential.** The algorithm returns some element of the argmin; the
   paper's output is that element, whatever it is. With the indicator basis and finitely many samples,
   a cell with no training sample occurs with positive probability, and then its weight is
   arbitrary, so "there is a selection with the bound" claims strictly less than "the output has
   the bound": the Lean may choose a favourable weight on empty cells. This is a weakening the paper
   does not make.
4. Experiments' choices not imposed (right).
Against my reading ("any given numerical solution"): narrower in the object, as clause 2.
Left out: non-algorithm decoupling fields; non-favourable minimiser selections; null sets of samples;
the Z part (assumed via s eta).
Verdict: narrower (restricted object, a.s., existential selection); coverage partial. Point 2 goes
the other way but is within what the printed O(.) admits.
