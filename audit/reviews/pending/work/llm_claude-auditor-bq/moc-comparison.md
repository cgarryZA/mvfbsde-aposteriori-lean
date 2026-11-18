# Comparison: moc_bwd_imp_original_adapted vs Proposition 2.4 (arXiv v3)

Lean shape: for all n, m > 0, T > 0, G, alpha, beta_1, beta_2, L: there exist C > 0 and
c_0 in (0,1) such that (A) UniformStabilityAdapted n m T G alpha beta_1 beta_2 L C and (B) for
every d > 0, probability space, filtration, xi_0 and generator with AssumptionH1 (these
constants) and IsAdapted, every N_0 >= 1 with StabilityFromAdapted (this space, this
generator, N_0, C), every N >= N_0, every driver W with IsContinuousDriver, every lambda_0 in
[0,1): LiteralUniquelySolvable at lambda_0 implies LiteralUniquelySolvable at every
lambda in [lambda_0, lambda_0 + c_0] cap [0,1].

What matches:
- Solution space: the printed one. LiteralInSN asks step processes on [0,T], each value in
  L^2(F_t), M_0 = 0, M and M W^* martingales on the whole [0,T]. The driver W is a martingale on
  [0,T] with the grid conditional covariance, as printed (plus joint measurability in (omega,t),
  a harmless reading of "process in M^2").
- One grid N and its driving martingale W, fixed before lambda_0; the generator, xi_0 and W are
  the same in hypothesis and conclusion.
- Hypothesis: for ALL admissible sources (phi, psi, gamma at grid times in L^2(F_{t_i}),
  eta in L^2(F_T)), existence of a literal member whose grid tuple solves (2.3) at lambda_0, and
  uniqueness of grid tuples among literal members (which determines the step processes on
  [0,T); Z_T is unconstrained, as in the paper). xi_0 fixed, as printed. Existence and
  uniqueness both, at lambda_0 and in the conclusion. lambda_0 in [0,1), lambda range
  [lambda_0, lambda_0+c_0] cap [0,1]: as printed.
- c_0 in (0,1) is chosen after (n, m, T, G, alpha, beta_1, beta_2, L) only, before d, the space,
  the generator, N_0, N, W, lambda_0: this is "depending only on T, L, G, alpha, beta_1,
  beta_2" (n, m are fixed by G's type) and also gives independence of lambda_0.
- Adapted generator: the standing convention, as intended for this clause.
- Nothing else is concluded inside (B).

What differs:
1. Conjunct (A) is not printed in Proposition 2.4. It asserts that Proposition 2.1's estimate
   (in the grid form StabilityFromAdapted: tuples in the grid space InSN, every grid driving
   martingale, adapted second generators) holds with ONE constant C for every dimension d,
   probability space, filtration and adapted generator with these constants, from some
   threshold N_0 (which may depend on the generator and space). That is Proposition 2.1 with
   Remark 3.1's dependence, in a form stronger than printed (grid space, all W). The Lean is
   therefore stronger than Proposition 2.4: it would be false if that uniform grid-form
   estimate failed, whatever Proposition 2.4 says. (It also guards the premise in (B) against
   being made unsatisfiable by a small C, which is presumably why it is there.)
2. The threshold: printed "N_0 the natural number in Proposition 2.1" is formalised as "any
   N_0 >= 1 from which StabilityFromAdapted holds with the constant C of (A)". The premise is
   Proposition 2.1's conclusion for THIS generator (second generators, all sources and initial
   values: that much is Proposition 2.1's own conclusion), but (i) over the grid space and all
   grid driving martingales, not the literal space with the given W, and (ii) with the specific
   C of (A), not Proposition 2.1's own existential C. Read against the printed Proposition 2.1
   (literal space, W fixed in the setting, its own C), the Lean premise is stronger, so for an
   N_0 that satisfies only the printed Proposition 2.1 the Lean says nothing for N between that
   N_0 and the first N_0 satisfying the grid premise with C. The constant c_0 is built from is
   the C of (A), and the premise uses that same C: consistent with the proof (c_0 =
   1/sqrt(2C)).
3. Vacuity: with the printed space, in a filtration that is not piecewise constant (e.g.
   Brownian), the martingale condition on [0,T] forces dM = 0 and existence fails for general
   sources, so the solvability hypothesis can be unsatisfiable and (B) vacuous there. The
   printed statement has the same feature, so this does not affect faithfulness to the print;
   the hypothesis is satisfiable in a piecewise-constant filtration (Lemma 2.3 with Corollary
   2.2), and the threshold premise is satisfiable by (A). I did not check a Lean witness.

Verdict: mismatched. The Lean is Proposition 2.4 with "the N_0 of Proposition 2.1" read as a
threshold of the grid-form estimate with a uniform C, conjoined with the existence of that
uniform C. Neither the Lean nor the printed statement implies the other as written (conjunct
(A) one way, the threshold premise the other). If the maintainer reads "the N_0 of Proposition
2.1" as the project's grid-form Proposition 2.1 with Remark 3.1's uniform constant, the only
remaining difference is conjunct (A), and the verdict would be broader (drop (A)).
