# Findings about the paper as printed

What reading the paper for the inventory turned up: places where a statement, read literally,
is false, where a proof has a gap, or where the text admits several readings. Line numbers are
those of the arXiv v3 source; the journal version prints the same mathematics
(`paper/README.md`).

**Status of every item: found by one reader, then checked by a second who was asked to refute
it.** An item becomes part of the audit when its claim has a Lean statement: a false printed
statement is stated as printed and refuted beside the corrected one, and a reading is recorded
with the definition it concerns (`audit/READINGS.md`). Each item says what is in Lean;
`machinechecked check` gives the status, and its reviewers are AI models of the author's
family, not human reviewers.

**How to read these items.** The paper is the authors' published work, and the audit starts
from the assumption that its arguments are sound: a discrepancy is first sought in our own
encoding, reading or treatment of an implicit convention, and several early candidates were
exactly that (they are not listed here). An item below says something narrower than "the paper
is wrong": a printed statement that, read literally, fails, together with the repair the
paper's own proof indicates. Typos and routine justifications the paper leaves implicit are
recorded with the proofs (`audit/notes/*-proof.md`), not here.

## False as printed, with a counterexample

1. **The written assumptions omit a condition that the proofs explicitly use; adding it repairs
   the results.** *Attribution (owner's decision of 16 November 2026, issue #20):* adaptedness
   of the coefficients is taken as a standing assumption of the paper. The counterexamples
   below are kept as theorems about the printed list of hypotheses, and are recorded in the
   inventory as outside the paper's assumptions (`refute_scope`), not as refutations of the
   paper's claims; the paper's claims are the clauses with adapted coefficients. (H.1) asks the coefficients to be measurable (lines 919–1011) and adapted only
   at `(0, δ₀)`; the proofs use adaptedness at every argument: the proof of Theorem 3.1 cites
   it (line 1785), the continuation map of Proposition 2.4 needs it to be well defined, and so
   does the scheme itself. Without it:
   - Theorem 2.5 fails. With a drift `−y + ε·1{W_T > 0}·x`, (H.1) holds as printed and the
     scheme has no adapted solution for `N ≥ 2`.
   - Theorem 3.1 fails. With `b = f = g = 0`, a driver with steps `±√τ` and a diffusion
     coefficient `L·x·sgn(ΔW_i)` on the `i`-th step, the constant approximation `X̂ = 1` has
     error 1 and estimator `1 + L²NT`, so no constant depending only on `T` and `L` serves
     every `N`.

   One omission, several affected statements (Propositions 2.1, 2.4, Corollary 2.2, Theorems
   2.5, 3.1, 3.2, Remark 3.1 and everything in Section 4). It does not show that the estimator
   fails in the intended adapted setting: with the condition added, Theorem 3.1 and Lemma A.2 are proved in Lean. Treatment:
   an adaptedness hypothesis kept apart from (H.1); each affected claim stated as printed and
   refuted, and stated with the hypothesis. In Lean, every printed clause of Sections 2–3 that
   omits adaptedness is refuted in the paper's class: Theorem 3.1 on finitely many coins
   (`Examples/FiniteCoin.lean`; its constant comes before the space), the auxiliary processes'
   membership in `S_N` on two coins (`Examples/TwoCoin.lean`), and Propositions 2.1 (both
   printings), 2.4 (both clauses), Corollary 2.2, Theorems 2.5, 3.2, Remark 3.1 and the
   equivalence sentence on **one** setting that serves every `N`: the completed Wiener space with
   the augmented Brownian filtration (complete, right-continuous, containing the null sets, equal
   to the completed natural filtration), generators measurable jointly in `(ω, t, θ, μ)` that
   satisfy all of (H.1) and are not adapted (`MVFBSDEContinuous/Acceptance/PrintedRefutations.lean`,
   `printed_refutations_setting`). A fixed coefficient `c(·, t)` cannot read the increment of the
   current step on every grid `π_N` (the grid times of `π_N` lie in `π_{kN}`, and the filtration
   is right-continuous), but it can on the prime grids: a fraction `j/p` with `p` prime and
   `0 < j < p` determines `p`, so `c(ω, j/p) = w(p, j) sgn⁺(B_{(j+1)/p} − B_{j/p})` reads the
   current step of `π_p` at every grid time but `0`. With the walk of these signs as driving
   martingale (`ΔW_i = ±√τ_p`):
   - `σ = −z + c x` makes `σ ΔW_i = −z ΔW_i + √τ_p x`; the deterministic solution with initial
     value 1 grows like `(1 + √τ_p)^{i−1}` while the zero tuple has estimator 1 (Theorem 3.2,
     Remark 3.1, the equivalence; Proposition 2.1 at `λ₀ = 1`, against the zero solution).
   - `b = −y + sgn⁺(B_1 − B_{1/2}) x` (no prime grids needed): no solution of (2.3) for any
     `λ ∈ (0, 1]` and `N ≥ 2`, while `λ = 0` is uniquely solvable (Theorem 2.5, Proposition 2.4).
   - `b = −y`, `σ = −z + c y`, with weights `w(p, j) ∈ [0, 1]` chosen so that a deterministic
     tuple with `X_0 = 0` and `X_p > 0` solves (2.1) for every prime `p ≥ 64`: two solutions
     with the same data (Corollary 2.2 at `λ₀ = 1`; so non-adapted coefficients break uniqueness,
     not only existence). The Lean counterexamples on the coin space (`Section2Refutations.lean`,
     `Acceptance/Section3.lean`) are kept, in the formal class only.

   Section 4 adds (H.2), a deterministic modulus of continuity in time uniform in the state and
   the law, and a Brownian driver, so a coefficient that jumps between grids is excluded. The
   omission still breaks the printed clauses of Section 4, in the paper's class, on the completed
   Wiener space with a genuine continuous solution (the zero triple). One continuous field `c`,
   built from levels `k ≥ 1` on the windows `[1 − 2^{−k}, 1 − 2^{−k−1})` with amplitude `2^{−k}`
   and profile `|sin(π 64^k t/2)|` times the sign of the Brownian increment of the current odd
   step of the grid with `64^k` steps, has a deterministic modulus and reads the current increment
   at the odd grid times of the window of level `K` on `π_{64^K}`; a coefficient `c(ω, t) κ(x)`
   (`κ` the clip to `[−1, 1]`) then gains the drift `2^{−K} 𝔼|ΔB|` at `2^{5K−2}` steps,
   `2^{K−2} 𝔼|G|` in all (`MVFBSDEContinuous/Examples/LevelSign.lean`). Placed in a forward
   component that (H.1)(1) does not see (`n = 2`, `G = (1 0)`), or in the forward equation of a
   one-dimensional generator with `f = g = x`, it refutes Theorem 4.2's bounds of `ERR` and of
   `ERR_π` by the estimator, Corollary 4.3 and its constant clause, and both formal claims of
   Remark 4.3 (`Acceptance/Section4Printed.lean`, `Section4PrintedLoss.lean`). Lemma A.2, a
   discrete lemma whose constant comes before the grid, is refuted by the two solutions of
   Corollary 2.2's refutation (`Acceptance/LemmaA2Printed.lean`). Proposition 4.1, which bounds
   the error of solutions of (2.1) only, is refuted with a gate on the same field
   (`Acceptance/Proposition41Printed.lean`): a deterministic drift whose Euler sums differ between
   the grids of `64^{3J+2}` steps opens the gate only in the window where the field reads the
   increment of the current step, so the scheme has an adapted solution there, at a distance of
   order `2^J` from the solution of (1.1). Lemma A.3, whose constant comes before the generator
   and the grid, is refuted with a generator made for one grid, in dimension one
   (`Acceptance/LemmaA3Printed.lean`): the scheme has the explicit solution `X^π = -1 - S`,
   `Y^π` affine in `X^π`, `Z^π = 0` and a nonzero martingale `M^π`, and the left side of the
   lemma grows like `4^K` on `π_{64^K}` while its right side does not
   (`audit/reviews/accounts/PrintedSection4.md`).
2. **Proposition 2.1, the drift term of the stability bound** (line 1268): a difference of
   typesetting between the two printings, not of mathematics. arXiv v3 leaves a
   parenthesis open; the journal (its Proposition 2.4) closes it so that the difference of the
   source terms is multiplied by `λ₀` too. That printing is false at `λ₀ = 0` (two systems that
   differ only in the source term of the forward equation: positive left side, zero right
   side). The appendix proves the bound with `λ₀(b − b̄) + φ − φ̄`, which is what the other
   terms of the same display have.
3. **Theorem 4.2, the bound of the estimator by the error measured with `ERR`** (lines
   2725–2771). `ERR` compares the exact solution on `[t_i, t_{i+1}]` with the approximation's
   value at `t_i`, for `i < N`, so the approximation's terminal values never enter it, while
   the estimator contains them. Example: `b = 0`, `σ = 1`, `f = x`, `g = x + ½ sin x`, the
   approximation zero except `X̂_N = K`: the estimator is at least `K² + T` and the right side
   does not depend on `K`. The proof's last step (lines 2996–2997) bounds the terminal terms
   by `ERR`. The same bound with the grid error `ERR_π` holds, and so do the theorem's other
   three inequalities.
   In Lean: refuted for every Brownian setting of the formal class, with deterministic data
   (`MVFBSDEContinuous/Acceptance/Section4Refutations.lean`). The Lean filtration is the
   usual augmentation, our reading of the paper's "augmented filtration" (`audit/READINGS.md`,
   rows 45, 59). The completion of the raw filtration alone is the same filtration, by a
   Blumenthal-type theorem now proved in Lean (`BrownianSetting.filtration_eq_completedFiltration`,
   `MVFBSDEContinuous/Filtration/Blumenthal.lean`), so the refutation holds under either reading,
   on a complete space, and the clause carries the `refute` mark.
   A second reader's example strengthens this (`audit/reviews/second-reading-2026-11-12.md`,
   R1): with the generator `b = −y`, `σ = −z`, `f = x`, `g = x`, which satisfies all of
   (H.1)–(H.2) with adapted coefficients, the exact solution `0` and an approximation that is
   `0` except `X̂_N = Ŷ_N = a`, the approximation meets the initial and terminal conditions
   exactly, `ERR = R_π = 0`, and the estimator is `2a²`. One setting serves every `N`. The
   journal version keeps the inequality (its Theorem 4.3).
4. **Section 5.2: the example with `β = 0` is said to satisfy (H.1)** (around line 3891). The
   monotonicity condition (H.1)(1) fails for every full-rank `G`: inputs that differ only in
   `Z` force `β₁ = 0`, and deterministic inputs with their own Dirac laws that differ only
   in the state force `β₂ = 0`, contradicting `β₁ + β₂ > 0`.
   In Lean: refuted as printed (`MVFBSDEContinuous/Acceptance/Section5.lean`); (H.2) holds.
   The corrected clause ("(H.2) holds, (H.1) fails") records that failure; it does not restore
   the H.1-based well-posedness, reliability or two-sided guarantees.

   The earlier claim that no theorem applies was too strong. At `β = 0`, the coefficients
   are affine, globally Lipschitz and deterministic. Theorem 3.1 requires only (H.1)(2),
   conditional on a discrete solution, so its efficiency estimate remains applicable.
   This does not establish reliability or extend the conclusion to the nonlinear `β > 0`
   experiments. See `audit/reviews/paper-presumed-correct-2026-11-13.md`, section 4.
5. **Section 5.1: the first example satisfies (H.1) only if the terminal-cost constant `c_g`
   is positive**, which is not among the stated conditions (line 3283). The experiments use
   `c_g = 0.3`. In Lean: refuted as printed at `c_g = 0`, and the corrected statement proved.

## A gap in a printed proof; the statement survives

6. **Lemma A.3 and the proof of Proposition 4.1** (lines 5420–6082). Three steps treat the
   scheme's orthogonal martingale increment as uncorrelated with stochastic integrals of
   non-constant integrands over a grid step (the expansion (A.20)/(A.21) drops a product; the
   steps at lines 5707, 5926 and 5972 split a square into a sum of squares). Definition 2.1
   gives orthogonality to the driver's increments only, and a Brownian filtration does not
   give more. Proposition 4.1 is nevertheless true by another route: the grid values of the
   exact solution, with the step averages of `Z` and the martingale `∫(Z − Z̄) dW`, form a
   tuple of the solution space whose estimator is bounded by the regularity terms, and
   Theorem 3.2 applies to it. This route needs only the isometry of the Itô integral and its
   conditional mean over a grid step.

   In Lean: Proposition 4.1 is proved with adapted coefficients by that route
   (`MVFBSDEContinuous/TimeError/`, `audit/notes/prop41-proof.md`), with `M̂ = 0` and the grid
   values `(X_{t_i}, Y_{t_i}, Z̄_i, 0)`, so no orthogonal martingale is built. The proof's
   classification of the printed steps: the product dropped in (A.20) is a gap (Proposition 4.1
   holds; Lemma A.3 as printed, without adaptedness, is refuted, item 1); the steps at lines 5707 and 5972
   are false as equalities but repaired by a factor 2; the step at line 5926 is a gap, and its
   conclusion (A.28) holds with other constants when `M^π` is replaced by `∫(Z − Z̄) dW`.

   Lemma A.3 itself is true with adapted coefficients, with a constant depending on `T`, the
   constants of (H.1) and `ε₁, ε₂` (`MVFBSDE.Acceptance.a_prior_time_error_adapted`), by another
   route: Lemma A.2 between the scheme's solution and the auxiliary processes of the grid values
   of the exact solution, so that no cross term with `ΔM^π` arises
   (`audit/reviews/accounts/AppendixA3.md`). The printed proof's dropped product remains a gap.

   A reading of the printed proof steps (`audit/reviews/proof-steps/appendix.md`) gives a
   concrete instance on actual solutions: `d = n = m = 1`, `b = 0`, `σ = 1`, `f = x`,
   `g(x) = x + ½ sin x`, deterministic coefficients satisfying (H.1) and (H.2). On the last grid
   step the cross term between the stochastic integral and `ΔM^π` is strictly positive
   (computed by quadrature for `N = 1, 4, 16, 64`; not in Lean). So the step at line 5707 is
   false as an equality (a valid bound with a factor 2), and the step at line 5926 is false as
   printed: besides the dropped cross term, one coefficient is 1 where the expansion gives 2.
   The conclusions they serve survive with other constants, as above. The instance has
   constant `σ`, so it does not decide the product dropped in (A.20).
7. **Proof of Proposition 2.4** (line 1425): the perturbed source `γ^c` is printed with `z_i`
   where `x_i` is needed; as printed the term is ill-typed unless `n = m` and `d = 1`. With
   `x_i` the proof works.
8. **Section 4, existence and uniqueness of the continuous solution** (lines 2400–2407) is
   asserted as an extension of a theorem of another paper, without proof. The results of
   Section 4 use only that a solution is given.

## Readings the text leaves open

9. **"Martingale" in Definition 2.1.** Read in continuous time, with a Brownian driver and its
   own filtration, the orthogonal component is forced to vanish and Theorem 2.5 fails
   (terminal function `x + ε sin x`). The text supports the grid reading: the processes are
   "defined on" the grid, Remark 2.1 speaks of the discrete-time martingale, and the proof of
   Lemma 2.3 establishes the grid properties only. The grid reading is taken.
10. **The terminal value of `Z`.** As a process on `[0, T]`, `Z` has a value at `T` that enters
    no equation and no norm; with it, the uniqueness statements would fail. `Z` is indexed by
    the steps `0, …, N−1`.
11. **The driving martingale and `N`.** The conditional covariance condition is stated for
    one grid, and results quantify over all large `N`. A Brownian driver satisfies it for every
    `N`; a piecewise-constant one cannot. The statements are read with the driver arbitrary
    after `N`, and the constants uniform over drivers, which is what the proofs give.
12. **`M²(0, T)`**: "square-integrable" is not defined (pointwise in time, uniformly in time,
    or integrated). For grid processes the readings agree; Section 4 needs them told apart.
13. **What the constants depend on.** Remark 3.1 and the proof of Proposition 2.4 say the
    constants depend only on those of (H.1); Proposition 2.1 fixes the generator before the
    constants and records no dependence. The threshold `N₀` of Proposition 2.1 is never fixed:
    five smallness conditions on the step size are spread through its proof.
14. **The Introduction and the abstract** summarise the theorems without "for sufficiently
    fine grids", without the time-modulus term, and speak of arbitrary approximations of
    Brownian increments for the continuous problem. They are read as summaries, part of the
    theorems they point to.

## False as printed, found after the inventory

15. **Section 5.1, the remainder `O(N^{-2})` in (5.5) is false; refuted on a fixed bounded
    family on a proper interval** (lines 3478–3492). Read with `Z_{t_i}` the explicit version
    `σ η_{t_i}` (READINGS rows 69 and 75), the two control sums agree exactly and, with
    `e_i = X_{t_i} - X^MS_i`, the difference of the two sides comes from
    `2𝔼[e_i (X^MS_i - X̂_i)] + 𝔼|e_i|²` and the corresponding `Y` terms, `Y_{t_i} = η_{t_i} X_{t_i}
    + ξ_{t_i}`. Strong order one gives `𝔼|e_i|² = O(N^{-2})`, but the cross term is only
    `O(N^{-1})` times the error of the numerical solution: the mean `𝔼 e_i` is the weak error of
    the Euler scheme of the mean equation, of exact order `N^{-1}`. Numerically (exact Gaussian
    second moments on a fine grid; `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`,
    `c_g = 2`, so that `η ≡ 2`; `K = 3`, `ŷ_i ≡ -5`, `ẑ_i ≡ 0` for every `N`) the left side
    minus the right side is `-28.0/N` to three digits for `N = 4, …, 128`; a reviewer's
    independent expansion gives the coefficient `≈ 27.915` of `1/N` in closed form
    (`audit/reviews/rate-refutation-followup-2026-11-13.md`). With the constants
    `ŷ_i ≡ 𝔼 Y_{t_i}`, close to the true field, the difference is about `9/N²`: the printed rate
    holds when the numerical error is itself small (squared error `O(N^{-2})`), or when a further
    cancellation controls the mixed term, which is what the corrected clause
    (`lq_true_error_relative`: remainder `C(N^{-1} rhs^{1/2} + N^{-2})`, `C` independent of the
    numerical solution, `c_g ≥ 0`) says.

    *Scope.* The counterexample's weights define an approximation of the displayed form (5.3);
    they are not an output of the paper's Picard/regression algorithm with a positive sample
    size and at least one iteration (`lq_true_error_bounded_family_not_output`,
    `Acceptance/Section5RateOutput.lean`: at the last iteration every `i = 0` regression target
    is `−5 − 11/N`, so the coefficient `−5` has positive least-squares loss). The comparison
    restricted to outputs is stated separately (`PaperSpec.lq_true_error_output`) and refuted
    (`lq_true_error_output_false`) by one Picard update from the initial guess `1/K` on one
    realisation of the samples, a realisation in their support with probability zero: this
    settles the reading for every realisation, not for almost every one, in expectation or with
    high probability, which the recursion's definition cannot state. The witness has one sample
    and three indicator functions: two bins are unsampled, their coefficients are left free by
    the loss, and the witness chooses them; a solver that selects the minimum-norm minimiser
    would choose others. The paper prints an `argmin` relation, so this is a limit of scope.
    A third clause removes both limits in part (`PaperSpec.lq_true_error_output_ae`,
    `Acceptance.lq_true_error_output_ae_false`, `lq_true_error_output_open`): with independent
    Gaussian increments, for every `C` there is `N` such that on an open box of realisations
    every output, whatever minimisers are selected, violates the bound; three samples, one in
    each of the `K = 3` cells at every interior time, pin every minimiser the scheme evaluates.
    The box has positive probability, tending to zero with `N`, so readings in expectation or
    with high probability are untouched; the witness has `σ = 1/100` and does not follow (5.7).
    *Simulations* (`audit/verify/rate55/`): with the paper's parameters and the rule (5.7),
    `N²(lhs − rhs)` stays bounded, so for the outputs the paper computes the comparison
    appears to hold; with `K = 3` fixed it fails for typical samples. The refutations
    therefore concern the statement read without (5.7). The first
    refutation therefore concerns the general comparison (5.5) over that approximation class,
    not the outputs of the algorithm, and it says nothing about the accuracy of the reported
    experiments. The surrounding text also describes that algorithm, so the narrower reading is
    a real qualification (`audit/reviews/paper-presumed-correct-2026-11-13.md`, section 3).

    *Status.* The re-encoded statement (`PaperSpec.lq_true_error`) and the corrected clause are
    reviewed and promoted (AI reviewers of the author's family, accepted with
    `--accept-same-family`; not a human review). The printed rate is refuted in Lean,
    with axioms `propext`, `Classical.choice`, `Quot.sound`; the proofs have no blind review (a
    non-blind supplemental AI review checked the bounded counterexample and its mechanism).
    **On a fixed family on a proper interval**:
    `MVFBSDE.Acceptance.lq_true_error_bounded_proper : ¬ PaperSpec.lq_true_error`
    (`MVFBSDEContinuous/Acceptance/Section5RateBounded.lean`), with `K_N = 3` indicator
    functions on `[0, 2]`, all weights `-5` for `ŷ_i` and `0` for `ẑ_i`, for every `N`. The three
    indicators of `(-∞, x_min)`, `[x_min, x_max)`, `[x_max, ∞)` sum to one for every
    `x_min ≤ x_max` (`sum_indicatorBasis_three`), so these weights give `ŷ_i ≡ -5`, `ẑ_i ≡ 0` on
    every such interval, and the counterexample is proved for all of them at once
    (`lq_true_error_counterexample_bounded_on`). For `N ≥ 8` the right side exceeds the left by at
    least `1/N` at `t_N` (all other grid errors stay below `161`, the right side at `t_N` is
    above `177`). The proof is sharp to order `1/N` in both parts of the difference at `t_N`:
    the mean part is `5 d_N (12 - p_1 - P_N)` with the Euler lag `d_N = p_1 - 𝔼 X^MS_N ≥
    3 B e^{-4}(1 - e^{-2})/N` (`lqPE_error_ge`; `B = 3e^5/(2 + 3e^5)`), multiplied by
    `12 - p_1 - P_N ≥ 11.9`, the `O(1)` distance of `X^MS_N` and `X_1` from `X̂_N`; the centred
    part compares `𝔼|V_N - σW_1|² = σ²((1 - ρ^{2N})/(4(1 - τ)) + ρ^N)`, `ρ = 1 - 2/N`, computed
    exactly from the independent increments (`integral_ouD_sq`), with `𝔼|U_1 - σW_1|² ≤
    σ²((1 - e^{-4})/4 + e^{-2})`, by Fatou's lemma along these Euler schemes, which converge
    pathwise (`meanSq_lqU_sub_W_le`); the difference is at least `-4σ²e^{-2}/N`. The constant
    proved for the mean part is about a tenth of the numerical one (`0.047` against `0.468` for
    `N d_N`), because `e^{-4t} ≥ e^{-4}` is used throughout. Earlier refutations, on the
    degenerate interval `[0, 0]` and with the growing family `ŷ_i ≡ -N⁴`, were removed as
    superseded (git keeps them). The clause carries the `refute` mark, pointing at
    `lq_true_error_bounded_proper`: the space is complete and the Lean filtration is
    the paper's under either reading (item 3, `Filtration/Blumenthal.lean`).

    The corrected clause is reduced in Lean to a strong error bound
    (`MVFBSDEContinuous/Acceptance/Section5Relative.lean`): if
    `𝔼|X_{t_i} - X^MS_i|² + 𝔼|Y_{t_i} - η_{t_i} X^MS_i - ξ_{t_i}|² ≤ (K/N)²` for every grid
    (`LqStrongBound`), then `|lhs - rhs| ≤ 2(K/N) rhs^{1/2} + 8(K/N)²` for every numerical
    solution (`lq_true_error_relative_of_strongBound`; the triangle inequality in `L²`, written
    so that no measurability of the numerical solution is needed). The strong bound itself, which
    needs the decoupling field (5.2) for every solution with `c_g ≥ 0` and the strong order one of
    the Euler scheme for the forward equation with additive noise, is open
    (`audit/notes/sec5-proofs.md`), so the corrected clause is not yet established.

## Typographical

`ξ̄₀ ∈ L²(ℱ₀; ℝ^m)` for `ℝ^n` (line 1233, and Lemma A.2); "for ℙ-a.s. ω" in front of an
inequality between expectations in (H.1)(1); a missing expectation at lines 1741, 2086 and
2881; `t ∈ [0, 1]` for `[0, T]` in the proofs of Lemma A.2 and Proposition 2.1; in Theorem 4.2
the display labelled as the efficiency bound is the reliability direction and conversely; the
remainder `O(N⁻²)` in (5.2) is not justified; in Section 5.2, `γ ∈ {0,2, 0.3, 0.5}` for
`{0.2, 0.3, 0.5}` and `Y²_T = 0` for `Y¹_T = 0`.
