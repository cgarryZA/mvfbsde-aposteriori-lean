# Reading: martingale (as used in S_N and for W) — my interpretation

Source: Definition 2.1 ("M is a martingale process strongly orthogonal to W", footnote: M W^* is a
martingale), Section 2 ("W ... in M^2(0,T;R^d) is a given (possibly piecewise-constant) martingale
process satisfying E_i[Delta W_i (Delta W_i)^*] = tau_N I_d"), Remark 2.1, proofs (Lemma 2.3 uses
E_i[Delta m_i] = 0 and E_i[Delta m_i Delta W_i^*] = 0).

Object: an R^k- (or matrix-) valued process U on [0,T], F-adapted, each U_t integrable (in M^2:
square-integrable), with E[U_t | F_s] = U_s a.s. for 0 <= s <= t <= T, w.r.t. the paper's filtration F.

Ambiguity (important): the paper's M is a step process "defined on pi_N". Two readings:
(R1) continuous-time martingale on [0,T] w.r.t. F;
(R2) discrete-time martingale on the grid: E[U_{t_j} | F_{t_i}] = U_{t_i} for i <= j (equivalently
     E_i[Delta U_i] = 0 for all i < N).
For a step process with a general filtration (Sections 2-3: F may carry information between grid
times) R1 is strictly stronger than R2: for s in (t_i, t_{i+1}), R1 needs E[U_{t_{i+1}} | F_s] = U_{t_i}.
The paper's own existence construction (Lemma 2.3, Kunita-Watanabe at grid times) yields only R2, and
every use of the martingale property in the proofs is R2 (E_i[Delta M_i] = 0, E_i[Delta M_i Delta W_i^*]
= 0). So the text supports R2 for M; the words "martingale process" literally say R1. For W, Section 2
allows a general (possibly non-step) martingale; there R1 is the natural reading, and the proofs again
use only the grid conditions. A definition implementing either should say which, and statements that
assume the property (uniqueness, stability) are stronger under R2, statements concluding it
(existence, Thm 2.5) are stronger under R1.
Other points: the index set (closed [0,T] incl. T); integrability; which filtration (must be F).
