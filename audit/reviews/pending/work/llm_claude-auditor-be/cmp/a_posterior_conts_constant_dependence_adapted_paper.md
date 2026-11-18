Comparison: Remark 3.1, last sentence, for Theorem 4.2 vs
`PaperSpec.a_posterior_conts_constant_dependence_adapted_paper`.

Constant dependence as in the Proposition 4.1 clause: C is chosen after T, α, β1, β2, L and the
norms κ = |G|, κ1 (used only when m ≥ n), κ2 (only when n ≥ m), and before n, m, d, G, the space,
ξ0, the generator, ρ, the solution, N and the triple; N0 after the solution. This matches
Remark 3.1's list and its "not explicitly on m, n, d".
Inequalities: the same three conjuncts as the theorem clause — (4.4) with err, (4.4') and (4.5')
with err_π. Printed (4.5) with err is missing; as argued below it is false as printed, so this is
the corrected theorem, narrower than the print by that one inequality.
Verdict: faithful to the correction (same correction as the Theorem 4.2 clause). Coverage partial.
Why the printed (4.5) with err is false (my argument). err (4.1) compares X_t, t ∈ [t_i,t_{i+1}],
only with X̂_i for i < N, so it never reads X̂_N or Ŷ_N; E_π reads both (forward residual at
i = N−1, terminal term). Take X̂_i = X_{t_i}, Ŷ_i = Y_{t_i}, Ẑ_i = Z̄_i for i < N, Ŷ_N = Y_T and
X̂_N = X_T + e (e a fixed unit vector): this triple lies in S^0_N, err(X̂,Ŷ,Ẑ) = R_π (the X, Y
and Z parts are exactly those of R_π), while E_π ≥ (1/2)|e|² − C'(ω̄(τ_N)² + R_π) (the Euler
residual of the exact solution on the grid is O(ω̄² + R_π), as in the paper's own proof of (4.5)).
Since ω̄(τ_N) → 0 and R_π → 0 (Remark 4.1), the right side C(ω̄² + R_π + err) → 0 for any fixed C,
while E_π stays ≥ 1/2 − o(1). So no C and N0 can work. The err_π version is unaffected (err_π
includes i = N).
