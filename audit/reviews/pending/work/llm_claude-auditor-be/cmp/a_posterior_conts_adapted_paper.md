Comparison: Theorem 4.2 as a whole (line 2725) vs `PaperSpec.a_posterior_conts_adapted_paper`.

The paper prints four inequalities: (4.4) err ≤ C(ω̄² + R + E_π); (4.5) E_π ≤ C(ω̄² + R + err);
and, by the "Moreover" sentence, (4.4') with err_π; (4.5') with err_π.
The Lean states three conjuncts, with one C and one N0 chosen after the data and before N and the
triple, the triple ranging over all of S^0_N:
 (i) errCont ≤ C(ρ² + R_π + E_π) — printed (4.4), present;
 (ii) errGrid ≤ C(ρ² + R_π + E_π) — printed (4.4'), present;
 (iii) E_π ≤ C(ρ² + R_π + errGrid) — printed (4.5'), present.
Missing: printed (4.5) with the continuous err. I find (4.5)-with-err false as printed (argument
below), so its omission is a correction, not a loss of a true printed claim; but read against the
printed text the statement is narrower by that one inequality.
Everything else as printed: hypotheses (RC3–RC7, adaptedness by convention), err continuous
without the endpoint, err_π on the grid with the endpoint, estimator (1.2), R_π (4.3), quantifier
order (C, N0 before N and the triple).
Verdict: faithful to the correction (correction = drop the false (4.5)-with-err, keeping its
err_π form; plus the adaptedness convention). Coverage partial, because one printed inequality is
not stated.
Why the printed (4.5) with err is false (my argument). err (4.1) compares X_t, t ∈ [t_i,t_{i+1}],
only with X̂_i for i < N, so it never reads X̂_N or Ŷ_N; E_π reads both (forward residual at
i = N−1, terminal term). Take X̂_i = X_{t_i}, Ŷ_i = Y_{t_i}, Ẑ_i = Z̄_i for i < N, Ŷ_N = Y_T and
X̂_N = X_T + e (e a fixed unit vector): this triple lies in S^0_N, err(X̂,Ŷ,Ẑ) = R_π (the X, Y
and Z parts are exactly those of R_π), while E_π ≥ (1/2)|e|² − C'(ω̄(τ_N)² + R_π) (the Euler
residual of the exact solution on the grid is O(ω̄² + R_π), as in the paper's own proof of (4.5)).
Since ω̄(τ_N) → 0 and R_π → 0 (Remark 4.1), the right side C(ω̄² + R_π + err) → 0 for any fixed C,
while E_π stays ≥ 1/2 − o(1). So no C and N0 can work. The err_π version is unaffected (err_π
includes i = N).
