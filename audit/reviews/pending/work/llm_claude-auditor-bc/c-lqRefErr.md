Lean: lqRefErr = ⨆_{i : Fin (N+1)} (E|XMS_i - Xh_i|² + E|η(t_i) XMS_i + ξ(t_i) - Yh_i|²) +
Σ_{i : Fin N} E|σ η(t_i) - Zh_i|² τ_N, with XMS = lqXMS: XMS_0 = x0, XMS_{i+1} = XMS_i +
(-(1/cα))(η(t_i) XMS_i + ξ(t_i)) τ + σ ΔW_i (eulerStep with lqDrift, diffusion σ, the same grid
increments of S's W as Xh); ξ = lqXi: ξ(t) = (h/cα) ∫_t^T m(s) exp(-(1/cα) ∫_t^s η) ds with
m(s) = E[Y_s] (Bochner integral of the supplied Y); η = lqEta (5.2).
Matches the right side of (5.5) without O(N^-2): the explicit Euler scheme of (5.1a) with drift
-(1/c_α)(η_t x + ξ_t) evaluated at the left grid point, driven by the same increments as X̂^P
("simultaneously generated"); η_{t_i}X^MS_i + ξ_{t_i} - Ŷ^P_i; "σ η_i" read as σ η(t_i); one max over
i = 0..N inclusive of the sum; Z sum with τ_N; expectation over W for fixed weights; ξ as in (5.2).
Choices: E[Y_s] is taken from the supplied Y process, not from the closed form x0 η̄ e^{...} (equal
when Y is the solution; avoids lqEtaBarDen); Bochner ∫ Y is 0 if Y_s is not integrable and the
interval integral is 0 if not integrable — neither arises for the solution of (5.1) (square
integrable, continuous mean). Values in ENNReal.
