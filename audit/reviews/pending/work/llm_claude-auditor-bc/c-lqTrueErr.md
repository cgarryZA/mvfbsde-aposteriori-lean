Lean: lqTrueErr ... S X Y N K xmin xmax a b = errGridAt P T N X Y Zg Xh Yh Zh =
  ⨆_{i : Fin (N+1)} (E‖X(t_i) - Xh_i‖² + E‖Y(t_i) - Yh_i‖²) + Σ_{i : Fin N} E‖Zg_i - Zh_i‖² · τ_N,
lintegrals in ENNReal, with Zg_i = σ η(t_i) (lqEta, (5.2)), Xh = hybridX (Xh_0 = x0, Xh_{i+1} =
Xh_i - (1/cα) ŷ_i(Xh_i) τ + σ(W_{t_{i+1}} - W_{t_i}), S's Brownian motion), Yh_N = c_g Xh_N, Yh_i =
ŷ_i(Xh_i), Zh_i = ẑ_i(Xh_i), ŷ_i = a_i·γ, ẑ_i = b_i·γ, γ the indicator basis on [xmin,xmax].
Matches the left side of (5.5): one max over i = 0..N (inclusive) of the SUM of the X and Y mean
squares; Z sum over i = 0..N-1 times τ_N; squared errors; expectation over the Brownian motion W
for fixed (deterministic) weights a, b (the numerical solution given); Xh driven by the same W as
X; (5.3) exactly. lqEta agrees with (5.2) term by term.
Choices: Z at grid times is σ η(t_i), the closed form the paper derives (Z_t = σ η_t), rather than a
Z process argument; X, Y are arguments, so that they are the solution of (5.1) is for the claim
to assume; values in ENNReal (no integrability side condition; with bounded ŷ the hat processes
are square integrable, so the value is the real one whenever X, Y are square integrable). The
parameter _h is unused (the left side does not involve h̄). ⨆ over a nonempty finite type in
ENNReal is the max.
