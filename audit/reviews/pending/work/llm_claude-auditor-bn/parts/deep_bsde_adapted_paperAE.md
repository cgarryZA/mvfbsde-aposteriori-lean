# Corollary 4.3 (line 3090): the Deep BSDE terminal loss controls err

**Objects.** For N and measurable y_0 : R^n -> R^m, z_i : R^n -> R^{m x d} (i < N), the scheme
(4.4): Xh_0 = xi_0, Yh_0 = y_0(Xh_0), Zh_i = z_i(Xh_i), and explicit Euler steps
Xh_{i+1} = Xh_i + b(t_i, Thetah_i, law Thetah_i) tau_N + sigma(...) Delta W_i,
Yh_{i+1} = Yh_i - f(...) tau_N + Zh_i Delta W_i, with the exact laws; extended piecewise
constant. The trial class C = Y x prod_{i<N} Z_i (parametric families of measurable
functions) depends on N through its index set.

**Hypotheses.** Section 4 setting, (H.1)-(H.2), and all functions in C are of linear growth
(|y_0(x)| <= K(1 + |x|), etc.; the growth constants may vary with the function). (X,Y,Z) the
solution. (Adapted coefficients by convention; they are needed for Xh to be adapted.)

**Claim.** There is C > 0 and N_0 such that for all N >= N_0 and all (y_0, {z_i}) in C:
  err(Xh^{y,z}, Yh^{y,z}, Zh^{y,z}) <= C (omega_bar(tau_N)^2 + R_pi(X,Y,Z)
                                        + E|Yh_N - g(Xh_N, law Xh_N)|^2).
C does not depend on N, on the particular (y_0, z), nor (since C must work for every N and
C changes with N) on the trial class; so the claim is for every family of measurable
linear-growth functions. A statement over all measurable linear-growth (y_0, z_i) covers every
choice of C. The error is err (4.1), continuous, without endpoint; the loss is the terminal
loss. Linear growth is a hypothesis; requiring more (bounded, Lipschitz, continuous z_i) would
be narrower.
