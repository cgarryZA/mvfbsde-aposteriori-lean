# Comparison: rmk22_LQ_mfg_corrected vs Remark 2.2 (and Section 5.1's claim)

Lean: for x0, T, c_alpha, s, c_x, hbar > 0, c_g real, with -c_x + hbar^2/(4c_alpha) < 0, and
every one-dimensional Brownian setting: (exists G, alpha, beta_1, beta_2, L with H1) iff c_g > 0;
and if c_g > 0, H1 holds with G = 1, alpha = c_g, beta_1 = 0, beta_2 = c_x - hbar^2/(4c_alpha),
some L.

Against Section 5.1 (lines around 3290): the generator matches (5.1); the printed parameter
conditions (x0, T, c_alpha, sigma, c_x, hbar > 0 and the inequality) are the Lean's; the printed
constants G = 1, alpha = c_g, beta_1 = 0, beta_2 = c_x - hbar^2/(4c_alpha) are the Lean's; L is
existential (the paper names none). The correction c_g > 0 is needed: (H.1)(1) requires
alpha + beta_1 > 0, beta_1 = 0 is forced because sigma is constant (dZ-term), G must be positive
(case dX = 0), so alpha > 0 needs c_g > 0. My computation agrees with the iff, including the
monotonicity bound by Young's inequality. (H.2), also claimed in 5.1, is not stated.

Against Remark 2.2: this is a fact about the paper's own MFG example, not the remark's general
sentence. It implies the remark's MFG half in the existential reading (instantiate the paper's
numerical values c_alpha = 10/3, sigma = 0.7, c_x = 2, hbar = 2, x0 = 1, c_g = 0.3, T > 0:
-2 + 0.3 < 0, c_g > 0), and states more (the necessity of c_g > 0, the constants). Control
problems and the G sentence are not covered. Same Brownian-setting caveat as for rmk22_LQ_some.

Verdict: broader (as a statement of Remark 2.2's MFG half); coverage partial. As a statement of
Section 5.1's sentence it is a faithful correction (c_g > 0 added, shown necessary).
