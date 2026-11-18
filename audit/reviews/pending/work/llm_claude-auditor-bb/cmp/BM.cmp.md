Lean: `BrownianMotionOn P T W` for a real process W : R -> Omega -> R: W_t measurable for t in
[0,T]; (t, omega) -> W_t(omega) measurable on [0,T] x Omega; W_0 = 0 a.s.; for 0 <= s < t <= T,
the law of W_t - W_s is N(0, t - s); a.s. continuous paths on [0,T]; W_t - W_s independent of
sigma(W_u : u in [0,s]).
Paper: a (standard) Brownian motion on [0,T]; the d-dimensional one of Section 4 is built in
BrownianSettingOn from d of these, so this unit is the one-dimensional coordinate.
Matches: start at 0, Gaussian increments with variance t - s and mean 0, independence of the
increment from the natural past (which together with Gaussian increments gives independent
increments), continuity, time set [0,T] (values outside [0,T] unconstrained except at 0, and
never used). Mass of P: the Gaussian-law field forces P(Omega) = 1 as soon as T > 0.
Differs: (1) start and continuity are a.s. (paper leaves this open; standard); (2) joint
measurability on [0,T] x Omega is required. It is not implied by the other fields (a version
modified on a measurable null singleton by a non-Borel function of t satisfies every other field
and fails it). But it is a choice of version: given any W with the other fields, W' = W on the
complement of a measurable null set off which paths are continuous (and 0 on it) is
indistinguishable from W, satisfies all fields (continuous in t and measurable in omega gives
joint measurability), and generates the same augmented filtration, the same laws, the same Ito
integrals and the same L^2 quantities. Under the other standard convention (every path
continuous) joint measurability is implied, so every such Brownian motion is admitted.
Verdict: faithful with representation choices, coverage full.
