Lean: `IsItoIntegralAt P F T w h t J` iff J is a.e. strongly measurable and, for every sequence
G_n of SimplePredictable integrands on [0,T] whose coefficients xi_i are F_{t_i}-measurable and
with E int_{[0,t]} |G_n - h|^2 -> 0, E|elemIntegral w G_n t - J|^2 -> 0.
Paper: int_0^t h dW, the Ito integral of a progressively measurable (paper: adapted) h with
E int_0^T |h|^2 < infinity against a Brownian motion for F; defined as the L^2 limit of
elementary integrals, unique a.s.
Matches: when w is an F-Brownian motion and h is in the paper's class, approximating adapted
simple sequences exist (density) and, by the Ito isometry, every one of them has elementary
integrals converging in L^2 to the Ito integral; hence J satisfies the predicate iff J equals
int_0^t h dw a.s. The approximants are adapted to the filtration given as argument (in the
uses: the augmented filtration of the setting), not to the raw one.
Differs: (1) a characterisation by a universal property rather than a construction; (2) outside
the paper's domain the predicate is degenerate: if no adapted simple sequence approximates h (h
not a.e. equal to a progressive square-integrable process) every a.e.-measurable J satisfies it,
and if w is not an F-Brownian motion it may be unsatisfiable. Where it is used here
(IsMatItoIntegralAt inside SolvesMVFBSDEOn), the integrand is required to be an `IsItoIntegrand`
for the setting's augmented filtration and w is a coordinate of the setting's Brownian motion,
an F-Brownian motion, so the degenerate case does not arise there. Any other use of the
predicate must supply that hypothesis. Verdict: faithful with representation choices, coverage
full.
