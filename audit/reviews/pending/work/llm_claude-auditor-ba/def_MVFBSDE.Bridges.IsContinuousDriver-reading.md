# Reading: the driving martingale W — my interpretation

Source: Section 2 paragraph after (2.1): "W = (W_t)_{t in [0,T]} in M^2(0,T;R^d) is a given (possibly
piecewise-constant) martingale process satisfying for all i in N_{<N}, E_i[Delta W_i (Delta W_i)^*] =
tau_N I_d"; used by Prop 2.1, Cor 2.2, Thm 2.5, Thm 3.2, Remark 3.1, prose claims. Section 4 then takes W
a d-dimensional Brownian motion with F its augmented filtration plus independent F_0.

Object (my reading of the Sections 2-3 driver): W : Omega x [0,T] -> R^d such that
(i) W is F-adapted and square integrable (W in M^2);
(ii) W is an F-martingale on [0,T] (reading R1 of the martingale unit; the proofs use only grid
     increments);
(iii) for every i in {0,...,N-1}: E[Delta W_i Delta W_i^* | F_{t_i}] = tau_N I_d a.s., Delta W_i =
     W_{t_{i+1}} - W_{t_i}.
W need not be continuous or Brownian in Sections 2-3; "possibly piecewise-constant" explicitly admits
step martingales. A predicate that requires continuity of paths or Brownian motion would be narrower
than Section 2 (but is the Section 4 setting).
Quantifier issue: (iii) depends on N. W is introduced "for each N", so either W may depend on N, or a
single W must satisfy (iii) for every N in the range of the statement (Brownian motion does; a
piecewise-constant W on one grid in general does not satisfy it for other N). For statements "for all
N >= N_0" with a fixed W, requiring (iii) for every N excludes the step-driver case except for N fixed.
The name "continuous" suggests a continuous-time (not grid-only) W; I read it as (i)-(iii) with W indexed
by [0,T].
