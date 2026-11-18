1. Z and sigma(s, Theta_s, Law Theta_s) required progressive (Ito integrands) whereas the paper says only
   "adapted": the stochastic integrals in (1.1) need it; an adapted jointly measurable Z has a progressive
   modification equal dt x dP-a.e., which changes the ds-integrands only on a null set of times and leaves
   the Ito integrals unchanged, so the class of solutions is the paper's up to modification.
2. b, f integrable on [0, T] for a.e. omega: needed for the printed ds-integrals to exist; prevents a
   Bochner-integral totalisation to 0.
3. Equations asked for each t in [0, T] almost surely (not a.s. simultaneously for all t): the printed
   "for all t" with equalities in the a.s. sense; the two agree for the continuous versions.
4. Stochastic integral characterised through simple predictable approximations (external library type
   SimplePredictable, not expanded by `show`; I take it by its name as the usual elementary predictable
   processes with F-measurable values on a partition of [0, T]). If that type were degenerate the field
   could be vacuous; I could not inspect it.
5. Laws as pushforward measures; at s = T the paper prints the law of X_T alone for g and the triple law only
   for t < T, which affects the ds-integrands at one time only.
