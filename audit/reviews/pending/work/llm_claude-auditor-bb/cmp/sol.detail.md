1. Z progressively measurable (IsItoIntegrand) rather than merely adapted: choice of version;
   every adapted measurable Z has a progressive modification, equal dt x dP a.e. and a.s. at
   each time, leaving the equations and all quantities of Prop 4.1, Thm 4.2, Cor 4.3 unchanged.
2. sigma(., Theta, Law(Theta)) required to be an Ito integrand (progressive, E int |.|^2 finite):
   the condition for the printed int sigma dW to be defined; holds for a suitable version of the
   paper's solution under H.1 with adapted coefficients.
3. a.s. integrability of b(., Theta, Law(Theta)) and f(., Theta, Law(Theta)) on [0,T]: the
   condition for the printed ds-integrals to be defined (prevents Lean's value 0 for a
   non-integrable Bochner integral from making a non-solution a solution); implied by H.1.
4. Joint measurability of X, Y in M^2: needed for E int_0^T |U|^2 ds to make sense.
5. M^2's "square integrable" read as E int_0^T |U|^2 ds finite (the paper does not say).
6. Coefficients evaluated at every measure, including Law(Theta_s) outside P_2 on a dt-null set
   of times: only integrands on a null time set are affected.
7. Equalities for each t in [0,T] almost surely, with the Ito integrals given as existentials
   satisfying IsMatItoIntegralAt (unique a.s.).
