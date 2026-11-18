- The clause name ("with adapted coefficients") and the declared correction mention only
  adaptedness. The statement also uses `BrownianSetting`, a Brownian motion defined for all times on
  the given space with F_0 independent of the whole path. `audit/READINGS.md` row 44 calls this a
  representation choice ("restriction is immediate"). I disagree: restriction goes from this
  setting to the paper's, not back; a space carrying only a Brownian motion on [0,T] is not an
  instance, and row 44 itself says (H.1)(1) does not transfer to the product extension, so this
  theorem cannot be applied to a paper instance as a black box. It is narrower; the `_on` clause is
  the paper's setting. The clause name should say so (e.g. "Brownian motion on all times").
- Not in the account: C is quantified before d, so the statement claims C independent of the dimension d, which is more than 'constants in (H.1)' if d is one of them (harmless for faithfulness; consistent with Remark 3.1). Lemma A.3 has no finite-horizon clause (row 44 says so), so the paper's Lemma A.3 in its own setting is not covered.
