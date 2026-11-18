- The clause name ("with adapted coefficients") and the declared correction mention only
  adaptedness. The statement also uses `BrownianSetting`, a Brownian motion defined for all times on
  the given space with F_0 independent of the whole path. `audit/READINGS.md` row 44 calls this a
  representation choice ("restriction is immediate"). I disagree: restriction goes from this
  setting to the paper's, not back; a space carrying only a Brownian motion on [0,T] is not an
  instance, and row 44 itself says (H.1)(1) does not transfer to the product extension, so this
  theorem cannot be applied to a paper instance as a black box. It is narrower; the `_on` clause is
  the paper's setting. The clause name should say so (e.g. "Brownian motion on all times").
- The reason given is right: I reached the same counterexample blind (change Yh_N alone; err
  does not see it). The name "without the bound by ERR" under-describes the statement: it also
  contains the err_pi bounds of the theorem's 'Moreover' sentence, (a) and (b), and (b) replaces
  the dropped inequality.
- The account does not say that C is also uniform in rho (the modulus of (H.2)) and that N_0 is left per instance; both are my reading of Remark 3.1 too, so no disagreement, but worth recording.
