# Comparison: def:MVFBSDE.Generator.SigmaMeasurableW2

Lean: measurability of (omega, s, theta, mu) -> 1_{[0,T]}(s) sigma(omega, s, theta, mu) on
(Omega x R) x (Triple x P_2-subtype), with the product of: Omega's instance sigma-algebra, Borel
of R, Borel of the Euclidean triple space, and `p2W2Borel` (Borel of the W2-ball topology on P_2);
codomain Mat n d with its Borel sigma-algebra.

Against (H.1) ("measurable functions" on Omega x [0,T] x R^n x R^m x R^{m x d} x P_2):
- Joint in all arguments, including omega: yes, as I read the paper.
- [0,T] versus R with indicator: measurability on R of the extension by zero is equivalent to
  measurability on the measurable subset [0,T] with the subspace sigma-algebra (Borel of [0,T]).
  Representation choice.
- R^n x R^m x R^{m x d} as one Euclidean space `Triple`: its Borel sigma-algebra is the product
  of the three Borel sigma-algebras (separable). Representation choice.
- P_2: a subtype of measures with finite second moment, with the Borel sigma-algebra of W2,
  the reading I take for the paper's "endowed with the 2-Wasserstein distance". The map is only
  asked to be measurable on P_2; sigma's values at measures outside P_2 are not constrained and
  never enter this condition. Nothing here quantifies over laws outside P_2.
- Omega's sigma-algebra: the ambient instance (in use, the F of the probability space). The paper
  does not name it; F is my reading. No adaptedness is asked here (the owner's convention is a
  separate matter).
- Nothing more is asked (no continuity, no progressive measurability).

Verdict: faithful with representation choices. Coverage full (of sigma's measurability; b, f, g
are other units).
