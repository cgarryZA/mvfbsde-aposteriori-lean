# Comparison: def:MVFBSDE.p2W2Borel

Lean: `borel` of `p2BallTopology` on the subtype {mu : Measure Triple // mu in P2 Triple}, where
P2 = probability measures with int |x|^2 dmu < infinity. This is the Borel sigma-algebra of the
W2 topology on P_2(R^{n+m+md}), exactly my reading (the paper prints no sigma-algebra; this is the
canonical one, equal to the evaluation-map and weak-trace sigma-algebras). Its correctness rests
on `p2BallTopology` being the W2 metric topology (reviewed as its own unit: it is). Stated for
the triple space only, which is where sigma's laws live; a Triple n 0 d is isometric to R^n, so
nothing is lost in generality. Verdict: faithful. Coverage full.
