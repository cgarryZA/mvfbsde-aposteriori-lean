Comparison (def:MVFBSDE.lqEtaBarDen against RSZ:sec5.1:mean-Y, line 3323).
Lean: lqEtaBarDen cα cx h cg T t = δm*E - δp - cg*B*(E-1), with B = 1/cα, C = cx, D = -h/(2cα),
δp = -D + √(D²+BC), δm = -D - √(D²+BC), E = exp((δp-δm)(T-t)).
Paper: (δ⁻ e^{(δ⁺-δ⁻)(T-t)} - δ⁺) - c_g B (e^{(δ⁺-δ⁻)(T-t)} - 1), B = 1/c_α, C = "C_x", same δ±, D.
Matches term by term: parenthesisation, signs, exponent (δ⁺-δ⁻)(T-t), the factor c_g B.
Only point: the paper prints C = C_x, a symbol defined nowhere; Lean takes C = cx (the model's c_x).
That is the reading the mean ODE supports (my reading notes the Riccati equation etabar' =
B etabar² + 2D etabar - c_x). With c_α, c_x > 0 the radicand is positive, so Real.sqrt is the
paper's square root; 1/cα is Lean's total division only at cα = 0, excluded by the paper (c_α > 0).
The definition admits every real t; the paper uses t in [0,T]; harmless.
