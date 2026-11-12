### RSZ:sec4:deep-bsde-loss: MVFBSDE.LinearGrowth
Pins: manuscript RSZ 2007.07731v3; project ea1e2e0ef845ee282d5391823a5b1227d1bc15b7; hash 428e3a52d42f01f422413dd5cad114fd (pl-fp-v1:12cf1c75c95567b97628ff21f8800f393701c619844ee43f569b662dd55fd8f9); source source=RSZ:sec4:deep-bsde-loss@78afa4738755638ec85f816fc8fb6882d45caa8c34b7c57c4565488d3a404a70
Reviewer: llm:claude-auditor-m (model, claude-auditor-m, self-declared); 2026-11-12T17:05:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T16:58:17Z):
# Reading (mine): linear growth of the Deep BSDE parametrisation

Passage: l. 3057 (Deep BSDE terminal loss; C = Y x prod Z_i with Y a family of measurable maps
R^n -> R^m and Z_i of measurable maps R^n -> R^{m x d}) and Corollary 4.3's hypothesis (l. 3092)
"the functions in C are of linear growth", used in its proof (l. 3132) only to get the Deep BSDE
iterates square integrable (membership in S^0_N).
The paper does not define linear growth. Standard reading: a map phi: R^n -> R^k is of linear
growth if there is K >= 0 with |phi(x)| <= K(1 + |x|) for all x. "The functions in C are of linear
growth": each function y_0 and each z_i has its own constant (per function), not a constant
uniform over C; the proof only needs per-function constants, and the corollary's C does not
depend on them. Equivalent forms: |phi(x)| <= a + b|x|; |phi(x)|^2 <= K(1 + |x|^2). Any norm on
R^k, R^{m x d} gives the same notion. Measurability is part of C's definition, not of linear
growth. Check: per-function constant, for all x (not a.e.), no extra condition (Lipschitz,
continuity, boundedness would be narrower).

Comparison (verdict recorded 2026-11-12T17:04:28Z):
# Comparison: LinearGrowth

Lean: LinearGrowth phi := exists K : R, forall x, |phi x| <= K (1 + |x|). One constant per
function (per-function, as my reading requires; "the functions in C are of linear growth" gives
no uniformity over C), for all x (not a.e.), no measurability or continuity added. A negative K is
impossible unless the domain is empty, so this is the usual K >= 0 form. Norms are whatever the
types carry (Euclidean / Frobenius in uses). Faithful.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:04:40Z): # Disagreements

none
