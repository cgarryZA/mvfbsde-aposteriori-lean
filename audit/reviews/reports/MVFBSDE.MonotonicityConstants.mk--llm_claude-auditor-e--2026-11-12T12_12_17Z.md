### RSZ:assum:fbsde_discrete_exp, RSZ:item:monotone_exp: MVFBSDE.MonotonicityConstants.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 2c62953d8610cf080000000000000000 (pl-fp-v1:8d3196bc1afdced2ceceb1ed4c93543f7084feccc1595f5253c9b5f8db6bd98c); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:17Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:10Z):
Unit MonotonicityConstants.mk: the constructor of the constants structure, read with it.

# Reading: the constants of (H.1)(1) (my interpretation)

Passage (H.1)(1), line 930-946, first sentence: there exist a full-rank matrix G in R^{m x n}
and constants alpha >= 0, beta_1, beta_2 >= 0 with
  (a) alpha + beta_1 > 0,
  (b) beta_1 + beta_2 > 0,
  (c) if m < n then beta_1 > 0,
  (d) if m > n then alpha > 0 and beta_2 > 0 (the "resp." pairs m>n with both alpha>0, beta_2>0).
Full rank of an m x n matrix: rank = min(m, n) (injective when m >= n, surjective when m <= n).
No condition beyond (a)-(d) when m = n. G is real, deterministic, constant in t.
Edge cases: with m < n, (c) makes (a),(b) automatic; with m > n, (d) makes (a),(b) automatic.
A Lean structure bundling G, alpha, beta_1, beta_2 with exactly these properties (and dims m, n)
matches. Representing G as a linear map R^n -> R^m with rank min(m,n) is equivalent.

Comparison (verdict recorded 2026-11-12T12:11:33Z):
Unit MonotonicityConstants.mk: the constructor, taking the nine conditions; judged with the structure.

# Comparison: MonotonicityConstants

Lean: G : Matrix (Fin m) (Fin n) ℝ with G.rank = min m n; 0 ≤ α, 0 ≤ β₁, 0 ≤ β₂; 0 < α + β₁;
0 < β₁ + β₂; m < n → 0 < β₁; n < m → 0 < α; n < m → 0 < β₂.
Paper (H.1)(1): G ∈ R^{m×n} full rank; α ≥ 0, β₁, β₂ ≥ 0; α + β₁ > 0; β₁ + β₂ > 0; β₁ > 0 when
m < n; α > 0 and β₂ > 0 when m > n.
Every condition matches one for one; full rank of an m×n matrix is rank = min(m,n). No condition
at m = n beyond the sums, as printed. Verdict: faithful.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:45Z): none. READINGS.md row 14 reads full rank as rank min(m,n) and the 'resp.' as both α > 0 and β₂ > 0, as I did.
