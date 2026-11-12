### RSZ:lemma:gronwall: MVFBSDE.PaperSpec.lemma_gronwall
Pins: manuscript RSZ 2007.07731v3; project 46927fe73dc6704cf55ffcc3a1baaf91a1f9ac7f; hash ed839d34f480cba17202a8867e7eee34 (pl-fp-v1:a259bf0ea6589fa2461c09f6fd265ff1f52f5c7221fc64e7655ce5cdc60d1071); source source=RSZ:lemma:gronwall@f70c761c2cf81a42f71092e92eff4e0c7e7703b93b3d33189744b2d9b54a8d2b
Reviewer: llm:claude-auditor-a (model, claude-auditor-a, self-declared); 2026-11-12T09:39:24Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T09:38:33Z):
# Reading of Lemma A.1 (arXiv v3, lines 4187-4196), discrete Gronwall lemma

This is my interpretation of the printed statement; the paper attributes it to a reference
(Holte 2009) and gives no proof of it here.

## Setting and data
- Two real sequences y = (y_n) and g = (g_n), both indexed by n in N u {0} (so by Lean's `Nat`,
  index 0 included).
- A real constant c.

## Hypotheses (as printed)
1. y_n >= 0 for every n >= 0.
2. g_n >= 0 for every n >= 0.
3. c >= 0.
4. For every n >= 0: y_n <= c + sum_{k=0}^{n-1} g_k y_k. The sum runs over k = 0, ..., n-1
   (n terms; empty for n = 0, so the n = 0 instance reads y_0 <= c). The hypothesis is required
   for ALL n, not only up to a horizon N.

## Conclusion (as printed)
For every n >= 0: max_{k=1,...,n} y_k <= c * exp(sum_{k=0}^{n-1} g_k).
- Constant: exactly c (not a multiple), factor exp of the sum of g_k over k = 0..n-1 (n terms,
  the same range as in the hypothesis). No other constant appears; nothing depends on anything.
- Quantifier order: the sequences and c are fixed first; hypothesis is a universal over n;
  conclusion a universal over n. No existential.

## Edge case n = 0 (ambiguity)
The maximum over k = 1..0 is over an empty index set, which the paper leaves undefined. Readings:
(a) the n = 0 case is void (nothing asserted); (b) empty max = 0 (natural for nonnegative
sequences), giving 0 <= c, true by c >= 0; (c) empty max = -infinity, true. All readings make the
n = 0 instance trivially true, so they agree in content. A formalisation as
"for all n and all k with 1 <= k <= n, y_k <= c exp(sum_{j<n} g_j)" is an exact rendering of the
max (max over a finite set bounded iff each element bounded) and is void at n = 0.
Note that y_0 is NOT in the printed maximum (k starts at 1); a Lean version including k = 0 would
assert y_0 <= c exp(sum_{j<n} g_j), which is stronger as a conclusion but follows from the n = 0
hypothesis and g >= 0, so the propositions are equivalent as implications. I would count that as
a representation choice only if stated so; strictly it is a different conclusion.

## Equivalent forms I would accept (my judgement)
- Pointwise form "for all n, y_n <= c exp(sum_{k<n} g_k)": with g >= 0 the exponent is
  monotone in n, so pointwise-for-all-n and max-for-all-n are equivalent given hypothesis 4
  (n = 0 instance of the pointwise form is the n = 0 hypothesis). Acceptable as a
  representation choice, but the change of shape should be named.
- Dropping hypothesis 1 (y >= 0) gives a broader but still true statement (the induction only
  uses g >= 0 and c >= 0). Dropping c >= 0 would make it false (c < 0, g_0 > 0 large).
- Restricting the hypothesis to n <= N with conclusion for n <= N is a broader (finite-horizon)
  statement; it recovers the printed one by instantiating with every N.

## Truth
The printed statement is true: by induction y_n <= c prod_{k<n}(1+g_k) <= c exp(sum_{k<n} g_k),
and for 1 <= k <= n the bound for k is at most the bound for n since g >= 0.

## What to check in the Lean
Index type Nat; real-valued; three nonnegativity hypotheses (y may be dropped: broader; extra
ones: narrower); hypothesis sum over `Finset.range n` of g k * y k, for all n; conclusion
range k in 1..n (or a justified equivalent), exponent sum over `Finset.range n` of g, factor c,
`Real.exp`; n = 0 handled without asserting something false or adding a hypothesis n >= 1.
Vacuity: the hypotheses are jointly satisfiable non-degenerately, e.g. g_n = 1, c = 1,
y_n = 1 (1 <= 1 + n); a witness should have c > 0, some g_n > 0, some y_n > 0.

Comparison (verdict recorded 2026-11-12T09:39:10Z):
Comparison of the paper's Lemma A.1 (arXiv v3, lines 4187-4196) with
MVFBSDE.PaperSpec.lemma_gronwall, as elaborated by `review show`.

Matches, line by line against my locked reading:
- Data: y g : Nat -> Real (index set N u {0}, index 0 included), c : Real. Matches.
- Hypotheses: 0 <= y n for all n; 0 <= g n for all n; 0 <= c. Exactly the three printed
  nonnegativity assumptions, no extra and none missing.
- Recursive hypothesis: for all n, y n <= c + sum over Finset.range n of g k * y k. Range
  k = 0..n-1 as printed; required for every n (no horizon), as printed; the n = 0 instance is
  y 0 <= c, as in the paper.
- Conclusion: for all n and all k in Finset.Icc 1 n, y k <= c * Real.exp (sum over
  Finset.range n of g j). Factor exactly c, exponent the sum of g over j = 0..n-1 as printed,
  Real.exp. The universal over n sits outside, as the printed "for all n".
- Quantifier order: sequences and c first, then hypotheses, then the conclusion's universals.
  No existential, no constant to depend on anything.

Representation choices (harmless):
1. The printed max over k = 1..n is expressed as "every k in Icc 1 n satisfies the bound". For
   n >= 1 the two are equivalent (a maximum over a finite nonempty set is bounded iff each
   element is). For n = 0 the paper's maximum is over the empty set and undefined; the Lean
   makes that instance void, which agrees with every reasonable convention (void, empty max = 0
   giving 0 <= c, empty max = -infinity), all of which are trivially true. No totalised
   operation (no Finset.sup / max of an empty set) is used, so no junk value enters.
2. y_0 is excluded from the conclusion, as in the paper (Icc starts at 1); not strengthened.

Vacuity: the hypotheses are jointly satisfiable away from degenerate cases; the author's witness
(examined after deciding nothing else) is y n = 2^n, g = 1, c = 1, which I checked by hand to be
the spec's four hypotheses instantiated: 0 <= 2^n, 0 <= 1, 0 <= 1, and 2^n <= 1 + sum_{k<n} 2^k
(an equality). It has c > 0, g > 0 and unbounded y > 0, so the conclusion is exercised
non-trivially (2^k <= e^n for k <= n). The printed statement is true (induction gives
y_n <= c prod_{k<n}(1+g_k) <= c exp(sum_{k<n} g_k), and the bound is monotone in n), so no
refutation is needed.

Verdict: faithful with representation choices (choice 1). Coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choice: the printed maximum of y_k over k = 1..n is stated as "for every k in
Finset.Icc 1 n, y k is at most the bound". For n >= 1 this is equivalent to the printed maximum
bound. For n = 0 the printed maximum is over an empty set and undefined; the Lean instance is
void, which agrees with every convention for the empty maximum (each makes that instance
trivially true under c >= 0). No totalised maximum or supremum is used. Nothing else differs.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T09:39:10Z): None with any recorded account: the author review for this unit is empty (no correspondence
note, no symbol links, no earlier reviews), and audit/READINGS.md does not exist on this
branch, so there was no author's list of deviations to compare against. The assessment's scope
note (to be proved rather than cited; reduction to a recursive discrete Gronwall applied to the
partial sums) is consistent with my reading and is not a statement of correspondence.
The witness named on the declaration (y n = 2^n, g = 1, c = 1) instantiates the four
hypotheses non-degenerately; I agree with it.
