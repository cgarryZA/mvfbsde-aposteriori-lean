# Journal version against arXiv v3: differences

Sources: arXiv v3 LaTeX (`mft_fbsde_revision.tex`, non-comment lines; line numbers refer to it)
and the journal PDF (47 pages; "page n" below is the PDF page, printed page number = 2322 + n).
Method: every journal page was read as an image beside the arXiv source, display by display;
statement displays were re-read at 170-260 dpi crops; the prose was also compared word by word
by script (alphabetic words of the LaTeX against `pdftotext` output), and the equation numbering
of arXiv v3 was reconstructed from the source and compared with the journal's.
The item-by-item list (57 items, arXiv order) is `diff.json`.

## Summary

**The journal version does not change the mathematics of arXiv v3.** No hypothesis, conclusion,
constant, exponent, index range, definition, scheme, estimator, proof step or numerical fact
differs between the two versions, apart from one parenthesis in Proposition 2.1 / 2.4 (below),
which is a typesetting difference that, read literally, makes the journal's statement false.
The prose of the two versions is identical word for word except for a handful of spelling and
wording changes listed below. All equation numbers ((1.1) to (5.12), (A.1) to (A.28)) coincide.
What differs is the numbering of statements, and a few typographical points.

As far as could be seen, arXiv v3 (7 June 2023, after the 19 May 2023 revision) is the accepted manuscript, and the
journal is its copy-edited form. Classes: identical 37, renumbered 11, reworded 3, corrected 2,
regressed 4 (all four typographical), changed 0, removed 0, new 0.

## Numbering map (checked; the map in `paper/README.md` is correct)

The order-based map in `paper/README.md` is right in every row. arXiv v3 numbers theorems,
propositions, lemmas and corollaries in one counter per section and Remarks and Definitions in
separate counters; the journal uses one counter per section for all of them. Equation numbers do
not change.

| arXiv v3 | Journal | arXiv lines | Journal page |
|---|---|---|---|
| Remark 2.1 | Remark 2.1 | 877-914 | 5-6 |
| (H.1) (1)-(3) | (H.1) (1)-(3) | 919-1011 | 6 |
| Remark 2.2 | Remark 2.2 | 1014-1084 | 6-7 |
| Definition 2.1 | **Definition 2.3** | 1090-1136 | 7 |
| Proposition 2.1 | **Proposition 2.4** | 1203-1280 | 8 |
| Corollary 2.2 | **Corollary 2.5** | 1290-1300 | 8 |
| Lemma 2.3 | **Lemma 2.6** | 1309-1318 | 8 |
| Proposition 2.4 | **Proposition 2.7** | 1360-1383 | 8-9 |
| Theorem 2.5 | **Theorem 2.8** | 1482-1487 | 10 |
| Theorem 3.1 | Theorem 3.1 | 1645-1685 | 11 |
| Theorem 3.2 | Theorem 3.2 | 2095-2134 | 13 |
| Remark 3.1 | **Remark 3.3** | 2136-2151 | 14 |
| (H.2) | (H.2) | 2418-2429 | 15 |
| Remark 4.1 | Remark 4.1 | 2593-2657 | 16 |
| Proposition 4.1 | **Proposition 4.2** | 2666-2717 | 16 |
| Theorem 4.2 | **Theorem 4.3** | 2725-2771 | 17 |
| Remark 4.2 | **Remark 4.4** | 3000-3020 | 18 |
| Corollary 4.3 | **Corollary 4.5** | 3090-3129 | 19 |
| Remark 4.3 | **Remark 4.6** | 3145-3234 | 19-20 |
| Lemmas A.1-A.3 | Lemmas A.1-A.3 | 4187-5489 | 32, 32, 42-43 |
| Equations (1.1)-(5.12), (A.1)-(A.28) | same numbers | | |

Note for the audit: the journal's Proposition 2.4 is arXiv's Proposition 2.1, and the journal's
Proposition 2.7 is a different statement from arXiv's Proposition 2.4 (arXiv's 2.4 is the
journal's 2.7). Any reference "Proposition 2.4" must say which version it means.

## Differences that touch a statement, most important first

1. **Proposition 2.1 (arXiv) = Proposition 2.4 (journal), drift term of the stability bound**
   (arXiv lines 1268; journal page 8). Same hypotheses, same left-hand side, same other terms.
   - arXiv v3: the drift term opens a parenthesis after lambda_0 and never closes it:
     roughly "E|lambda_0 ( b(t_i, Thetabar_i, law) - bbar(...) + phi_i - phibar_i |^2" (not well
     formed).
   - Journal: the parenthesis is closed after phibar_i, so the term is
     E|lambda_0 (b - bbar + phi_i - phibar_i)|^2 tau_N.
   - Consequence (my argument): read literally, the journal weights the perturbation phi - phibar
     by lambda_0 too. At lambda_0 = 0 with all other data equal and phi != phibar, the left-hand
     side is positive (otherwise the two X-increments would agree) and the right-hand side is 0,
     so the literal journal statement is false; for lambda_0 in (0,1) it asserts more than the
     proof gives. The f- and sigma-terms of both versions and the proof (Lemma A.2, (A.5), (A.8),
     (A.9)) all have |lambda_0 (bhat - bbar) + delta phi|^2, which is the evident intended reading
     of both versions (my interpretation). Class `regressed` (typographical), confidence medium
     on the class, high on what is printed. No other result is affected: Theorem 3.2's proof uses
     lambda_0 = 1, the proof of arXiv Proposition 2.4 (journal 2.7) uses a bound that follows
     from either reading.
   - For the formalisation: state the intended reading; on `main` (journal) the printed term is
     a candidate for "refuted beside a corrected statement".
2. **(H.1)(1), display (2.2)** (arXiv 954; journal page 6): the journal prints the term
   f(t, Theta_2, law of Theta_2) as "fv(t, Theta_2, ...)", a stray letter. arXiv is clean. Same
   condition intended (my reading). `regressed`, typographical.
3. **(4.2), ERR_pi** (arXiv 2538; journal page 15): arXiv prints an unmatched closing bracket
   before tau_N; the journal removes it. `corrected`, typographical.
4. **Proof of Lemma A.3, (A.24)** (arXiv 5738; journal page 45): the journal prints a stray "d"
   before (|Z_t - Zbar_i|^2 + |delta Z_i|^2) dt. `regressed`, typographical; proof unchanged.

## Differences in prose (no mathematics)

| Place | arXiv v3 | Journal | Class |
|---|---|---|---|
| Front matter | AMS classifications, "Key words" | no AMS line, "Keywords" | reworded |
| Intro, after (1.1) (378, 383) | coefficients named (b, sigma, g, h) | (b, sigma, f, g) | corrected |
| Intro (391) | "the solution to optimal mean field control problems" | stray word "red" before "optimal" | regressed |
| Intro (418, 424) | "discretized", "Second" | "discretize", "Secondly" | reworded |
| Intro (429-430) | citation list of regression schemes | slightly different list (Lionnet et al. 2015 appears, Ji et al. 2020 does not) | reworded, not audited further |
| Remark 2.2, Section 5 | "generalised", "minimising", "discretisation" | US spelling | reworded |
| Cross-references | arXiv numbers | journal numbers (table above) | renumbered |

## Identical, checked display by display

Abstract; (1.1), (1.2); notation; (2.1); Remark 2.1; (H.1)(2), (H.1)(3); Remark 2.2;
Definition 2.1/2.3; the lambda-family (2.3); Corollary 2.2/2.5; Lemma 2.3/2.6 and its discussion;
Proposition 2.4/2.7 with its proof and (2.4) (c_0 = 1/sqrt(2C), c in (0, c_0]); Theorem 2.5/2.8;
the estimator (3.1); Theorem 3.1 and its proof (3.2)-(3.5); (3.6)-(3.7); Theorem 3.2 and proof;
Remark 3.1/3.3; Section 4 setting; (H.2); (4.1), (4.3); Remark 4.1; Proposition 4.1/4.2;
Theorem 4.2/4.3 and proof, (4.4)-(4.6); Remark 4.2/4.4; (4.7) and the terminal loss;
Corollary 4.3/4.5 and proof; Remark 4.3/4.6; Section 5 (all set-ups, explicit solutions, parameters,
reported numbers, Table 1); Lemmas A.1, A.2, A.3; all appendix proofs (A.1)-(A.28);
acknowledgements.

## Printed the same in both versions, but doubtful (not version differences)

Reported so that neither audit silently repairs them; each is my reading.
- Proposition 2.1/2.4 and Lemma A.2: the second initial value is taken in L^2(F_0; R^m);
  presumably R^n.
- Proof of Proposition 2.4/2.7: gamma^c is defined with -beta_2 G z_i; presumably G x_i.
- (3.2), (3.7) and the proof of Theorem 4.2/4.3: the last maximum is printed without an
  expectation.
- Proof of Lemma A.2 and of Proposition 2.1/2.4: t ranges over [0,1] where [0,T] is meant.
- Section 5.2: "gamma in {0,2, 0.3, 0.5}" (0.2 meant); "Y^2_T = 0" where Y^1_T = 0 is meant;
  alpha_t versus a_t in the Riccati equation for (5.11).
- Remark 4.1: the decoupling fields are written both as calligraphic U, V and as U, V.

## What I could not determine

- Whether the parenthesis in Proposition 2.1/2.4 was changed by the authors or by the copy
  editor; only that the journal's closure disagrees with the proof.
- Figures were not compared beyond their captions (the brief excludes them); the journal's Figures
  1-4 have the same captions and visibly the same curves at page resolution.
- The reference list was not compared entry by entry.
- No arXiv source of the journal exists, so a sub-character difference inside a dense display
  that both my page reading and the word comparison would miss (for example a changed subscript
  in a long appendix display read only at page resolution) cannot be excluded; statement
  displays were all re-read at high resolution, proof displays mostly at page resolution.
