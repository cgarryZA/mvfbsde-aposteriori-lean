# Supplemental readings audit — 2026-11-12

Reviewer identifier: reviewer-s  
Review type: non-blind AI second reading  
Reviewed revision: b266a68ab562d4ac92ff85a7f18bad22e6c7e7d5  
Primary object: [audit/READINGS.md](../READINGS.md), rows 1–64

## Assessment and scope

The ledger generally makes sensible choices, and it has already corrected several important overclaims. It should not yet be treated as a certificate that every encoded proposition is equivalent to the corresponding printed proposition. Some rows describe generalisations, some narrow the admissible class, and some change the class occurring in a conclusion. Those distinctions matter independently of whether a proof compiles.

I independently checked the ledger against the supplied arXiv v3 PDF and the referenced Lean definitions and statement types. I inspected selected proof and counterexample sources where they bear on a reading. The endpoint definitions, Theorem 4.2 and Lemma A.2 were also checked visually. A targeted check of the published PDF's extracted text confirms the endpoint issue in the journal's Theorem 4.3; this is not a new complete comparison of the two versions.

This is **not a blind review**: earlier author reports and proposed diagnoses were visible before this review. It is also not human validation. No MachineChecked review lock, acceptance or refutation marker is created by this report. No independent Lean build or kernel/dependency audit was run. The full printed proof-step inventory, numerical experiments, general continuous existence theorem and external stochastic-calculus library are outside this review.

The main conclusions are:

- The endpoint omission in equation (4.1) is real. It defeats the estimator-by-\(\mathrm{ERR}\) inequality even for deterministic, adapted coefficients satisfying full (H.1)–(H.2), and even when the approximation satisfies the initial and terminal conditions exactly. A complete mathematical example is below.
- Missing coefficient adaptedness is a separate explicit-hypothesis issue. The finite-coin construction addresses Theorem 3.1's stated assumptions, not full (H.1). It should not be multiplied into a list of independently discovered errors.
- The multidimensional Bernoulli example is false under the ledger's coordinatewise interpretation. That interpretation is not the only reasonable reading of the paper's phrase.
- The ledger needs qualifications about square integrability, progressive representatives and augmentation. These are interpretation/translation obligations; they do not establish additional errors in the paper.
- Rows 2, 13, 31, 39, 50, 51 and 60 need wording or status updates. In particular, row 39 cites the wrong equation number.

All judgements below concern the pinned revision. Later changes need their own comparison.

## R1. A terminal-condition-preserving counterexample

**Paper locations:** arXiv v3, Definition 2.1, equations (1.2), (4.1)–(4.5), Theorem 4.2; journal, Definition 2.3 and Theorem 4.3, with the same equation numbers.  
**Ledger:** rows 53–56 and 64.  
**Code:** [Error.lean](../../MVFBSDEContinuous/Error.lean), [Estimator.lean](../../MVFBSDE/Estimator.lean), [SolutionSpace.lean](../../MVFBSDE/SolutionSpace.lean), [Section4.lean](../../MVFBSDEContinuous/PaperSpec/Section4.lean).

This is a mathematical derivation from the paper, not a claim that a new Lean proof has been added.

Fix one completed Wiener probability space, a scalar Brownian motion with its usual augmented natural filtration, \(T=1\), and \(\xi_0=0\). Use scalar dimensions and the deterministic, law-independent generator
\[
 b(t,x,y,z,\mu)=-y,\qquad
 \sigma(t,x,y,z,\mu)=-z,\qquad
 f(t,x,y,z,\mu)=x,\qquad
 g(x,\nu)=x.
\]

Take \(G=1\) and \(\alpha=\beta_1=\beta_2=L=1\). The coefficient side of the monotonicity inequality is
\[
 -\mathbb E|\delta Y|^2-\mathbb E|\delta Z|^2-\mathbb E|\delta X|^2,
\]
and the terminal side is \(\mathbb E|\delta X|^2\). Thus the two inequalities in (H.1)(1) hold with equality. Each coefficient is Lipschitz with constant 1 in the full Euclidean state norm, ignores the law, and vanishes at the origin. All measurability, adaptedness and integrability requirements hold. The coefficients are constant in time, so (H.2) holds with modulus zero.

The continuous solution \(X=Y=Z=0\) satisfies both equations directly. In particular, \(R_\pi=0\) and \(\bar Z_i=0\).

Fix \(a\ne0\). On every grid with \(N\ge1\), set
\[
 \widehat X_i=\widehat Y_i=0\quad(0\le i<N),\qquad
 \widehat X_N=\widehat Y_N=a,\qquad
 \widehat Z_i=0,\quad\widehat M_i=0.
\]
Extend \(X,Y,Z\) of the approximation constantly over the half-open grid cells as in the definition of \(\mathcal S_N\). These are deterministic adapted square-integrable processes. The zero martingale satisfies either the grid or the continuous-time interpretation of the martingale condition. The initial condition is exact, and
\[
 \widehat Y_N=g(\widehat X_N,\mathbb P_{\widehat X_N})=a
\]
makes the terminal condition exact too.

Equation (4.1) compares against \(\widehat X_i,\widehat Y_i\) only for \(i<N\). Even at \(t=T\), its last cell compares against index \(N-1\). Therefore
\[
 \mathrm{ERR}=0,\qquad R_\pi=0,\qquad \bar\omega(\tau_N)=0.
\]
Every coefficient evaluation in a residual is at a preterminal zero triple, hence is zero. The initial and terminal residuals vanish. The maximum forward residual is \(a^2\), and the maximum backward residual is \(a^2\). Consequently
\[
 \mathcal E_\pi=2a^2,\qquad \mathrm{ERR}_\pi=2a^2.
\]
The asserted inequality (4.5) would give \(2a^2\le0\).

The space, filtration, generator, exact solution and \(a\) are fixed for every \(N\); only the approximation on each grid changes. Thus neither the order of the threshold quantifiers nor a finite-space limitation affects this argument. It is also independent of anticipative coefficients and of the choice of a conditional-expectation version.

**Scope of the conclusion.** This refutes the literal estimator-by-\(\mathrm{ERR}\) bound for arbitrary triples in \(\mathcal S_N^0\). It does not refute the two bounds with \(\mathrm{ERR}_\pi\), the bound of \(\mathrm{ERR}\) by the estimator, or a result restricted to outputs of the Euler recursion. The displayed approximation is not such an output. Requiring only the correct terminal condition does not repair (4.5). Using \(\mathrm{ERR}_\pi\) is the already identified repair.

The repository's existing formal refutation uses its Brownian wrapper. Its formal paper-class identification remains a separate recorded obligation. The mathematical example above instead starts directly on the paper's usual Brownian setting. It does not claim to discharge that Lean obligation.

**Publication check:** the published PDF retains the endpoint convention in (4.1) and the estimator-by-\(\mathrm{ERR}\) inequality (4.5), now in Theorem 4.3. See the [publisher article](https://doi.org/10.1093/imanum/drad060) and [published PDF held by the institutional repository](https://ora.ox.ac.uk/objects/uuid%3A486b4aed-af89-43ad-868e-9dd96111f37b/files/rf1881n15v). The underlying derivation here uses the supplied arXiv v3 text; the publication check establishes that this point was not changed in that printing.

## R2. Missing adaptedness: retain the literal-hypothesis qualification

**Ledger:** rows 12, 13, 35 and 42.  
**Code:** [Generator.lean](../../MVFBSDE/Generator.lean), [Section3 acceptance](../../MVFBSDE/Acceptance/Section3.lean), [FiniteCoin.lean](../../MVFBSDE/Examples/FiniteCoin.lean).

The preamble's joint measurability and the origin condition (H.1)(3) do not imply adaptedness of the coefficient at arbitrary states. Theorem 3.1 expressly assumes (H.1)(2), and its proof uses martingale cancellation for coefficient evaluations.

The source declarations for the finite-coin construction explicitly include completeness, right-continuity, joint measurability, the driving covariance, a solution and an admissible approximation. I checked the connection between the named setting theorem and the negation theorem. I did not rerun their proofs. The source correctly says that this generator is not shown to satisfy monotonicity. Vanishing at the origin alone would never verify all of (H.1).

The constant's dependence only on \(T,L\) supports the uniform reading used there. This is a reason to describe the result as a failure of the **literal explicit-hypothesis formulation**, with adaptedness as the repair the proof uses. It is not evidence that the intended adapted theory fails.

Row 13 still groups Theorems 2.5 and 3.1 as false without qualification. Replace that sentence with:

> Full coefficient adaptedness is used by the proofs but is not explicitly stated in (H.1). Theorem 3.1 has the admissible finite-coin counterexample recorded in row 42. Refutations of other encoded clauses must retain their individual scope labels; a formal-class-only refutation is not a paper-class refutation.

The second generator in Proposition 2.1 is called a generator, and the preceding specification describes measurable coefficients. Reading its measurability from that context is reasonable. A nonmeasurable-set example should not be advertised as a defect in the proposition. Finiteness of a nonnegative expectation is a different issue from its measurability.

## R3. Square integrability is not one settled representation choice

**Ledger:** rows 18, 21, 47 and 60.  
**Code:** [Generator.lean](../../MVFBSDE/Generator.lean), [Equation.lean](../../MVFBSDEContinuous/Equation.lean).

The paper gives a short description of \(\mathcal M^2\) without displaying a norm. The ledger uses pointwise \(L^2\) for origin coefficients and grid values, but time-integrated \(L^2\) for continuous processes. It acknowledges the distinction, which is good. The distinction must also qualify any claim that the resulting hypothesis package is uniformly weaker or equivalent.

For example, on \([0,1]\), the deterministic process \(h(0)=0,\ h(t)=1/t\) for \(t>0\) has a finite second moment at every time but infinite time-integrated squared norm. Conversely, a jointly measurable adapted process \(U_t=\xi\,1_{\{t=t_*\}}\), with a finite-valued random variable \(\xi\) of infinite second moment already available in the initial sigma-algebra, has time-integrated squared norm zero and an infinite second moment at \(t_*\). These examples concern the definitions, not solutions of the paper's FBSDE.

For a finite step process and a positive step size, time-integrated \(L^2\) controls all preterminal grid values. It does not control the independent value at \(T\). That endpoint condition must be stated or inferred from an equation.

In Section 4, (H.2), the Lipschitz bound and the equations supply additional regularity. The current [Remark 4.1 proof](../../MVFBSDEContinuous/Acceptance/Section4Remark41.lean) and [solution estimates](../../MVFBSDEContinuous/PathRegularity/Solution.lean) explicitly develop such estimates. The old statement in row 60 about an outstanding proof should be reconciled with these files. I am not asserting that a single exported theorem covering every pointwise moment has already been located: the ledger should identify exactly which moment/regularity statement is proved, and which transfer remains.

**Requested change:** preserve this as a declared interpretation with result-specific bridges. Do not count the elementary missing integrability justifications as additional false theorems, and do not infer all-time moments from bare \(\mathcal M^2\) membership.

## R4. Progressive representatives, time versions and filtration

**Ledger:** rows 44–50 and 59–61.

Three distinct choices need separate treatment:

1. **Progressive integrands.** \(\mathrm{SolvesMVFBSDE}\) explicitly requires progressive versions of \(Z\) and the evaluated diffusion coefficient. This is appropriate for the library's Itô integral and for the intended stochastic equation. It is not literally identical to the paper's short description of adapted processes. A representative-transfer argument, including preservation of laws and equations where needed, is the way to justify equivalence. Merely dropping completeness elsewhere does not establish that the entire solution notion is broader.
2. **Equality in time.** The type uses “for every time, almost surely.” The usual continuous version of an Itô integral also supports an indistinguishable, all-times formulation. Row 50's rationale that an all-times statement would depend on the chosen version is incomplete: choosing continuous versions is standard and removes that ambiguity up to indistinguishability. The current weaker version is workable for the displayed quantities, which use expectations at each time rather than an expectation of a path supremum; its relationship to the conventional continuous solution should be recorded.
3. **Augmentation.** Taking the usual augmentation, including right-continuity, is a defensible reading of “augmented filtration,” especially alongside the paper's standing usual conditions. Completion of the raw filtration followed by the Brownian right-continuity theorem is another route. Row 59 should not present completion-only as the uniquely printed definition. If that interpretation is selected, the equality/transfer lemma is indeed an outstanding formal obligation. Agreement of conditional expectations in conclusions needs attention as well as agreement of adaptedness hypotheses.

A suggested replacement for the interpretive part of rows 45/59 is:

> We implement the usual augmentation of the raw Brownian filtration with the independent initial sigma-algebra. This is our reading of “augmented.” If the paper's phrase is instead read as completion of the raw filtration alone, equivalence uses its right-continuity theorem, not yet formalised here. Comparisons under that alternative reading must also transfer conditional expectations and solution predicates.

This report does not recommend silently restoring any refutation mark on that basis. It recommends settling the reading explicitly or supplying the transfer. R1 can meanwhile be evaluated directly in ordinary mathematics.

There is also a minor domain qualification in row 44: the library supplies a process on all nonnegative times, whereas the paper fixes a finite horizon. Restriction is immediate; representing every finite-horizon instance on the same space is not automatically an extension theorem. No failure of the estimates is inferred from this.

## R5. Bernoulli and quantifier readings

**Ledger:** rows 22, 24, 36–38, 40–42, 62 and 64.

The coordinatewise Bernoulli reading fails in dimension two. With independent fair signs \(\varepsilon_1,\varepsilon_2\), the centered product \(\varepsilon_1\varepsilon_2\) is orthogonal to both coordinate increments, so it cannot lie in their linear span at a one-step trivial-past time. A two-valued vector increment, by contrast, has covariance rank at most one and cannot satisfy the required nondegenerate covariance in dimension two. Neither fact refutes the familiar scalar Bernoulli example or the implication from predictable representation to \(M=0\).

The paper's phrase does not itself specify independent two-valued coordinates. Keep “under the coordinatewise multidimensional reading” attached to the finding, including any human-readable status. Calling the scalar clause a correction should not suggest that the paper unequivocally asserted the stronger coordinatewise version.

The ledger correctly recognises two other polarity issues:

- Enlarging a solution space strengthens uniqueness but weakens existence. A grid martingale need not be a continuous-time martingale for every intermediate sigma-algebra when extended constantly.
- Choosing a constant/threshold before the driver gives extra uniformity. Negating that stronger encoding need not negate the paper. Every object fixed before the threshold, including coefficients and filtration, must remain fixed in a counterexample for unbounded \(N\).

The explicit dependence sentence in Lemma A.2 places \(C\) before the epsilon parameters and other unlisted data. The uniform clause is the correct target; a constant fitted after seeing the errors is not an adequate reading.

The new Section 4 dependence clauses correctly put \(C\) before dimensions, the space, the modulus and trial families. Their conjunction still contains the false endpoint inequality in its printed form. That does not separately refute dimension independence of the valid inequalities. The dimension-free proof source provides the matrix-isometry route; this review checks the declared dependence and source structure, not the entire proof.

## R6. Ledger maintenance and precise follow-ups

These changes concern the audit record:

- **Row 2:** replace “Nothing: the filtration is arbitrary.” The driver predicates require adaptedness, hence include the sigma-algebra generated by its past grid values. Independent simulated paths are an intended-use description; their existence is not a separate axiom of the encoding.
- **Row 12:** explicitly call sectionwise measurability a weakening of the joint preamble. The restriction to the intended time/law domain is not the main difference.
- **Row 31:** remove the obsolete “no Lean definition” statement for (1.1) and (1.2); link [Equation.lean](../../MVFBSDEContinuous/Equation.lean) and [IntroEstimator.lean](../../MVFBSDE/IntroEstimator.lean). Distinguish definitions from general existence/uniqueness.
- **Row 37:** a fresh threshold is a deliberate underclaim. A shared threshold can be obtained by taking a maximum; record that link if exact coverage of the reference to Proposition 2.1 is wanted.
- **Row 39:** change the cited auxiliary identity from **(3.3) to (3.7)**. The missing expectation diagnosis applies to (3.7).
- **Row 51:** say that general continuous existence/uniqueness is assumed, while concrete solution witnesses have been constructed. The current text incorrectly says that the formalisation constructs no solution.
- **Row 60:** reconcile the proof-status sentence with the Remark 4.1 files, as in R3.
- **Row 62:** keep visible that the encoded Euler bound has a threshold the remark does not print. If the proof is valid for every \(N\ge1\), expose that stronger statement in the inventory rather than counting the weaker clause as complete exact coverage.
- **Row 63:** the alternative-reading example should define the singular deterministic coefficient at \(T/2\), for example as zero there. This single-time convention does not change its integrals. The report does not independently certify the exact numerical lower bound printed in that row.

## Row-by-row disposition

“Agree” means that this local encoding/read-choice is reasonable under the stated global qualifications; it does not certify an entire theorem or its proof. “Qualify” means that the interpretation, logical direction or transfer obligation must remain visible. “Amend” identifies misleading or stale ledger wording. These labels are not MachineChecked verdicts.

| Row | Disposition | Independent assessment |
|---|---|---|
| 1 | Qualify | Omitting completeness/right-continuity generalises the setting. It is not an equivalence; paper-class refutations need the extra facts. |
| 2 | Amend | Driver adaptedness already imposes inclusion of its natural grid filtration. See R6. |
| 3 | Agree | Grid indices and step size match; positivity of the horizon and nonempty-grid hypotheses belong in uses. |
| 4 | Agree | Successor-minus-current is the printed increment. |
| 5 | Agree | Euclidean encodings preserve vector and Frobenius inner products; the deterministic matrix operator norm is separate. |
| 6 | Agree | Retaining terminal \(X,Y,M\) and omitting unused \(Z_N\) is appropriate; uniqueness must use the corresponding equivalence. |
| 7 | Agree | The named matrix operations implement the printed products with the stated dimensions. |
| 8 | Agree | Extended-valued Wasserstein distance and coupling definition are appropriate, with the finite-moment guards. |
| 9 | Agree | Real conversion is legitimate on \(\mathcal P_2\); it must not be used unguarded elsewhere. |
| 10 | Agree | Laws of admissible grid tuples are genuine probability laws, not the totalised nonmeasurable case. |
| 11 | Agree | Enlarging time/law domains is harmless where evaluations remain in the intended domain; continuous laws need the almost-every-time qualification. |
| 12 | Qualify | Fixed-time/fixed-law sections are less than joint measurability. See R2 and R6. |
| 13 | Amend | Keep the added-adaptedness correction, but distinguish the admissible Theorem 3.1 example from formal-class-only refutations. |
| 14 | Agree | Full rank and the asymmetric dimension conditions are read consistently. |
| 15 | Agree | The expectation inequalities are deterministic; componentwise \(L^2\) representatives preserve laws and integrals. |
| 16 | Agree | Totalised signed integrals require the recorded integrability justification in applications; the full hypothesis package supplies it. |
| 17 | Agree | The common exceptional set and Lipschitz quantifiers match the displayed order. |
| 18 | Qualify | Pointwise origin moments are a substantive interpretation of the undefined \(\mathcal M^2\) convention. See R3. |
| 19 | Agree | Explicit parameters correctly expose the constants later results use. |
| 20 | Agree | Measurable representatives with an \(L^2\) predicate are suitable for evaluating coefficients and laws. |
| 21 | Qualify | The terminal grid value requires separate control under the time-integrated convention. |
| 22 | Qualify | Grid martingales are a natural discrete reading; preserve the existence/uniqueness polarity warning. |
| 23 | Agree | The zero martingale and almost-sure tuple equality are correctly represented on the finite grid. |
| 24 | Agree | Conditional covariance is faithful on the grid; uniformity in drivers is dealt with separately in row 38. |
| 25 | Agree | The recurrence signs and boundary conditions match; finite-index almost-sure equalities can share a null set. |
| 26 | Agree | Membership plus the equations is the appropriate solution predicate. |
| 27 | Agree | The continuation parameter, sources and initial values are represented with their constraints in theorem hypotheses. |
| 28 | Agree | The cumulative residuals include terminal successors; extended nonnegative values are an explicit convention. |
| 29 | Agree | The discrete error includes the terminal \(X,Y,M\) values and the correct time weight for \(Z\). |
| 30 | Agree | The auxiliary recursion matches the display; membership is properly a separate assertion. |
| 31 | Amend | Definitions now exist for (1.1) and (1.2). The inventory/coverage explanation is stale. |
| 32 | Agree | The general-grid estimator depends only on the grid data; ignoring \(\omega\) embeds deterministic coefficients. |
| 33 | Agree | The continuous-linear-map norm is the Euclidean spectral norm, not the Frobenius norm. |
| 34 | Agree | The nonnegative expectation grouping follows Lemma A.2; its constant order is handled by row 40. |
| 35 | Qualify | Measurability is a defensible contextual reading of “generator”; its absence from a local sentence is not by itself a nonmeasurable counterexample to the paper. |
| 36 | Qualify | The dimension-two refutation is specific to coordinatewise Bernoulli increments. Keep the scalar/PRP distinctions. |
| 37 | Qualify | A new threshold underclaims the referenced common threshold; add the maximum-threshold connection if needed. |
| 38 | Qualify | Uniformity over drivers strengthens the encoding. Counterexamples must respect all data fixed before the threshold. |
| 39 | Amend | The auxiliary identity is (3.7), not (3.3). The expectation correction otherwise makes sense. |
| 40 | Agree | The dependence sentence requires a uniform \(C\), including uniformity in the epsilon parameters. |
| 41 | Agree | The equivalence summarises both theorems and inherits the large-\(N\) threshold. |
| 42 | Agree | The source explicitly bundles the additional admissibility facts for the finite-coin example; this review did not rebuild them. |
| 43 | Qualify | Dropping completeness generalises this setting parameter, subject to the separate solution/filtration translations. |
| 44 | Qualify | The Brownian interface is suitable; the all-time library process versus finite-horizon paper domain is an additional representation choice. |
| 45 | Qualify | Usual augmentation is defensible. Do not make completion-only the uniquely possible reading. |
| 46 | Agree | The grid-driving-martingale bridge uses the same filtration as the continuous equation, as required. |
| 47 | Qualify | Integrated \(L^2\), joint measurability and adaptation form a reasonable continuous-time convention, not the same predicate as row 18. |
| 48 | Qualify | Progressive integrands are appropriate; equivalence to the paper's abbreviated process convention requires a representative argument. |
| 49 | Agree | Zero extension supplies the library's larger time domain without extra integrability on the paper's horizon. |
| 50 | Amend | Keep pointwise-in-time a.s. equations, but replace the claim suggesting continuous all-time versions are unavailable or inherently ill-defined. |
| 51 | Amend | General existence is not formalised; concrete witnesses do exist. Distinguish those statements. |
| 52 | Agree | Nondecreasing extended-valued modulus, continuity and value zero at the origin match the intended time regularity. |
| 53 | Agree | The endpoint exclusion is exactly what is printed, including the last closed cell. R1 verifies its consequence directly. |
| 54 | Agree | The grid error includes \(N\); conditional time averages require the integrability supplied by the solution predicate. |
| 55 | Agree | The regularity expression and its averaging filtration match the chosen setting. |
| 56 | Agree | Reusing the discrete zero-martingale space is consistent; it does not impose the Euler recursion on every approximation. |
| 57 | Agree | The recursion determines terminal \(X,Y\), even though the displayed output indexing abbreviates them. |
| 58 | Agree | Every-trial bounds do not require attainment of a minimiser; per-function linear growth is the stated notion. |
| 59 | Qualify | The alternative augmentation correspondence remains a formal task if that reading is chosen; conditional expectations also need transfer. |
| 60 | Amend | Bare integrated \(L^2\) does not give pointwise moments, but the status must now account for the actual regularity proof. |
| 61 | Agree | Completion is needed for an admissible counterexample; the stated comap construction addresses completeness, not every remaining correspondence. |
| 62 | Qualify | Decoupling and family readings are reasonable; the Euler threshold weakens the printed claim, and uniformity in families belongs in row 64. |
| 63 | Qualify | Reading (H.2) as standing is supported by Section 4's introduction. The alternative example needs a value assigned at its singular time. |
| 64 | Agree | The constant order records the explicit dependence claim. Keep false endpoint efficiency separate from the valid dimension-free estimates. |

## Recommended disposition

Use R1 as the principal concrete question if contacting the paper's authors: cite equation (4.1), the estimator-by-\(\mathrm{ERR}\) inequality (4.5), and the published numbering Theorem 4.3. Include the full hypothesis check and the terminal-condition-preserving construction. Ask whether a terminal term or an additional restriction on approximations was intended.

Treat adaptedness as a separate clarification of the stated stochastic setting. Keep the Bernoulli interpretation conditional. Do not send a count of “refuted claims” as though each status were an independent defect in the paper.

Before describing the formalisation as a complete faithful treatment, reconcile the ledger qualifications above, retain the pending continuous-solution/filtration correspondences, and review the remaining printed argument obligations. A successful alternative proof of a proposition does not by itself settle Lemma A.3 or validate the printed proof route.
