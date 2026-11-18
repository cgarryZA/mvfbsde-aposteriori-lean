# Reading: Proposition 2.1 (arXiv v3, l.1203; journal Proposition 2.4)

This is my interpretation.

Hypotheses: (b,sigma,f,g) satisfies (H.1) (all three items, with constants G, alpha, beta1,
beta2, L). beta1, beta2, G are those of (H.1)(1) and enter the scheme (2.3).

Quantifiers (printed order): there exist N_0 in N and C > 0 such that for all N >= N_0, all
lambda_0 in [0,1], all (X,Y,Z,M) in S_N solving (2.3) on pi_N with lambda = lambda_0, generator
(b,sigma,f,g) and SOME (phi,psi,gamma) in M^2, eta in L^2(F_T;R^m), xi_0 in L^2(F_0;R^n), and
all (Xb,Yb,Zb,Mb) in S_N solving (2.3) with lambda = lambda_0, ANOTHER generator
(bb,sigmab,fb,gb) (measurable maps of the same types) satisfying only (H.1)(3), and some
(phib,psib,gammab) in M^2, etab in L^2(F_T;R^m), xib_0 in L^2(F_0;R^m) [printed R^m: a typo, X_0
= xib_0 is R^n-valued; only R^n type-checks when m != n], the estimate holds.
N_0, C may depend on the data fixed before the statement: T, n, m, d, the generator
(b,sigma,f,g) and its constants; on the weakest reading also on the driving martingale W (one W,
or the family W^(N) fixed in the setting; see common setting). They do NOT depend on N,
lambda_0, the two tuples, the second generator, phi..., eta..., xi_0.... (The proof says only on
the constants of (H.1): uniform in W, a stronger reading.)

Conclusion:
 max_{i in 0..N} (E|X_i - Xb_i|^2 + E|Y_i - Yb_i|^2) + sum_{i<N} E|Z_i - Zb_i|^2 tau_N
   + E|M_N - Mb_N|^2
 <= C { E|xi_0 - xib_0|^2
        + E| lambda_0 (g(Xb_N, Law Xb_N) - gb(Xb_N, Law Xb_N)) + eta - etab |^2
        + sum_{i<N} ( E| lambda_0 (f - fb)(t_i, Thb_i, Law Thb_i) + gamma_i - gammab_i |^2 tau_N
                    + [DRIFT TERM] tau_N
                    + E| lambda_0 (sigma - sigmab)(t_i, Thb_i, Law Thb_i) + psi_i - psib_i |^2 tau_N ) },
 Thb_i = (Xb_i, Yb_i, Zb_i). Note all coefficient differences are evaluated along the SECOND
(barred) solution, and the drift/vol/driver differences at the left grid point t_i.

DRIFT TERM, the two printings:
 - arXiv v3 prints E| lambda_0 ( b(..) - bb(..) + phi_i - phib_i |^2 with the parenthesis opened
   after lambda_0 never closed. Readings: (A) lambda_0 (b - bb) + phi_i - phib_i (closing after
   bb, parallel to the f, sigma and g terms; supported by the proof of Proposition 2.4, which
   applies Prop 2.1 with bb = b and writes |phihat - phitilde|^2 with no lambda_0 factor);
   (B) lambda_0 (b - bb + phi_i - phib_i) (closing at the end of the absolute value). Both are
   readings of the arXiv text; (A) is what the authors mean, and the one a refutation must
   address to avoid a straw man; (B) is false already at lambda_0 = 0 (phi differing, all else
   equal; existence by Lemma 2.3), i.e. a typographical artefact.
 - The journal (checked in the PDF, p.8) prints E| lambda_0 ( b - bb + phi_i - phib_i ) |^2 :
   the parenthesis closes after phib_i, i.e. reading (B) explicitly. A "journal" clause should
   state (B); as printed it is false for the reason above (only lambda_0 multiplies phi).

Solution space: S_N read on the whole interval [0,T]: step processes on pi_N (constant on
[t_i,t_{i+1}), arbitrary value at T), F-adapted at every t, square integrable; M_0=0, M an
F-martingale on [0,T] (all s<=t), (M_t W_t^*) an F-martingale on [0,T].
Adaptedness of the coefficients: not printed; the owner's convention adds it to (H.1). A
version without it states the printed text; with it, the convention.

Edge cases: E of a non-integrable quantity cannot occur on the paper's side (all inputs are L^2
and coefficients are Lipschitz with L^2 values at 0 -- but the SECOND generator satisfies only
(H.1)(3), no Lipschitz bound, so (bb - b)(t_i,Thb_i,..) need not be square-integrable: then the
right side is +infinity in the paper and the bound is trivial. A Lean statement that replaces a
non-integrable expectation by 0 would be stronger than the paper there).
Also note (H.1)(3) for the barred generator asks only membership at argument (0, delta_0).
