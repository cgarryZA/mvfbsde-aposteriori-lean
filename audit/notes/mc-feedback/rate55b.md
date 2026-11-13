## Record which objects a refutation fixes and which it lets vary with a parameter
kind: enhancement
what: A refutation of a statement of the form "for every input there is C with, for all n, |a_n - b_n| <= C/n^2" may use an input that changes with n (it is allowed by the quantifiers) or one fixed for all n. Nothing in the audit records which, so a reviewer has to read the Lean to find out, and a second refutation on a fixed input looks like a duplicate.
why: Readers weigh a counterexample that exploits a parameter-dependent input differently from one on a fixed input, even when both refute the statement as encoded; a reviewer deciding on a refute mark needs to see this at a glance.
done when: A clause can list several refutation theorems, each with a short structured note (e.g. "witness fixed in n" / "witness depends on n"), shown beside the clause in the reader and in `check`.
example: Claim "Rate: for every sequence x there is C with |f_n(x) - g_n(x)| <= C/n^2"; refutation A uses x_n = n^4, refutation B uses x = 5 for every n; the reader should show both and mark B as "fixed witness".
context (private, will not be published): second refutation of the (5.5) rate with y = -5 beside the existing one with y = -N^4.

## Numerical evidence scripts as first-class audit artefacts
kind: enhancement
what: The sharp constants of a Lean refutation (here the leading 1/N coefficients) were first found and then cross-checked with an ad hoc numerical script; the tool has no place to attach such a script to a claim, run it, and compare its printed constants with those a Lean proof states.
why: A numerical check of a quantitative claim is a check of the statement by other means; recording it next to the clause, with its output, lets a reviewer see whether the Lean bounds are sharp or crude and reproduce the evidence.
done when: A clause can name an evidence script; `check` runs it (or reads its stored output) and shows it as "numerical evidence", never as an established status.
example: Claim "e_n = O(n^-2)"; script `evidence/rate.py` prints `n*e_n -> 0.47`; the reader shows this beside the Lean theorem proving `e_n >= 0.04/n`.
context (private, will not be published): sec5-rate-check.py and the hand comparison of 0.047 (proved) vs 0.468 (numerical) for N d_N.
