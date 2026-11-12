## Flag statements that evaluate a process at a point where it is defined only almost everywhere
kind: enhancement
what: A statement used an a.e.-defined object (a control process, determined only dt x dP-a.e.) at fixed grid times; the encoding silently substituted a different quantity (a conditional time average), changing the claim by a term of the order of the claimed remainder. Nothing in the tool pointed at the substitution.
why: Evaluating an a.e.-class at a point is a classic source of encodings that are vacuous, false or silently altered; a reviewer has to spot it by hand.
done when: The check lists, per statement, the places where a process given as an a.e.-class (or a hypothesis "for a.e. t") is evaluated at a point, and asks the author to record which version is used.
example: Paper: "Z_t = c * f(t), and E|Z_{t_i} - Zh_i|^2 = ..."; Lean statement quantifies over every solution Z and writes `Z (t i)`; the tool flags `Z (t i)` as a pointwise value of an a.e.-determined process.
context (private, will not be published): lq_true_error in Section 5.

## Support numerical sanity checks of asymptotic claims as a recorded workflow
kind: enhancement
what: To decide whether a printed rate O(N^-2) holds, I computed the two sides exactly (Gaussian second moments on a fine grid) for N = 4..128 and fitted the remainder; a second agent did the same independently. These scripts live outside the audit and are not linked to the claim.
why: For rate claims, a cheap numerical check decides the direction of the proof effort (prove vs refute) before weeks of Lean work; it should be attached to the claim as evidence, clearly marked as not a proof.
done when: A claim can carry a registered "numerical evidence" artefact (script, parameters, output digest), shown in the report as evidence and never counted as established.
example: Claim "S(N) = R(N) + O(N^-2)"; artefact `check.py` prints N*(S-R) ~ -28 constant; report shows "numerical evidence against (not a proof)".
context (private, will not be published): (5.5) of Section 5.1.

## Distinguish "C before the family" from "C after the family" in remainder claims
kind: enhancement
what: An O(N^-k) claim about a family of approximations admits readings with the constant chosen before or after the family; for growing families the two differ, and a correction may need a relative remainder (C (N^-1 sqrt(rhs) + N^-2)). I had to work out the quantifier order by hand.
why: Constant-dependence is a frequent silent choice in asymptotic statements and decides whether a counterexample exists.
done when: For each O(.) clause the check reports which quantified objects the constant may depend on, and warns when a family indexed by N is quantified after the constant or vice versa without a recorded reading.
example: `∀ fam, ∃ C, ∀ N, |a fam N| ≤ C / N^2` versus `∃ C, ∀ fam, ∀ N, ...`; tool prints "constant depends on: fam".
context (private, will not be published): lq_true_error vs lq_true_error_relative.
