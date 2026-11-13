## `review show` drops type ascriptions on numeric literals in exponents
kind: bug
what: The pretty-printed statement shows `r ^ (1 / 2)` for a source term `r ^ (1 / 2 : ℝ)`. The exact segments carry no type or `ref` for the literal, so a reviewer cannot tell a real power from a natural-number power. A natural-number power would be `r ^ 0 = 1`.
why: This is a classic way for a statement to say something different from what it seems to say. The reviewer has to leave the protocol and read the source to settle it.
done when: `show` prints the elaborated type of a numeric literal whenever the default would differ (`(1 / 2 : ℝ)`), or flags `HPow` with a non-ℕ exponent explicitly.
example: `theorem Toy.root_bound : ∀ x : ℝ≥0∞, x ^ (1/2 : ℝ) ≤ x + 1` shown as `x ^ (1 / 2) ≤ x + 1`.
context (private, will not be published): a corrected remainder clause with a square root of an ENNReal quantity.

## No verdict for a correction clause that corrects exactly what is false
kind: enhancement
what: For a clause that `corrects` a refuted printed clause, the verdict table has no option for "this corrects only the false part". Matches with full or partial coverage, and the Problem coverage `changed`, both fit badly.
why: When a reviewer judges a correction, the question is whether it changes only the false element and adds nothing else. Recording that as "faithful" with partial coverage loses the information.
done when: `decide` on a clause with `corrects` offers a verdict such as "faithful correction" or "correction adds more than needed", or the docs say which existing verdict and coverage to use.
example: The printed claim "f(n) = g(n) + O(1/n^2)" is refuted and the correction states "|f(n) - g(n)| <= C(n^{-1} g(n)^{1/2} + n^{-2})".
context (private, will not be published): reviewing a corrected rate clause.

## The straw-man check of a refutation needs its witness instance shown at step 2
kind: enhancement
what: `show` names the refutation theorem but not the instance it uses (parameters, family). To check that the refutation stays inside the paper's setting, I had to open the proof source.
why: The validity of a refutation (verdict "refutation not valid") depends on the instantiation, and the reviewer should see it without reading proof files.
done when: `show` lists the arguments with which the refutation instantiates the refuted proposition (the terms applied to `h` in `¬ P`), or the refutation records a witness summary that `show` prints.
example: `theorem Toy.not_bound : ¬ Toy.Spec.bound := fun h => ... h 1 2 (fun _ => 0) ...` shown with "instance: a = 1, b = 2, f = 0".
context (private, will not be published): checking a family-based refutation of an O(N^{-2}) remainder.

## A restart left no in-tool note of what had been done
kind: docs
what: After the container restarted mid-review, `review status --json` showed each draft at step "compare". It did not say whether `show` had been run or whether a comparison file had been drafted.
why: A batch reviewer that resumes has to know whether step 2 has been seen, so that it neither re-runs `show` needlessly nor misreports exposure.
done when: `status --json` gives, for each draft, the timestamps of its lock and show, and the docs describe resuming after an interruption.
example: The status entry `{"unit": "spec:Toy.Spec.bound", "step": "compare", "locked_at": "...", "shown_at": "..."}`.
context (private, will not be published): resuming four units after a restart.
