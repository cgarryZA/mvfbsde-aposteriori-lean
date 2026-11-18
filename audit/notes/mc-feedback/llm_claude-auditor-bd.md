## Review show omits definitions from external dependencies
kind: enhancement
what: `review show --definitions` lists definitions of the project but not those of a non-Mathlib
dependency that a unit's definition uses (here a step-integrand type and a filtration
augmentation), so the reviewer cannot follow them down, and the brief forbids opening the
dependency's source.
why: the meaning (and non-vacuity) of a definition can hinge on such a dependency, e.g. an
integral defined as "the limit along every approximating sequence of type S" is vacuous if no
such sequence exists; the review cannot judge it without S.
done when: `review show` includes (or offers a flag to include) the statements of every
non-core definition reached, marking which package each comes from.
example: `def IsInt (h) (J) := forall G : Nat -> Step, Tendsto (approx G) h -> Tendsto (int G) J`
where `Step` lives in package `foo`; `show` should print `Step`'s fields.
context (private, will not be published): Ito integral predicate in the solution definition.

## Flag evaluations of a total function outside the paper's domain
kind: enhancement
what: no check warns when a coefficient whose hypotheses are stated only on a subset (say,
measures with finite second moment) is evaluated inside a definition at an argument not known
to lie in that subset (the law of a process at every time, when the process is only L^2 in
time).
why: junk values outside the domain then enter conditions such as "measurable at every time",
silently narrowing or widening the definition.
done when: `review show` lists, for each application of a function with a domain-restricted
hypothesis, whether the argument is proved to lie in the domain, as it already does for
totalised operations.
example: `phi : Measure E -> R` with `hyp : forall mu in P2, ...`; `def Sol := forall t, Measurable
(fun w => phi (law (U t)))` where `U` is only square integrable in `dt x dP`.
context (private, will not be published): the solution definition evaluates the diffusion at
the law of the triple at every time.
