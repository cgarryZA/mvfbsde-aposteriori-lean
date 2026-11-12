## Show the elaborated type of numeric literals in `review show` statement text
kind: enhancement
what: The statement text printed `|t - s| ^ (1 / 2)` with no type for the exponent; to tell real
  1/2 from natural-number 1/2 (= 0) I had to dig through the JSON term tree (`op: div`, `in:
  real`). A natural-number `1 / 2` would silently turn a Hölder condition into a boundedness
  condition.
why: Integer division and `Nat`/`Real` literal confusion is a classic way a formal statement
  silently changes meaning; a reviewer reading the text cannot see it.
done when: `review show` (text and the comparison page) marks numeric literals and operators
  whose type differs from the surrounding default, or warns on `Nat` division/subtraction inside
  real-valued expressions.
example: `theorem foo (f : ℝ → ℝ) (h : ∀ x y, |f x - f y| ≤ |x - y| ^ (1 / 2)) : ...` shows the
  same text whether `1 / 2 : ℕ` or `: ℝ`.
context (private, will not be published): Hölder condition of decoupling fields in a remark.

## Show σ-algebra arguments of StronglyMeasurable[m] / Measurable[m] in `review show`
kind: bug
what: `review show` prints `StronglyMeasurable (U t)` for `StronglyMeasurable[𝓕 t] (U t)`, so
  adaptedness conditions look like plain measurability. I had to read the source of eight
  declarations to see which σ-algebra each used.
why: For stochastic statements the sub-σ-algebra is the content (adapted vs merely measurable);
  hiding it makes a blind reviewer either miss a defect or leave the protocol to check.
done when: the statement and definition text print the explicit σ-algebra argument whenever it
  is not the ambient instance.
example: `structure IsAdapted (F : Filtration ℝ m) (X : ℝ → Ω → ℝ) : Prop where
  adapted : ∀ t, StronglyMeasurable[F t] (X t)` shows as `StronglyMeasurable (X t)`.
context (private, will not be published): definitions of grid adaptedness, M², Itô integrands.

## One passage serving several units: say which part each unit covers
kind: enhancement
what: Two units of one remark both received the whole remark as their passage (same text,
  different digests), with no indication of which display or sentence each unit states. I had to
  guess the split before locking and say so in the reading.
why: A blind reviewer cannot check scope without knowing which sentence the unit claims; a
  wrong guess wastes a review or produces a "mismatched" that is only a scope mix-up.
done when: `review read` gives, for a prose claim cut from a longer passage, the claimed
  sentence(s) or display highlighted (or the clause text of the inventory), beside the context.
example: Remark 9.9 has displays (a) and (b); units `spec:Foo.rmk_a` and `spec:Foo.rmk_b` both
  show the full remark.
context (private, will not be published): two displays of one remark and two sentences of
  another.

## Digest shown at `read` differs from the digest shown at `author` for the same claim
kind: bug
what: For one claim, `review read` gave passage sha256 `0905…` while `review author` listed
  `source_sha256` `1c9e…` for the same claim id; the docs do not say these are different
  digests (passage text vs inventory pin?).
why: Reviewers and maintainers use digests to confirm they read the same text the marker pins;
  unexplained differences look like staleness.
done when: both commands label which text each digest covers, or show the same one.
example: claim `T:rmk-x`: read → `sha256: aaaa…`; author → `source_sha256: {"T:rmk-x": "bbbb…"}`.
context (private, will not be published): a Section 4 remark unit.

## Let a reviewer record "verdict depends on a reading of the standing assumptions"
kind: enhancement
what: Two of my verdicts depend on whether an assumption introduced earlier in a section is in
  force for a later remark. The verdict field takes one value; I wrote the alternative in prose.
why: The maintainer needs to see, structurally, which verdicts flip under which reading, and to
  settle the reading once for all units that depend on it.
done when: `review decide` accepts a conditional verdict (verdict under reading A, verdict under
  reading B, with the reading named), and the queue groups units by the reading they depend on.
example: "faithful if Assumption 2 is standing after §4.1; narrower otherwise".
context (private, will not be published): (H.2) standing or not in a remark.

## Checks I made by hand that could be workflows
kind: enhancement
what: (1) built a counterexample to test whether a printed claim is true without an assumption
  that is ambiguous in scope; (2) checked that all hypotheses are jointly satisfiable (vacuity);
  (3) checked that ENNReal-valued sups/infima avoid junk values (empty infimum = ⊤ on both sides).
why: Each is routine and repeatable; recording them in the tool would make reviews comparable.
done when: the review page offers a checklist item per check with a place to attach the
  argument, and the report lists them.
example: "empty trial set: both sides ⊤ — checked".
context (private, will not be published): Section 4 remarks and corollary.
