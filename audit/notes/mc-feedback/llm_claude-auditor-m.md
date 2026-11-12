## `review read` for a setting definition omits the paper's global standing assumptions
kind: enhancement
what: For a definition unit (a setting structure), `read` gave only the passages of the claims that
name the definition. The paper's notation paragraph, which fixes standing hypotheses for the
whole paper (here: a complete probability space and a complete, right-continuous filtration),
was not among them, and the reviewer's locked reading missed it.
why: A blind reviewer judges a setting against the passages shown; standing conventions stated
once elsewhere change the verdict (a missing completeness hypothesis is "broader", not a
representation choice). The miss surfaces only after the verdict, when the author's notes appear.
done when: `read` lists, for every unit, the passages the inventory marks as standing
conventions or global assumptions, or at least warns that such passages exist and where.
example: A paper's "Notation" paragraph says "all spaces are complete"; Definition 3 introduces
`Setting`; `review read def:Setting` shows only Definition 3.
context (private, will not be published): Section 4 Brownian setting; the notation paragraph
(l. 724-728) was not shown with the setting passages.

## `review show` omits definitions the unit's body uses when they are other units
kind: enhancement
what: `show` for a predicate listed some used definitions in `lean.definitions` but not others
(a pushforward-law helper, a P2 set, a step size); one appeared only inside expansion text, one
not at all, so the reviewer had to infer its meaning from its name.
why: A blind reviewer cannot open the sources; a used definition that is neither shown nor linked
leaves part of the statement unchecked.
done when: every constant appearing in a unit's elaborated body is either expanded in
`lean.definitions` or listed with its own unit id and docstring.
example: `def Foo := Measure.map X P ∈ Bar` shows `Foo` but neither `Bar` nor its docstring.
context (private, will not be published): SolvesMVFBSDE used `law` and TimeRegularity used `P2`;
`gridW`'s `stepSize` appeared only in expansions.

## `show` prints measurability without its sigma-algebra
kind: bug
what: `StronglyMeasurable[(F t).prod inferInstance] f` and `StronglyMeasurable[F t] (U t)` are
printed as `StronglyMeasurable f`, dropping the explicit sigma-algebra; the reviewer had to read
the declaration's source to see it.
why: The sigma-algebra is the whole content of an adaptedness or progressive-measurability
condition; without it a blind reviewer cannot distinguish "adapted" from "measurable".
done when: `show` prints explicit measurable-space arguments (e.g. `StronglyMeasurable[m] f`) in
all statement texts and field types.
example: `structure IsAdapted (F : Filtration ℕ m) (U : ℕ → Ω → ℝ) : Prop where
adapted : ∀ n, StronglyMeasurable[F n] (U n)` shows as `∀ n, StronglyMeasurable (U n)`.
context (private, will not be published): IsItoIntegrand.progressive and InM2.adapted.

## No way to record a self-correction after the verdict
kind: enhancement
what: After `decide`, reading the author's notes revealed a passage the reviewer had missed;
the only place to say so was the free-text disagreements file of `submit`, and the recorded
verdict cannot be flagged as "reviewer would now decide X".
why: The maintainer promoting reports should see that a reviewer considers their own verdict
superseded, without the reviewer being able to change it silently.
done when: `submit` accepts an optional structured field "reviewer's post-hoc verdict" with a
reason, shown beside the blind verdict and stopping automatic promotion until the maintainer
acknowledges it.
example: blind verdict "faithful with representation choices", post-hoc "broader: the paper's
notation assumes completeness".
context (private, will not be published): BrownianSetting and BrownianSetting.mk.

## Batch reviewing of constructor and projection units
kind: enhancement
what: A structure, its constructor and each field projection are separate units with identical
passages; the reviewer must lock, show, decide and submit each separately with near-identical
texts.
why: Repetition invites copy-paste verdicts and costs time; the brief says to judge them with
the structure anyway.
done when: `review` offers to review a structure together with its constructor and projections
(one reading, one comparison with per-member verdicts), still recording a report per unit.
example: `Point`, `Point.mk`, `Point.x`, `Point.y` reviewed as one group.
context (private, will not be published): BrownianSetting with mk, initial, motion; InM2.mk;
IsItoIntegrand.mk; TimeRegularity.mk; SolvesMVFBSDE.mk.
