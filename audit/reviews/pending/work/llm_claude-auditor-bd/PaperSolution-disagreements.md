No author review is recorded for this unit. Against audit/READINGS.md (rows 11, 47-50), read
after the verdict:
- Agreement: M^2 read as adapted + jointly measurable + E int |U|^2 dt finite (row 47); equations
  for each t, a.s. (row 50); sigma_mem is an addition not given by the printed (H.1) (row 48).
- Disagreement (row 11): READINGS says values of the generator at laws outside P_2 "enter
  nothing". In `PaperSolution` they can: `sigma_mem` (InM2.adapted at every t, InM2.measurable for
  the uncompleted product) evaluates sigma at Law(Theta_t) for every t, and with M^2 read as
  dt x dP integrability that law can have infinite second moment on a null set of times. A paper
  solution whose Z has E|Z_t|^2 = infinity at some t, with junk sigma there not adapted, is
  excluded. Every such solution has an admitted representative (Z := 0 on that null set), so the
  effect is on representatives; READINGS should say so, or the definition should evaluate laws
  only where they are in P_2 or ask sigma_mem up to dt-null times.
- Not checked here: the library's step integrands (`SimplePredictable`), on which the
  non-vacuity of `IsItoIntegralAt` rests; its source was not shown by the review.
