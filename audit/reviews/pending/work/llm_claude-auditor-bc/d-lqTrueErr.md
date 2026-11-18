1. Z_{t_i} := σ η(t_i): the paper states Z_t = σ η_t (from Itô's formula on the decoupling field) and
   the grid value of Z needs a version anyway; the paper's grid value is this continuous version.
   Harmless where the claim's (X, Y, Z) is the solution.
2. X, Y as arguments: the claim must supply the solution; checked there.
3. ENNReal lintegral of ‖·‖ₑ²: equals the real expectation for square-integrable differences, which
   is the paper's setting; no Lean totalisation of a Bochner integral here.
4. xmin, xmax, K as arguments (the claim instantiates 0, 2, rule57K j).
