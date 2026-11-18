# Simulations of the rate comparison (5.5) for outputs of the hybrid recursion

`sim.py` runs the hybrid Picard/regression recursion of Section 5.1 with Gaussian sample
increments, indicator bases on `[0, 2]`, minimum-norm least squares (an unsampled cell gets
weight 0) and the initial guess `1/K`, and estimates `D = lhs − rhs` of (5.5) by Monte Carlo
against the exact solution sampled on the same paths. The comparison (5.5) asserts
`|D| ≤ C/N²`.

- `run1.py 57 J l P`: the paper's model parameters with `K`, `Λ` chosen from `N` by (5.7).
- `run1.py fixed J Λ P`: the same with `K = 3` fixed.
- `run2.py` … `run4.py`, `kp.py`, `design.py`: the parameters of the Lean witnesses, and the
  sample design of `lq_true_error_output_open`.

What they show (a numerical check, not a proof):

- With (5.7) (`l = 3`, `P = 5`), `N²·D` stays bounded. A rerun of `run1.py 57 7 3 5` on
  16 November gave `N²·D` = 0.06, −0.04, −0.87, −0.43, −0.50 for `N` = 3, 4, 6, 8, 11; the
  longer runs made when the script was written (`N` up to 64, `l` = 3 and 4) stayed near −0.3.
  So for outputs that follow (5.7) the comparison appears to hold.
- With `K = 3` fixed, `N·D` tends to a nonzero limit (about −0.11 in the runs made when the
  script was written), so `N²·|D|` grows: the comparison fails for typical samples.

So the Lean refutations of (5.5) concern readings wider than the parameter rule (5.7): the
statements quantify `K_N`, `Λ_N`, `P_N` freely, and their witnesses keep `K = 3`.

`floor.py` estimates the part of the output's squared error that does not shrink with `N`
under (5.7): the fields are constant on the two unbounded outer cells while the exact field is
affine there (about 3·10⁻³ for the paper's parameters). `ideal.py` runs the comparison for an
idealised output (exact cell-wise conditional means, `K = N/2`): the error levels off at that
floor while `N²(lhs − rhs)` stays small, so the comparison appears to hold without the output
converging at rate `N⁻²`.
