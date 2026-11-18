Instantiation recovering the printed (corrected, adapted) Proposition 2.1: given the paper's
setting (filtration F, a fixed driving martingale W for the grid pi_N) and generator, take the
Lean's N_0 and C for that space, filtration and generator. For N >= N_0, the grid values of the
paper's W form an `IsDrivingMartingale` (a martingale on [0,T] is one on the grid, with the
same conditional covariance), and every member of the paper's S_N gives a `Tuple` in `InSN`
(adapted square-integrable grid values, M_0 = 0, M and M W^* martingales at grid times); the
paper's M^2 data give admissible sources. The Lean's conclusion is then the printed estimate with
the drift term read as lambda_0 (b - b-bar) + phi - phi-bar. Extras: uniformity in W, grid-only
martingale conditions, arbitrary filtration.
