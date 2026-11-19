import sys, numpy as np
from exact import LQ, run, rule57
mod = LQ(); P = int(sys.argv[1]); msub = int(sys.argv[2])
for j in [int(a) for a in sys.argv[3:]]:
    N, K = rule57(j)
    D, A, B, Dl, W = run(mod, N, K, P, msub)
    ia, ib = A.argmax(), B.argmax()
    print('j=%d N=%d K=%d D=% .4e N*D=% .5f N^2*D=% .4f argA=%d argB=%d maxB=%.6f B_N=%.6f '
          'N*Delta[argB]=% .5f N*Delta_N=% .5f' % (j, N, K, D, N*D, N*N*D, ia, ib, B.max(), B[-1],
          N*Dl[ib], N*Dl[-1]), flush=True)
    np.save('prof_j%d_P%d.npy' % (j, P), np.vstack([A, B, Dl]))
