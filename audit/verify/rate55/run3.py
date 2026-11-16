import numpy as np, math, sys
from sim import *
rng=np.random.default_rng(int(sys.argv[5]) if len(sys.argv)>5 else 2)
x0,T,ca,sig,cx,h,cg=[float(v) for v in sys.argv[6].split(",")]
l=int(sys.argv[1]); P=int(sys.argv[2]); js=range(int(sys.argv[3]),int(sys.argv[4]))
for j in js:
    N=int(round(2*math.sqrt(2)**(j-1)))
    K=max(math.ceil(math.sqrt(2)**(j-1)-1e-12),3); Lam=int(round(2*math.sqrt(2)**(l*(j-1))))
    m2=Model(x0,T,ca,sig,cx,h,cg,nf=2**9*N)
    a,b,bins=hybrid(m2,N,K,Lam,P,rng)
    D,se,A,B=evaluate(m2,N,a,b,bins,200000,rng,batches=10)
    print("l",l,"j",j,"N",N,"K",K,"Lam",Lam,"P",P,"D=%.3e se=%.1e N^2*D=%.3f maxA=%.4f"%(D,se,N*N*D,A.max()),flush=True)
