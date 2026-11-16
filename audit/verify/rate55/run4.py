import numpy as np, math, sys
from sim import *
rng=np.random.default_rng(7)
x0,T,ca,sig,cx,h,cg=1,1,10/3,0.7,2,2,0.3
K=int(sys.argv[1]);Lam=int(sys.argv[2]);P=int(sys.argv[3])
for N in [4,8,16,32,64,128]:
    m2=Model(x0,T,ca,sig,cx,h,cg,nf=2**9*N)
    a,b,bins=hybrid(m2,N,K,Lam,P,rng)
    D,se,A,B=evaluate(m2,N,a,b,bins,200000,rng,batches=10)
    print("K",K,"N",N,"Lam",Lam,"P",P,"D=%.3e se=%.1e N*D=%.3f N^2*D=%.3f"%(D,se,N*D,N*N*D),flush=True)
