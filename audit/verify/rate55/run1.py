import numpy as np, math, sys
from sim import *
rng=np.random.default_rng(1)
paper=Model(1,1,10/3,0.7,2,2,0.3)
lean=Model(1,1,1,0.7,4,3,2)
print("lean eta range",lean.eta.min(),lean.eta.max(),"p(1)",lean.p[-1],"q0",lean.q[0])
print("paper eta",paper.eta[0],paper.eta[-1],"p1",paper.p[-1])
mode=sys.argv[1]
for mod,name in [(paper,"paper")]:
  for j in range(2,int(sys.argv[2])):
    N=int(round(2*math.sqrt(2)**(j-1)))
    if mode=="57":
        K=max(math.ceil(math.sqrt(2)**(j-1)-1e-12),3); l=int(sys.argv[3]); Lam=int(round(2*math.sqrt(2)**(l*(j-1)))); P=int(sys.argv[4])
    else:
        K=3; Lam=int(sys.argv[3]); P=int(sys.argv[4])
    if 2**16 % N: 
        # need N | nf
        pass
    nf=2**10*N
    mod.nf_save=None
    m2=Model(mod.x0,mod.T,mod.ca,mod.sig,mod.cx,mod.h,mod.cg,nf=nf)
    a,b,bins=hybrid(m2,N,K,Lam,P,rng)
    D,se,A,B=evaluate(m2,N,a,b,bins,200000,rng,batches=10)
    print(name,"j",j,"N",N,"K",K,"Lam",Lam,"P",P,"D=%.3e se=%.1e N*D=%.3f N^2*D=%.3f maxA=%.4f argA=%d argB=%d"%(D,se,N*D,N*N*D,A.max(),A.argmax(),B.argmax()),flush=True)
