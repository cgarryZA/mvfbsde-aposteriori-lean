import numpy as np, math
from sim import Model
m=Model(1,1,1,0.7,4,3,2,nf=2**14)
for N in [8,16,32,64,128,256,512]:
    tau=1/N; ti=np.arange(N+1)*tau; xi=m.at(m.xi,ti); p=m.at(m.p,ti)
    e=1.0
    for i in range(N): e=e-tau*(2*e+xi[i])
    nu_lim=0.49*((1-math.exp(-4))/4+math.exp(-2))
    # ouVar: Euler OU V_N - sigma W_1 var
    a=1-2*tau; # V_N=sum sigma a^{N-1-i} dW_i ; minus sigma sum dW_i
    nuN=0.49*sum((a**(N-1-i)-1)**2 for i in range(N))*tau
    print(N, "p1-pE=",p[-1]-e,"N*(p1-pE)=",N*(p[-1]-e),"N*(nuN-nulim)",N*(nuN-nu_lim), "pE",e)
