import numpy as np, math, sys
from sim import *
sig=float(sys.argv[1]); L=-2.5; xb=15/8; pos={0:-1/8,1:15/8,2:31/8}
def design(N,pert=0.0,rng=None):
    tau=1/N
    X=np.zeros((N+1,3)); X[0]=1
    for i in range(1,N):
        X[i,1]=pos[1]
        X[i,0]=pos[0] if i%2==1 else pos[2]
        X[i,2]=pos[2] if i%2==1 else pos[0]
    alpha=(L-2*tau*xb*(1-3*tau))/(2*(1+3*tau))
    X[N]=alpha-tau*X[N-1]
    dW=(X[1:]-X[:-1]+tau/3)/sig
    if pert: dW=dW+rng.uniform(-pert,pert,dW.shape)
    return dW
def run_given(mod,N,dW,K=3):
    tau=1/N; ca,s,cx,h,cg,x0=mod.ca,mod.sig,mod.cx,mod.h,mod.cg,mod.x0
    xmin,xmax=0.,2.
    def bins(x):
        j=np.empty(x.shape,int); j[x<xmin]=0; j[x>=xmax]=2; j[(x>=xmin)&(x<xmax)]=1; return j
    Lam=dW.shape[1]
    X=np.empty((N+1,Lam));X[0]=x0
    for i in range(N): X[i+1]=X[i]-tau/3+s*dW[i]
    an=np.zeros((N,K));bn=np.zeros((N,K)); ynext=cg*X[N]
    for i in range(N-1,-1,-1):
        b=bins(X[i]);cnt=np.bincount(b,minlength=K)
        ty=ynext+tau*(cx*X[i]+h/ca*ynext.mean()); tz=dW[i]/tau*ynext
        sy=np.bincount(b,ty,minlength=K); sz=np.bincount(b,tz,minlength=K); nz=cnt>0
        an[i,nz]=sy[nz]/cnt[nz]; bn[i,nz]=sz[nz]/cnt[nz]
        if i>=1: assert nz.all()
        ynext=an[i][b]
    return an,bn,bins
rng=np.random.default_rng(3)
for N in [16,32,64,128,256]:
    mod=Model(1,1,1,sig,4,3,2,nf=2**8*N)
    for pert in [0, 1/(300*sig*N*N)]:
        dW=design(N,pert,rng)
        a,b,bins=run_given(mod,N,dW)
        dev=np.abs(a[1:]-L).max()*N; d0=abs(a[0,1]-L)*N
        D,se,A,B=evaluate(mod,N,a,b,bins,400000,rng,batches=10)
        print(N,pert, "maxdev*N",dev,"dev0*N",d0,"D=%.3e se=%.1e N*D=%.4f argA %d argB %d maxA %.3f"%(D,se,N*D,A.argmax(),B.argmax(),A.max()))
