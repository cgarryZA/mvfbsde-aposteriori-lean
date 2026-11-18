import sys, numpy as np, math
sys.path.insert(0,'/home/user/mvfbsde-aposteriori-lean/audit/verify/rate55')
from sim import Model, evaluate
pdf=lambda x,m,s: np.exp(-(x-m)**2/(2*s*s))/(s*math.sqrt(2*math.pi))
ca=float(sys.argv[1]); mode=sys.argv[2]
m=Model(1,1,ca,0.7,2,2,0.3,nf=2**14)
dt=1/m.nf; rate=m.eta/ca
v=np.zeros(m.nf+1)
for k in range(m.nf): v[k+1]=v[k]*math.exp(-2*rate[k]*dt)+0.49*dt
rng=np.random.default_rng(1)
for N in [8,16,32,64,128]:
    K = max(N//2,3) if mode=='57' else 3
    xmin,xmax=0.,2.
    edges=[-np.inf]+list(np.linspace(xmin,xmax,K-1))+[np.inf]
    def bins(x):
        j=np.empty(x.shape,int); j[x<xmin]=0; j[x>=xmax]=K-1
        mid=(x>=xmin)&(x<xmax); j[mid]=1+np.minimum(((x[mid]-xmin)/(xmax-xmin)*(K-2)).astype(int),K-3); return j
    alpha=np.zeros((N,K)); beta=np.zeros((N,K))
    for i in range(N):
        k=i*(m.nf//N); mu=m.p[k]; sd=math.sqrt(max(v[k],1e-30)); e=m.eta[k]; x_=m.xi[k]
        beta[i,:]=0.7*e
        for c in range(K):
            a,b=edges[c],edges[c+1]
            if sd<1e-10: alpha[i,c]=e*mu+x_; continue
            xs=np.linspace(max(a,mu-12*sd),min(b,mu+12*sd),2001)
            if xs[-1]<=xs[0]: alpha[i,c]=e*xs[0]+x_; continue
            w=pdf(xs,mu,sd); Pm=np.trapezoid(w,xs)
            alpha[i,c]= e*(np.trapezoid(w*xs,xs)/Pm if Pm>1e-300 else (a if np.isfinite(a) else b))+x_
    D,se,A,B=evaluate(m,N,alpha,beta,bins,200000,rng,batches=10)
    print(N,K,'D=%.3e se=%.1e N*D=%.4f N2*D=%.3f lhs=%.4f'%(D,se,N*D,N*N*D,A.max()),flush=True)
