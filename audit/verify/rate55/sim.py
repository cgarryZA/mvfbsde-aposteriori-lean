import numpy as np, sys, math

def rk4(f, y0, t0, t1, n):
    h=(t1-t0)/n; y=np.array(y0,float); ts=[t0]; ys=[y.copy()]; t=t0
    for _ in range(n):
        k1=f(t,y);k2=f(t+h/2,y+h/2*k1);k3=f(t+h/2,y+h/2*k2);k4=f(t+h,y+h*k3)
        y=y+h/6*(k1+2*k2+2*k3+k4); t+=h; ts.append(t); ys.append(y.copy())
    return np.array(ts),np.array(ys)

class Model:
    def __init__(s,x0,T,ca,sig,cx,h,cg,nf=2**16):
        s.__dict__.update(dict(x0=x0,T=T,ca=ca,sig=sig,cx=cx,h=h,cg=cg))
        # eta backward
        ts,ys=rk4(lambda t,y: -np.array([y[0]**2/ca-cx]), [cg], 0.0, T, nf)  # reversed time u=T-t
        s.tf=np.linspace(0,T,nf+1); s.eta=ys[::-1,0]
        # p,q linear BVP via shooting
        f=lambda t,y: np.array([-y[1]/ca, -cx*y[0]-h/ca*y[1]])
        _,a=rk4(f,[x0,0.0],0,T,nf); _,b=rk4(f,[0.0,1.0],0,T,nf)
        # q0 such that q(T)=cg p(T): a+q0 b
        q0=(cg*a[-1,0]-a[-1,1])/(b[-1,1]-cg*b[-1,0])
        pq=a+q0*b; s.p=pq[:,0]; s.q=pq[:,1]; s.xi=s.q-s.eta*s.p
        s.nf=nf
    def at(s,arr,t):
        return np.interp(t,s.tf,arr)
    def grid(s,N):
        # exact OU transitions on grid: U_{i+1}=phi U_i + I_i, cov(I_i,dW_i), var
        nf=s.nf; assert nf%N==0; m=nf//N; dt=s.T/nf
        rate=s.eta/s.ca
        phis=[];c1=[];c2=[]
        for i in range(N):
            r=rate[i*m:(i+1)*m+1]
            # cumulative integral from s to t_{i+1} of rate
            seg=(r[:-1]+r[1:])/2*dt
            cum=np.concatenate([np.cumsum(seg[::-1])[::-1],[0.0]])  # int_{s_k}^{t_{i+1}}
            g=np.exp(-cum)
            phis.append(g[0])
            gm=(g[:-1]+g[1:])/2
            c1.append(s.sig*np.sum(gm)*dt)        # cov(I,dW)
            c2.append(s.sig**2*np.sum(((g[:-1]**2+g[1:]**2)/2))*dt)  # var I
        return np.array(phis),np.array(c1),np.array(c2)

def hybrid(mod,N,K,Lam,P,rng,xmin=0.,xmax=2.,init=None):
    tau=mod.T/N; ca,sig,cx,h,cg,x0=mod.ca,mod.sig,mod.cx,mod.h,mod.cg,mod.x0
    def bins(x):
        j=np.empty(x.shape,int)
        j[x<xmin]=0; j[x>=xmax]=K-1
        mid=(x>=xmin)&(x<xmax)
        j[mid]=1+np.minimum(((x[mid]-xmin)/(xmax-xmin)*(K-2)).astype(int),K-3)
        return j
    alpha=np.full((N,K),1.0/K if init is None else init)
    beta=np.zeros((N,K))
    for p in range(P):
        dW=rng.standard_normal((N,Lam))*math.sqrt(tau)
        X=np.empty((N+1,Lam)); X[0]=x0
        for i in range(N):
            X[i+1]=X[i]-alpha[i][bins(X[i])]*tau/ca+sig*dW[i]
        an=np.zeros((N,K)); bn=np.zeros((N,K))
        ynext=cg*X[N]
        for i in range(N-1,-1,-1):
            b=bins(X[i]); cnt=np.bincount(b,minlength=K)
            tz=dW[i]/tau*ynext
            ty=ynext+tau*(cx*X[i]+h/ca*ynext.mean())
            sz=np.bincount(b,tz,minlength=K); sy=np.bincount(b,ty,minlength=K)
            nz=cnt>0
            an[i,nz]=sy[nz]/cnt[nz]; bn[i,nz]=sz[nz]/cnt[nz]
            ynext=an[i][b]
        alpha,beta=an,bn
    return alpha,beta,bins

def evaluate(mod,N,alpha,beta,bins,M,rng,batches=20):
    phis,c1,c2=mod.grid(N); tau=mod.T/N
    ti=np.arange(N+1)*tau
    eta=mod.at(mod.eta,ti); xi=mod.at(mod.xi,ti); p=mod.at(mod.p,ti)
    ca,sig=mod.ca,mod.sig
    Ds=[]
    Aacc=np.zeros(N+1);Bacc=np.zeros(N+1)
    for bt in range(batches):
        dW=rng.standard_normal((N,M))*math.sqrt(tau)
        U=np.zeros(M); XMS=np.full(M,mod.x0); Xh=np.full(M,mod.x0)
        A=np.zeros(N+1);B=np.zeros(N+1)
        def acc(i,U,XMS,Xh):
            X=p[i]+U
            if i<N:
                Y=eta[i]*X+xi[i]; YMS=eta[i]*XMS+xi[i]; Yh=alpha[i][bins(Xh)]
            else:
                Y=mod.cg*X; YMS=eta[i]*XMS+xi[i]; Yh=mod.cg*Xh
            A[i]=np.mean((X-Xh)**2)+np.mean((Y-Yh)**2)
            B[i]=np.mean((XMS-Xh)**2)+np.mean((YMS-Yh)**2)
        acc(0,U,XMS,Xh)
        for i in range(N):
            # I = c1/tau dW + indep
            I=c1[i]/tau*dW[i]+math.sqrt(max(c2[i]-c1[i]**2/tau,0))*rng.standard_normal(M)
            Unew=phis[i]*U+I
            XMSn=XMS-tau*(eta[i]*XMS+xi[i])/ca+sig*dW[i]
            Xhn=Xh-alpha[i][bins(Xh)]*tau/ca+sig*dW[i]
            U,XMS,Xh=Unew,XMSn,Xhn
            acc(i+1,U,XMS,Xh)
        Ds.append(A.max()-B.max()); Aacc+=A;Bacc+=B
    Ds=np.array(Ds)
    return Ds.mean(), Ds.std()/math.sqrt(batches), Aacc/batches, Bacc/batches
