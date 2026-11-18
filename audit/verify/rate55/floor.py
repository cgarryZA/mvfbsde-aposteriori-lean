import sys, numpy as np, math
sys.path.insert(0,'/home/user/mvfbsde-aposteriori-lean/audit/verify/rate55')
from sim import Model
pdf=lambda x,m,s: np.exp(-(x-m)**2/(2*s*s))/(s*math.sqrt(2*math.pi))
for ca in [10/3, 1/0.7, 1.0]:
    m=Model(1,1,ca,0.7,2,2,0.3,nf=2**12)
    dt=1/m.nf; rate=m.eta/ca
    v=np.zeros(m.nf+1)
    for k in range(m.nf): v[k+1]=v[k]*math.exp(-2*rate[k]*dt)+0.49*dt
    best=0
    for k in range(1,m.nf):
        mu=m.p[k]; sd=math.sqrt(v[k]); e=m.eta[k]
        f=0
        for (a,b) in [(2,np.inf),(-np.inf,0)]:
            xs=np.linspace(max(a,mu-10*sd),min(b,mu+10*sd),4001)
            w=pdf(xs,mu,sd); Pm=np.trapezoid(w,xs)
            if Pm<1e-14: continue
            mean=np.trapezoid(w*xs,xs)/Pm; var=np.trapezoid(w*(xs-mean)**2,xs)/Pm
            f+=e*e*var*Pm
        best=max(best,f)
    print(ca, best)
