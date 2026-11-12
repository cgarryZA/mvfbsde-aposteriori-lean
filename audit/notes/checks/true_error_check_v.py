import math
import numpy as np
ca,cx,h,cg,T,sig,x0=10/3,2.,2.,0.3,1.,0.7,1.
k=math.sqrt(cx/ca); A=ca*k
eta=lambda t: -A*(A-cg-(A+cg)*np.exp(2*k*(T-t)))/(A-cg+(A+cg)*np.exp(2*k*(T-t)))
B=1/ca; C=cx; D=-h/(2*ca); dp=-D+math.sqrt(D*D+B*C); dm=-D-math.sqrt(D*D+B*C)
def eb(t):
  e=np.exp((dp-dm)*(T-t)); return (-C*(e-1)-cg*(dp*e-dm))/((dm*e-dp)-cg*B*(e-1))
M=2**15; s=np.linspace(0,T,M+1); ds=T/M; mid=(s[:-1]+s[1:])/2
# int_0^t etabar, int_0^t eta (trapezoid cumulative)
def cum(f):
  v=f(s); return np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2*ds)])
Ieb=cum(eb); Ieta=cum(eta)
EX=x0*np.exp(-Ieb/ca); EY=eb(s)*EX; xi=EY-eta(s)*EX
def run(N,weights_zero=True):
  tau=T/N; idx=[i*(M//N) for i in range(N+1)]
  lhsX=[];rhsX=[]
  # X^MS mean
  mMS=[x0]
  for i in range(N):
    t=i*tau; ti=idx[i]
    mMS.append(mMS[-1]-(eta(t)*mMS[-1]+xi[ti])/ca*tau)
  res=[]
  for i in range(N+1):
    ti=idx[i]; t=i*tau
    # fluctuation coefficient over fine cells j<ti
    cX=sig*np.exp(-(Ieta[ti]-np.interp(mid[:ti],s,Ieta))/ca) if ti>0 else np.zeros(0)
    cH=sig*np.ones(ti)
    cMS=np.zeros(ti)
    for j in range(i):
      prod=1.0
      for kk in range(j+1,i): prod*=1-eta(kk*tau)*tau/ca
      cMS[idx[j]:idx[j+1]]=sig*prod
    # Xhat, Yhat (zero weights)
    mH=x0
    if i<N: cYh=np.zeros(ti); mYh=0.0
    else: cYh=cg*cH; mYh=cg*mH
    def msq(m,c): return m*m+np.sum(c*c)*ds
    lX=msq(EX[ti]-mH,cX-cH); rX=msq(mMS[i]-mH,cMS-cH)
    e=eta(t)
    lY=msq(EY[ti]-mYh,e*cX-cYh); rY=msq(e*mMS[i]+xi[ti]-mYh,e*cMS-cYh)
    res.append((lX+lY,rX+rY))
  L=max(a for a,b in res); R=max(b for a,b in res)
  # Z terms, zero Zhat: Z_{t_i} reading exact; Zbar reading: (1/tau) int sigma eta
  zb=sum(((np.mean(sig*eta(np.linspace(i*tau,(i+1)*tau,2001))))**2 - (sig*eta(i*tau))**2)*tau for i in range(N))
  return L,R,zb
for N in [4,8,16,32,64]:
  L,R,zb=run(N); print(N, L, R, L-R, (L-R)*N, (L-R)*N*N, 'Zbar-diff', zb, zb*N)
print('per-i X+Y differences at i=N (the terminal index), zero weights')
def perI(N):
  tau=T/N; idx=[i*(M//N) for i in range(N+1)]
  mMS=[x0]
  for i in range(N):
    mMS.append(mMS[-1]-(eta(i*tau)*mMS[-1]+xi[idx[i]])/ca*tau)
  i=N; ti=idx[i]
  cX=sig*np.exp(-(Ieta[ti]-np.interp(mid[:ti],s,Ieta))/ca)
  cH=sig*np.ones(ti); cMS=np.zeros(ti)
  for j in range(i):
    prod=1.0
    for kk in range(j+1,i): prod*=1-eta(kk*tau)*tau/ca
    cMS[idx[j]:idx[j+1]]=sig*prod
  msq=lambda m,c: m*m+np.sum(c*c)*ds
  lX=msq(EX[ti]-x0,cX-cH); rX=msq(mMS[i]-x0,cMS-cH)
  e=eta(T); lY=msq(EY[ti]-cg*x0,e*cX-cg*cH); rY=msq(e*mMS[i]+xi[ti]-cg*x0,e*cMS-cg*cH)
  return (lX+lY)-(rX+rY)
for N in [4,8,16,32,64]:
  d=perI(N); print(N,d,d*N,d*N*N)
