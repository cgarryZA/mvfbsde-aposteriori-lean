# Numerical check of the remainder in (5.5) (arXiv v3, l. 3478-3492), Section 5.1 example with
# c_alpha = 1, c_x = 4, h = 3, c_g = 2 (so eta = 2), sigma = 0.7, x_0 = T = 1, and constant
# decoupling functions. Exact Gaussian second moments; the OU part of X on a fine grid.
# Prints N, the argmax index of the right side, lhs - rhs, and its products with N and N^2.
import numpy as np
T=1.0; s=0.7; x0=1.0
E=np.exp
A=None
# 3A e^T = 2B e^{-4T}, A+B=x0
r=2*E(-5*T)/3; A=r*x0/(1+r); B=x0-A
p=lambda t:A*E(t)+B*E(-4*t); q=lambda t:-A*E(t)+4*B*E(-4*t)
xi=lambda t:q(t)-2*p(t)
def run(N,M,cfun):
    tau=T/N; n=N*M; h=T/n
    sj=(np.arange(n)+0.5)*h
    XE=np.zeros(n); XEm=x0; Xh=np.zeros(n); Xhm=x0
    rows=[]
    for i in range(N+1):
        t=i*tau; k=i*M
        U=np.zeros(n); U[:k]=s*E(-2*(t-sj[:k]))
        if i<N: Yhm,Yhc=cfun(N,i),np.zeros(n)
        else: Yhm,Yhc=2*Xhm,2*Xh
        ms=lambda m,c: m*m+h*np.dot(c,c)
        lhs=ms(p(t)-Xhm,U-Xh)+ms(q(t)-Yhm,2*U-Yhc)
        rhs=ms(XEm-Xhm,XE-Xh)+ms(2*XEm+xi(t)-Yhm,2*XE-Yhc)
        rows.append((lhs,rhs))
        if i<N:
            dW=np.zeros(n); dW[k:k+M]=1
            XEm,XE = XEm - tau*(2*XEm+xi(t)), XE - 2*tau*XE + s*dW
            Xhm = Xhm - tau*Yhm; Xh = Xh + s*dW
    L=max(r[0] for r in rows); R=max(r[1] for r in rows)
    return L-R, int(np.argmax([r[1] for r in rows]))
for name,cf in [('c=-5',lambda N,i:-5.0),('c=q(t_i)',lambda N,i:q(i*T/N))]:
  for N in [4,8,16,32,64,128]:
    d,am=run(N,max(50,8000//N),cf); print(name,N, am, d, d*N, d*N*N)
