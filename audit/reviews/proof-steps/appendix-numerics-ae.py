# Numerical checks for proof-step review (synthetic instances).
import numpy as np
rng=np.random.default_rng(0)

# (1) Without adaptedness of sigma in omega, sum_j E|delta sigma_j dW_j|^2 does not bound
#     E|sum_j delta sigma_j dW_j|^2. sigma(omega,t_j,x)=x*sign(dW_j), deltaX_j = c = 1.
T=1.0
for N in [10,100,1000]:
    tau=T/N; M=20000
    dW=rng.normal(0,np.sqrt(tau),(M,N))
    S=np.sum(np.sign(dW)*dW,axis=1)       # sum_j delta sigma_j dW_j with c=1
    lhs=np.mean(S**2); rhs=N*tau           # sum_j E|delta sigma_j|^2 tau
    print(f"(1) N={N}: E|sum|^2={lhs:.3f}  sum E|.|^2 tau={rhs:.3f}  ratio={lhs/rhs:.1f}  (2NT/pi={2*N*T/np.pi:.1f})")

# (2) Identity of the Y-energy in the time-error proof: b=0, sigma=1, f=x, g=x, n=m=d=1, M=0.
#     dY^pi_j=0, Z_t=1+T-t, Z^pi_j=1+T-t_{j+1}, F=int (W_t-W_tj)dt, S=int (Z_t-Z^pi_j)dW_t.
for N in [4,16]:
    tau=T/N; K=400; M=40000; j=0
    h=tau/K; t=np.arange(K)*h
    dw=rng.normal(0,np.sqrt(h),(M,K))
    Wp=np.cumsum(dw,axis=1)-dw             # W_t - W_tj at left points
    F=np.sum(Wp*h,axis=1)
    S=np.sum(((tau-t))*dw,axis=1)          # Z_t - Z^pi_j = t_{j+1}-t
    lhs=np.sum((tau-t)**2*h)               # E int |Z-Z^pi|^2 (deltaY_j=deltaY_{j+1}=0)
    printed=-np.mean(F*F)+np.mean(F*S)     # <2dY-F,F> + <F,S>
    corrected=-np.mean(F*F)+2*np.mean(F*S)
    print(f"(2) N={N}: LHS={lhs:.3e} printed RHS={printed:.3e} corrected RHS={corrected:.3e} tau^3/3={tau**3/3:.3e}")

# (3) Display after K1 with coefficient 1 on E|dY_N|^2: lambda0=0, beta1=0, beta2=1, G=1,
#     deltaX=0, delta gamma_{N-1}=1, delta eta=K, deterministic: dY_{N-1}=K+tau.
for Kk in [1,10,100]:
    tau=0.01; Ccl=10.0
    lhs=(Kk+tau)**2; rhs=Kk**2+Ccl*tau
    print(f"(3) K={Kk}: LHS={lhs:.4f} RHS(C=10)={rhs:.4f} holds={lhs<=rhs}")
