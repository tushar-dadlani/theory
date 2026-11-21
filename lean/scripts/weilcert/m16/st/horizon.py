# (a) Truncated Euler products: first u where q_X(u) > q(0) (q_X = archimedean + pole + prime powers <= X).
# (b) Detection horizon: zero-side model (first 3000 zeros, assumed on the line) plus a fake quartet
#     rho = 1/2 +- beta + i(+-T); first u >= 0.3 with q(u) > q(0).  Numeric model only.
import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m16')
import numpy as np
from math import log, pi, cosh, sinh, exp, sqrt
from fcols import G, arch as arch0
def arch(d,u):
    try: return arch0(d,u)
    except ZeroDivisionError: return arch0(d,u+1e-9)
D=np.load('/home/dev/pureport/port308/weil/m16/st/qref.npz'); us,qa=D['us'],D['qa']; q0=qa[0]
def B(x):
    x=np.abs(x); r=np.zeros_like(x); m1=x<=1; m2=(x>1)&(x<=2)
    r[m1]=2/3-x[m1]**2+x[m1]**3/2; r[m2]=(2-x[m2])**3/6; return r
def ppow(X):
    out=[]
    for n in range(2,int(X)+1):
        m=n; p=None
        for d in range(2,int(sqrt(n))+1):
            if n%d==0: p=d; break
        if p is None: p=n
        while m%p==0: m//=p
        if m==1: out.append((n,log(p)))
    return out
print('(a) truncated Euler products, q(0) = %.4e'%q0)
for X in [10,100,1000,10000]:
    P=ppow(X); Ls=np.array([log(n) for n,_ in P]); w=np.array([l/sqrt(n) for n,l in P])
    first=None
    for u in np.arange(0.3,log(X)+12,0.01):
        v=2*cosh(u/2)*(sinh(.25)/.25)**4 - G(1,u,0.0)*log(pi) + arch(1,u) - np.sum(w*(B(Ls-u)+B(Ls+u)))
        if v>q0: first=u; break
    nxt=next(n for n in range(int(X)+1,10*int(X)) if ppow(n)[-1][0]==n)
    print('  X=%6d (next prime power %d, log=%.2f): first u with q_X(u) > q(0): %.2f'%(X,nxt,log(nxt),first))
z=np.load('/home/dev/pureport/port308/weil/m16/h1/zeros.npy')[:400]
def Hc(g): return 16*np.sin(g/2)**4/g**4
print('(b) fake quartet; first violation u* of q(u) <= q(0)')
for T in [310.0, 1000.0, 10000.0]:
    for beta in [0.25,0.05,0.01]:
        quart=np.array([T-1j*beta,T+1j*beta])
        Hq=Hc(quart)
        qz0=2*np.sum(Hc(z))+2*np.sum(Hq).real
        found=None; lo=0.3
        while found is None and lo<2e4:
            u=np.arange(lo,lo+200,0.005)
            v=np.zeros(len(u))
            for g in z: v+=2*Hc(g)*np.cos(g*u)
            for g,h in zip(quart,Hq): v+=2*(h*np.cos(g*u)).real
            i=np.nonzero(v>qz0)[0]
            if len(i): found=u[i[0]]
            lo+=200
        pred=log(0.118*q0/(2*abs(Hq[0])))/beta
        print('  T=%6.0f beta=%.2f: |H|=%.2e  u*=%s   (naive log(0.118 q0/2|H|)/beta = %.0f)'%(T,beta,abs(Hq[0]),'%.2f'%found if found else '>2e4',pred))
