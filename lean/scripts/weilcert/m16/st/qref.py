# Move 16 struct: reference table of q(u) = W((g(.-u)+g(.+u))/2), d = 1, arithmetic side (vectorised) vs zero side.
# usage: qref.py umax  -> st/qref.npz
import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m16')
import numpy as np
from math import log, pi, cosh, sinh, exp
from fcols import G, arch
umax=float(sys.argv[1]); d=1.0
N=int(exp(umax+2))+2
# sieve: Lambda(n)>0 list (prime powers) with log p
s=np.ones(N+1,bool); s[:2]=False
for p in range(2,int(N**0.5)+1):
    if s[p]: s[p*p::p]=False
P=np.nonzero(s)[0]; ns=[P]; lp=[np.log(P.astype(float))]
k=2
while True:
    pk=P[P.astype(float)**k<=N]
    if len(pk)==0: break
    ns.append(pk**k); lp.append(np.log(pk.astype(float))); k+=1
ns=np.concatenate(ns).astype(float); lp=np.concatenate(lp); o=np.argsort(ns); ns=ns[o]; lp=lp[o]
Ls=np.log(ns); w=lp/np.sqrt(ns); del s,P
def B(x):
    x=np.abs(x); r=np.zeros_like(x); m1=x<=1; m2=(x>1)&(x<=2)
    r[m1]=2/3-x[m1]**2+x[m1]**3/2; r[m2]=(2-x[m2])**3/6; return r
def q(u):
    v=2*cosh(u/2)*(sinh(.25)/.25)**4 - G(d,u,0.0)*log(pi) + arch(d,u)
    i0,i1=np.searchsorted(Ls,[u-2,u+2])
    L=Ls[i0:i1]; v-=np.sum(w[i0:i1]*(B(L-u)+B(-L-u)))
    if u<2:
        i1=np.searchsorted(Ls,2-u); L=Ls[:i1]; v-=0  # -L-u window only matters if L<2-u: covered below
    return v
def qfull(u):
    v=2*cosh(u/2)*(sinh(.25)/.25)**4 - G(d,u,0.0)*log(pi) + arch(d,u)
    i1=np.searchsorted(Ls,u+2); L=Ls[:i1]
    return v-np.sum(w[:i1]*(B(L-u)+B(L+u)))
us=np.concatenate([np.arange(0,12,0.01),np.arange(12,umax+1e-9,0.05)])
qa=np.array([qfull(u) for u in us])
zs=np.load('/home/dev/pureport/port308/weil/m16/h1/zeros.npy')
H=16*np.sin(zs/2)**4/zs**4
qz=np.array([2*np.sum(H*np.cos(zs*u)) for u in us])
np.savez('/home/dev/pureport/port308/weil/m16/st/qref.npz',us=us,qa=qa,qz=qz)
print('N',N,'pp',len(ns),'q0 arith %.12e zero %.12e'%(qa[0],qz[0]))
print('max |qa-qz|/q0 = %.3e'%(np.max(np.abs(qa-qz))/qa[0]))
g=1-qa/qa[0]; m=us>0.3
print('min gap on u in [0.3,%g]: %.4f at %.2f'%(umax,g[m].min(),us[m][np.argmin(g[m])]))
for lo in range(0,int(umax),2):
    mm=(us>=max(lo,0.3))&(us<lo+2); print(' [%d,%d] min gap %.4f at %.2f; max q/q0 %.4f; min q/q0 %.4f'%(lo,lo+2,g[mm].min(),us[mm][np.argmin(g[mm])],(qa[mm]/qa[0]).max(),(qa[mm]/qa[0]).min()))
