import numpy as np, sys
from lp import Omega,qhat,prime
from scipy.optimize import linprog
def F_cos(t,a,b,w): return 2*np.real(np.exp(-2j*a*t)*0.5*(1/(b-1j*w+1j*t)+1/(b+1j*w+1j*t)))
def F_sin(t,a,b,w): return 2*np.real(np.exp(-2j*a*t)*(0.5/1j)*(1/(b-1j*w+1j*t)-1/(b+1j*w+1j*t)))
def basis(t,a,pars):
    B=[2*np.cos(2*a*t)]
    for b,w in pars:
        B.append(F_cos(t,a,b,w))
        if w>0: B.append(F_sin(t,a,b,w))
    return np.array(B).T
def run(a,pars,T=400,eta=1e-5,primes=False,ret=False):
    t=np.unique(np.concatenate([np.linspace(0,40,5000),np.linspace(40,T,4000),np.geomspace(T,1e6,800)]))
    base=Omega(t)+qhat(t,a)-(prime(t,a) if primes else 0)
    A=basis(t,a,pars); n=A.shape[1]
    res=linprog(np.concatenate([eta*np.ones(2*n),[-1]]),A_ub=np.hstack([-A,A,np.ones((len(t),1))]),b_ub=base,bounds=[(0,None)]*(2*n)+[(None,None)],method='highs')
    c=res.x[:n]-res.x[n:2*n]
    tf=np.linspace(0,T,400000)
    v=(Omega(tf)+qhat(tf,a)-(prime(tf,a) if primes else 0)+basis(tf,a,pars)@c).min()
    if ret: return res.x[-1],v,c
    return res.x[-1],v,np.abs(c).sum(),n
if __name__=='__main__':
    for a in [float(x) for x in sys.argv[1:]]:
        for nb,nw,W in [(12,6,20),(16,10,30),(20,16,40)]:
            bs=np.geomspace(0.25,256,nb); ws=np.linspace(0,W,nw)
            pars=[(b,w) for b in bs for w in ws]
            print(a,run(a,pars),flush=True)
