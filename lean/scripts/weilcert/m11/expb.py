import numpy as np, sys
from lp import Omega,qhat,prime
from scipy.optimize import linprog
def E_ft(t,a,b,k=0):
    # FT of e^{-b(|u|-2a)} (|u|-2a)^k 1_{|u|>=2a}, symmetric: 2 Re int_{2a}^inf ... e^{-iut}
    z=b+1j*t   # int_0^inf s^k e^{-zs} ds = k!/z^{k+1}, times e^{-2ait}
    import math
    return 2*np.real(math.factorial(k)/z**(k+1)*np.exp(-2j*a*t))
def basis(t,a,betas,ks):
    B=[2*np.cos(2*a*t)]
    for b in betas:
        for k in ks: B.append(E_ft(t,a,b,k))
    return np.array(B).T
def run(a,betas,ks,T=400,eta=1e-4,primes=False):
    t=np.unique(np.concatenate([np.linspace(0,40,4000),np.linspace(40,T,4000),np.geomspace(T,1e6,800)]))
    base=Omega(t)+qhat(t,a)-(prime(t,a) if primes else 0)
    A=basis(t,a,betas,ks); n=A.shape[1]
    res=linprog(np.concatenate([eta*np.ones(2*n),[-1]]),A_ub=np.hstack([-A,A,np.ones((len(t),1))]),b_ub=base,bounds=[(0,None)]*(2*n)+[(None,None)],method='highs')
    c=res.x[:n]-res.x[n:2*n]
    tf=np.linspace(0,T,400000)
    v=(Omega(tf)+qhat(tf,a)-(prime(tf,a) if primes else 0)+basis(tf,a,betas,ks)@c).min()
    return res.x[-1],v,c
if __name__=='__main__':
    for a in [0.1,0.15,0.2,0.25,0.3,0.3466]:
        for nb,ks in [(8,[0]),(12,[0,1]),(16,[0,1,2]),(24,[0,1,2,3])]:
            betas=np.geomspace(0.25,512,nb)
            e,v,c=run(a,betas,ks)
            print(a,len(c),'eps %.5f fine %.5f sum|c| %.1f'%(e,v,np.abs(c).sum()),flush=True)
