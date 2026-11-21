import numpy as np, sys
from lp import Omega,qhat,prime
from scipy.optimize import linprog
def pl_ft(knots,j,t):
    # hat basis function j on knots (knots[0]=2a; j=0 is half hat), symmetric extension: 2*int_0^inf e(u)cos(ut)du
    tt=np.where(t==0,1e-30,t)
    out=np.zeros_like(t)
    for (lo,hi,vlo,vhi) in pieces(knots,j):
        B=(vhi-vlo)/(hi-lo)
        F=lambda u,v: v*np.sin(u*tt)/tt+B*np.cos(u*tt)/tt**2
        out+=F(hi,vhi)-F(lo,vlo)
        if True:
            z=(t==0); out[z]+= (vlo+vhi)/2*(hi-lo) - (F(hi,vhi)-F(lo,vlo))[z]
    return 2*out
def pieces(k,j):
    P=[]
    if j>0: P.append((k[j-1],k[j],0.,1.))
    if j<len(k)-1: P.append((k[j],k[j+1],1.,0.))
    return P
def run(a,knots,T=600,nt=6000,box=200,ret=False):
    t=np.unique(np.concatenate([np.linspace(0,30,nt),np.linspace(30,T,nt),np.geomspace(T,1e5,2000)]))
    base=Omega(t)+qhat(t,a)-prime(t,a)
    A=np.array([pl_ft(knots,j,t) for j in range(len(knots)-1)]).T
    n=A.shape[1]
    cobj=np.zeros(n+1); cobj[-1]=-1
    res=linprog(cobj,A_ub=np.hstack([-A,np.ones((len(t),1))]),b_ub=base,bounds=[(-box,box)]*n+[(None,None)],method='highs')
    c=res.x[:n]
    tf=np.linspace(0,T,300000)
    val=Omega(tf)+qhat(tf,a)-prime(tf,a)+np.array([pl_ft(knots,j,tf) for j in range(n)]).T@c
    if ret: return res.x[-1],val.min(),c
    return res.x[-1],val.min(),np.abs(c).max()
if __name__=='__main__':
    for a in [float(x) for x in sys.argv[1:]]:
        for m,U in [(40,3),(80,4),(160,6)]:
            # graded knots: finer near 2a
            s=np.linspace(0,1,m+1)**2
            knots=2*a+U*s
            print(a,m,U,run(a,knots),flush=True)
