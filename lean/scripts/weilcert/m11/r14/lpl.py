"""LP for dual certificates in the exact Lean form of Cx.pxR (W939), exponential atoms only, tail constraint at T."""
import numpy as np, sys
from scipy.optimize import linprog
G=0.5772156649015329; LPI=np.log(np.pi)
def ws(u,K):
    k=np.arange(K+1)[:,None]; u=np.asarray(u)[None,:]
    return (1/(k+1)-(4*k+1)/(u*u+(2*k+0.5)**2)).sum(0)
def base(u,a,K):
    th=2*a*u
    return np.exp(a)*(np.cos(th)+2*u*np.sin(th))/(u*u+0.25)+(-LPI-G-0.75/(K+1))+ws(u,K)
def atoms(u,a,betas):
    th=2*a*u
    return np.array([(b*np.cos(th)-u*np.sin(th))/(u*u+b*b) for b in betas]).T
def tailcoef(T,betas): return np.array([(b+T)/(T*T+b*b) for b in betas])
def tailbase(T,a,K): return -np.exp(a)*(1+2*T)/(T*T+0.25)+(-LPI-G-0.75/(K+1))+ws([T],K)[0]
def run(a,betas,T,K=79,eta=1e-6,N=60000):
    u=np.unique(np.concatenate([np.linspace(0,T,N),np.linspace(0,5,5000)]))
    A=atoms(u,a,betas); b0=base(u,a,K); n=len(betas)
    # vars: cp (n), cm (n), eps.  constraints: -A(cp-cm) + eps <= b0 ; tail: tc.(cp+cm) + eps <= tb
    tc=tailcoef(T,betas); tb=tailbase(T,a,K)
    Aub=np.vstack([np.hstack([-A,A,np.ones((len(u),1))]), np.concatenate([tc,tc,[1]])[None,:]])
    bub=np.concatenate([b0,[tb]])
    res=linprog(np.concatenate([eta*np.ones(2*n),[-1]]),A_ub=Aub,b_ub=bub,bounds=[(0,None)]*(2*n)+[(None,None)],method='highs')
    c=res.x[:n]-res.x[n:2*n]
    uf=np.linspace(0,T,400000)
    v=(base(uf,a,K)+atoms(uf,a,betas)@c).min()
    tv=tb-tc@np.abs(c)
    return res.x[-1],v,tv,c
if __name__=='__main__':
    a=float(eval(sys.argv[1])); T=float(sys.argv[2])
    for nb in [7,9,12,16,20]:
        for lo,hi in [(0.25,128),(0.5,64),(0.25,256)]:
            betas=np.geomspace(lo,hi,nb)
            e,v,tv,c=run(a,betas,T)
            print(nb,lo,hi,'eps %.5f fine %.5f tail %.5f sum|c| %.1f'%(e,v,tv,np.abs(c).sum()),flush=True)
