"""LP in Lean form with exponential + oscillatory atoms 1/2 Re[e^{-i th}(1/(b+i(u-w)) + 1/(b+i(u+w)))]."""
import sys, numpy as np
sys.path.insert(0,'.')
from lpl import base, ws, tailbase, G, LPI
from scipy.optimize import linprog
def at(u,a,b,w):
    th=2*a*u; e=np.exp(-1j*th)
    return 0.5*np.real(e/(b+1j*(u-w))+e/(b+1j*(u+w)))
def run(a,atoms,T,K=639,N=80000):
    u=np.unique(np.concatenate([np.linspace(0,T,N),np.linspace(0,8,8000)]))
    A=np.array([at(u,a,b,w) for b,w in atoms]).T; b0=base(u,a,K); n=len(atoms)
    tc=np.array([(b+T+w)/((T-w)**2+b*b) for b,w in atoms])  # crude tail bound
    tb=tailbase(T,a,K)
    Aub=np.vstack([np.hstack([-A,A,np.ones((len(u),1))]),np.concatenate([tc,tc,[1]])[None,:]])
    r=linprog(np.concatenate([1e-7*np.ones(2*n),[-1]]),A_ub=Aub,b_ub=np.concatenate([b0,[tb]]),bounds=[(0,None)]*(2*n)+[(None,None)],method='highs')
    c=r.x[:n]-r.x[n:2*n]; uf=np.linspace(0,T,400000)
    v=(base(uf,a,K)+np.array([at(uf,a,b,w) for b,w in atoms]).T@c).min()
    return r.x[-1],v,np.abs(c).sum()
T=float(sys.argv[2]); a=float(sys.argv[1])
for nb,nw,bl,wh in [(16,0,0.5,256),(8,8,0.5,8),(10,12,0.25,12),(12,20,0.25,20)]:
    atoms=[(b,0.0) for b in np.geomspace(bl,256,nb)]
    if nw: atoms+=[(b,w) for b in [0.5,1,2,4] for w in np.linspace(wh/nw,wh,nw)]
    e,v,s=run(a,atoms,T)
    print(a,T,len(atoms),'eps %.5f fine %.5f sum|c| %.0f'%(e,v,s),flush=True)
