"""LP (Lean form) with exp atoms (beta) and oscillatory pairs (beta, omega):
pair(u) = c*[(b C-(u-w)S)/((u-w)^2+b^2) + (b C-(u+w)S)/((u+w)^2+b^2)],  C=cos 2au, S=sin 2au."""
import sys, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/r14')
from lpl import base, ws, tailbase
from scipy.optimize import linprog
def expat(u,a,b):
    th=2*a*u; return (b*np.cos(th)-u*np.sin(th))/(u*u+b*b)
def pair(u,a,b,w):
    th=2*a*u; C=np.cos(th); S=np.sin(th)
    return (b*C-(u-w)*S)/((u-w)**2+b*b)+(b*C-(u+w)*S)/((u+w)**2+b*b)
def tailc(T,b,w):
    if w==0: return (b+T)/(T*T+b*b)
    return (b+T-w)/((T-w)**2+b*b)+(b+T+w)/((T+w)**2+b*b)
def atomv(u,a,at):
    b,w=at
    return expat(u,a,b) if w==0 else pair(u,a,b,w)
def grid(T,N):
    return np.unique(np.concatenate([np.linspace(0,T,N),np.linspace(0,10,20000),np.linspace(0,1,4000)]))
def run(a,atoms,T,K=639,N=60000,eta=1e-7,lam=0.0):
    u=grid(T,N)
    A=np.array([atomv(u,a,at) for at in atoms]).T; b0=base(u,a,K); n=len(atoms)
    tc=np.array([tailc(T,*at) for at in atoms]); tb=tailbase(T,a,K)
    Aub=np.vstack([np.hstack([-A,A,np.ones((len(u),1))]),np.concatenate([tc,tc,[1]])[None,:]])
    cost=np.concatenate([eta*np.ones(2*n)+lam*np.array([abs(b)+abs(w) for b,w in atoms]*2),[-1]])
    for meth in ['highs','highs-ds','highs-ipm']:
        r=linprog(cost,A_ub=Aub,b_ub=np.concatenate([b0,[tb]]),bounds=[(0,None)]*(2*n)+[(None,1)],method=meth)
        if r.x is not None: break
    if r.status!=0:
        print("LP status",r.status,r.message,flush=True)
        if r.x is None: return None
    c=r.x[:n]-r.x[n:2*n]
    return r.x[-1],c
def fine(a,atoms,c,T,K=639,N=400000):
    uf=np.linspace(0,T,N); v=base(uf,a,K)+np.array([atomv(uf,a,at) for at in atoms]).T@c
    tv=tailbase(T,a,K)-np.array([tailc(T,*at) for at in atoms])@np.abs(c)
    return v.min(),uf[v.argmin()],tv
if __name__=='__main__':
    a=float(eval(sys.argv[1])); T=float(sys.argv[2])
    for nb,nwb,nw,wh in [(12,4,10,10),(12,4,15,15),(12,4,20,20),(12,6,20,20),(16,6,30,30)]:
        atoms=[(b,0.0) for b in np.geomspace(0.25,256,nb)]
        atoms+=[(b,w) for b in np.geomspace(0.25,4,nwb) for w in np.linspace(wh/nw,wh,nw)]
        res=run(a,atoms,T)
        if res is None: print('fail'); continue
        e,c=res; v,um,tv=fine(a,atoms,c,T)
        print(a,T,len(atoms),'eps %.5f fine %.5f at %.2f tail %.5f sum|c| %.0f'%(e,v,um,tv,np.abs(c).sum()),flush=True)
