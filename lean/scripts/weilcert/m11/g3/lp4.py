"""Cutting-plane LP (Lean form, exp atoms + oscillatory pairs), column-normalised. usage: lp4.py a nb nwb nw wh [T]"""
import sys, numpy as np
sys.path.insert(0,'.')
from lp3 import atomv, tailc, base, tailbase
from scipy.optimize import linprog
a=float(sys.argv[1]); nb,nwb,nw=map(int,sys.argv[2:5]); wh=float(sys.argv[5]); T=float(sys.argv[6]) if len(sys.argv)>6 else 340.0
K=639
from fractions import Fraction as Fr
def rat(x): return float(Fr(x).limit_denominator(64) if x<4 else Fr(round(x)))
atoms=sorted(set([(rat(b),0.0) for b in np.geomspace(0.25,256,nb)]+[(rat(b),float(Fr(w).limit_denominator(16))) for b in np.geomspace(0.25,4,nwb) for w in np.linspace(wh/nw,wh,nw)]))
n=len(atoms)
uf=np.unique(np.concatenate([np.linspace(0,T,300000),np.linspace(0,20,100000)]))
Af=np.array([atomv(uf,a,at) for at in atoms]).T; bf=base(uf,a,K)
sc=np.abs(Af).max(0); sc[sc==0]=1; Afs=Af/sc
tc=np.array([tailc(T,*at) for at in atoms])/sc; tb=tailbase(T,a,K)
idx=np.unique(np.concatenate([np.linspace(0,len(uf)-1,4000).astype(int)]))
for it in range(12):
    A=Afs[idx]; b0=bf[idx]
    Aub=np.vstack([np.hstack([-A,A,np.ones((len(idx),1))]),np.concatenate([tc,tc,[1]])[None,:]])
    r=None
    for meth in ['highs-ds','highs','highs-ipm']:
        r=linprog(np.concatenate([1e-9*np.ones(2*n),[-1]]),A_ub=Aub,b_ub=np.concatenate([b0,[tb]]),bounds=[(0,1e4)]*(2*n)+[(None,1)],method=meth)
        if r.x is not None: break
    if r.x is None: print('LP fail',r.message); break
    c=r.x[:n]-r.x[n:2*n]; e=r.x[-1]
    v=bf+Afs@c
    viol=np.where(v<e-1e-7)[0]
    print('it',it,'pts',len(idx),'eps %.6f true min %.6f'%(e,v.min()),flush=True)
    if len(viol)==0: break
    # add local minima of v below e
    order=np.argsort(v)[:400]
    idx=np.unique(np.concatenate([idx,order]))
ct=c/sc
print('a %.4f atoms %d final eps(true min) %.6f tail %.6f nnz %d sum|c| %.0f'%(a,n,v.min(),tb-tc@np.abs(c),(np.abs(c)>1e-9).sum(),np.abs(ct).sum()),flush=True)
np.save('lp4_%.4f_%d.npy'%(a,n),np.array([[at[0],at[1],cc] for at,cc in zip(atoms,ct)]))
