"""Cutting-plane LP (Lean form of generation 4: pzR - kappa cos(u log 2)), exp atoms + oscillatory pairs, dyadic atoms.
usage: lp5.py a pb wmax wstep [T] [tag]   pb = comma list of pair betas (dyadic), omegas = wstep..wmax"""
import sys, json, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from lp3 import atomv, tailc, base, tailbase
from scipy.optimize import linprog
from fractions import Fraction as Fr
a=float(Fr(sys.argv[1])); pb=[float(Fr(x)) for x in sys.argv[2].split(',')]; wmax=float(Fr(sys.argv[3])); wst=float(Fr(sys.argv[4]))
T=float(sys.argv[5]) if len(sys.argv)>5 else 340.0; tag=sys.argv[6] if len(sys.argv)>6 else 'x'
K=639; L2=np.log(2.0); KP=np.sqrt(2.0)*L2
prime = 2*a > L2
eb=[2.0**k for k in range(-2,9)]
atoms=[(b,0.0) for b in eb]+[(b,w) for b in pb for w in np.arange(wst,wmax+1e-9,wst)]
n=len(atoms)
def basep(u): return base(u,a,K)-(KP*np.cos(u*L2) if prime else 0.0)
uf=np.unique(np.concatenate([np.linspace(0,T,120000),np.linspace(0,20,40000)]))
Af=np.array([atomv(uf,a,at) for at in atoms]).T; bf=basep(uf)
sc=np.abs(Af).max(0); sc[sc==0]=1; Afs=Af/sc
tc=np.array([tailc(T,*at) for at in atoms])/sc; tb=tailbase(T,a,K)-(KP if prime else 0.0)
idx=np.unique(np.linspace(0,len(uf)-1,4000).astype(int))
for it in range(14):
    A=Afs[idx]; b0=bf[idx]
    Aub=np.vstack([np.hstack([-A,A,np.ones((len(idx),1))]),np.concatenate([tc,tc,[1]])[None,:]])
    r=None
    for meth in ['highs-ipm','highs-ds','highs']:
        r=linprog(np.concatenate([1e-9*np.ones(2*n),[-1]]),A_ub=Aub,b_ub=np.concatenate([b0,[tb]]),bounds=[(0,1e3)]*(2*n)+[(-1,1)],method=meth,options={'presolve':True,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if r.x is not None: break
    if r.x is None: print('LP fail',r.message,flush=True); sys.exit(1)
    c=r.x[:n]-r.x[n:2*n]; e=r.x[-1]
    v=bf+Afs@c
    print('it',it,'pts',len(idx),'eps %.6f true min %.6f'%(e,v.min()),flush=True)
    if (v<e-1e-7).sum()==0: break
    idx=np.unique(np.concatenate([idx,np.argsort(v)[:400]]))
ct=c/sc
print('a %.4f prime %s atoms %d final min %.6f at %.3f tail %.6f nnz %d sum|c| %.0f'%(a,prime,n,v.min(),uf[v.argmin()],tb*1-tc@np.abs(c),(np.abs(c)>1e-9).sum(),np.abs(ct).sum()),flush=True)
json.dump({'a':sys.argv[1],'T':T,'K':K,'atoms':[[at[0],at[1],float(cc)] for at,cc in zip(atoms,ct)],'min':float(v.min())},open('lp5_%s_%s.json'%(sys.argv[1].replace('/','_'),tag),'w'))
