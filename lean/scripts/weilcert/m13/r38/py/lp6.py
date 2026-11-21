"""Regularised cutting-plane LP (Lean form of generation 4: pzR - kappa cos(u log 2)).
Fix margin eps0, minimise sum w_i |c_i| with w = (1/b)(1/b^2 + 1) (curvature proxy) -> smoother certificate.
usage: lp6.py a pb wmax wstep T eps0 tag [ebmin]"""
import sys, json, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from lp3 import atomv, tailc, base, tailbase
from scipy.optimize import linprog
from fractions import Fraction as Fr
a=float(Fr(sys.argv[1])); pb=[float(Fr(x)) for x in sys.argv[2].split(',')]; wmax=float(Fr(sys.argv[3])); wst=float(Fr(sys.argv[4]))
T=float(sys.argv[5]); e0=float(sys.argv[6]); tag=sys.argv[7]
K=639; L2=np.log(2.0); KP=np.sqrt(2.0)*L2
eb=[2.0**k for k in range(-2,9)]
atoms=[(b,0.0) for b in eb]+[(b,w) for b in pb for w in np.arange(wst,wmax+1e-9,wst)]
n=len(atoms)
def basep(u): return base(u,a,K)-KP*np.cos(u*L2)
uf=np.unique(np.concatenate([np.linspace(0,T,int(T*300)),np.linspace(0,20,40000)]))
Af=np.array([atomv(uf,a,at) for at in atoms]).T; bf=basep(uf)
sc=np.abs(Af).max(0); sc[sc==0]=1; Af/=sc
tc=np.array([tailc(T,*at) for at in atoms])/sc; tb=tailbase(T,a,K)-KP
wt=np.array([(1/b)*(1/b**2+1) for b,w in atoms])/sc
idx=np.unique(np.linspace(0,len(uf)-1,5000).astype(int))
for it in range(20):
    A=Af[idx]; b0=bf[idx]
    Aub=np.vstack([-A, tc[None,:]]); Aub=np.hstack([Aub, np.vstack([A, tc[None,:]])])
    bub=np.concatenate([b0-e0,[tb-e0]])
    r=None
    for meth in ['highs-ipm','highs-ds','highs']:
        r=linprog(np.concatenate([wt,wt]),A_ub=Aub,b_ub=bub,bounds=[(0,1e4)]*(2*n),method=meth,options={'presolve':True,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-9})
        if r.x is not None: break
    if r.x is None: print('LP fail',r.message,flush=True); sys.exit(1)
    c=r.x[:n]-r.x[n:]
    v=bf+Af@c
    print('it',it,'pts',len(idx),'min %.6g obj %.4g'%(v.min(),r.fun),flush=True)
    if (v<e0-2e-7).sum()==0: break
    idx=np.unique(np.concatenate([idx,np.argsort(v)[:500]]))
ct=c/sc
print('a %.4f atoms %d final min %.6g at %.3f tail %.6g nnz %d sum|c| %.0f wsum %.4g'%(a,n,v.min(),uf[v.argmin()],tb-tc@np.abs(c),(np.abs(c)>1e-9).sum(),np.abs(ct).sum(),r.fun),flush=True)
json.dump({'a':sys.argv[1],'T':T,'K':K,'atoms':[[at[0],at[1],float(cc)] for at,cc in zip(atoms,ct)],'min':float(v.min())},open('lp6_%s.json'%tag,'w'))
