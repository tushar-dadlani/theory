"""Move 16 H2: regularised odd/mean-zero LP (as m13/r38/py/lp6.py): fix margin E0, minimise sum w_j |c_j|,
w = (1/b)(1/b^2+1) curvature proxy (odd atom weight 1), subject to Phi >= E0 on [0,T] and the crude tail bound.
usage: lp_odd6.py a T pairbetas wmax wstep E0 out.json"""
import sys, json, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from lp3 import atomv, tailc, base, tailbase
from scipy.optimize import linprog
from fractions import Fraction as Fr
a=float(Fr(sys.argv[1])); T=float(sys.argv[2]); pb=[float(Fr(x)) for x in sys.argv[3].split(',')]
wmax=float(sys.argv[4]); wst=float(sys.argv[5]); E0=float(sys.argv[6]); out=sys.argv[7]
K=639; b2=2*a
pps=[(n,L) for n,L in [(2,np.log(2)),(3,np.log(3)),(4,np.log(2)),(5,np.log(5)),(7,np.log(7)),(8,np.log(2)),(9,np.log(3))] if np.log(n)<b2]
def basep(u):
    v=base(u,a,K)
    for n,L in pps: v=v-2*L/np.sqrt(n)*np.cos(u*np.log(n))
    return v
def oddat(u):
    u=np.asarray(u,float); r=np.full_like(u,-b2); z=np.abs(u)>1e-8; r[z]=-np.sin(b2*u[z])/u[z]; return r
atoms=[(b,0.0) for b in [2.0**k for k in range(-2,9)]]+[(b,w) for b in pb for w in np.arange(wst,wmax+1e-9,wst)]
uf=np.unique(np.concatenate([np.linspace(0,T,int(T*120)),np.linspace(0,30,30000)]))
Af=np.hstack([np.array([atomv(uf,a,at) for at in atoms]).T,np.cos(b2*uf)[:,None],oddat(uf)[:,None]])   # cos(2au): delta at +-2a (g(+-2a)=0)
def rem(b,w):
    if w==0: return b/T**2+b*b/T**3
    return 2*(b/(T-w)**2+b*b/(T-w)**3)+2*w*w/(T*(T*T-w*w))
lead=np.append([1.0 if w==0 else 2.0 for b,w in atoms],[0.0,1.0])/T     # Phi_atoms ~ -(sum lead_j c_j) sin(2au) + remainders
tc=np.append([rem(b,w) for b,w in atoms],[1.0,0.0])
wt=np.append([(1/b)*(1/b**2+1) for b,w in atoms],[1.0,1.0])
bf=basep(uf); tb=tailbase(T,a,K)-sum(2*L/np.sqrt(n) for n,L in pps)
sc=np.abs(Af).max(0); sc[sc==0]=1; Af/=sc; tcs=tc/sc; wts=wt/sc; lds=lead/sc; n=Af.shape[1]
idx=np.unique(np.linspace(0,len(uf)-1,5000).astype(int))
for it in range(30):
    A=Af[idx]
    # vars cp, cm, z ; z >= |lead.(cp-cm)| ; tail: tcs.(cp+cm) + z <= tb - E0
    Aub=np.vstack([np.hstack([-A,A,np.zeros((len(idx),1))]),np.concatenate([tcs,tcs,[1]])[None,:],
                   np.concatenate([lds,-lds,[-1]])[None,:],np.concatenate([-lds,lds,[-1]])[None,:]])
    bub=np.concatenate([bf[idx]-E0,[tb-E0],[0],[0]])
    r=None
    for meth in ['highs-ipm','highs-ds','highs']:
        r=linprog(np.concatenate([wts,wts,[0]]),A_ub=Aub,b_ub=bub,bounds=[(0,1e5)]*(2*n)+[(0,None)],method=meth,
                  options={'presolve':True,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-9})
        if r.x is not None: break
    if r.x is None: print('a %s E0 %g T %g: infeasible (%s)'%(sys.argv[1],E0,T,r.message[:60]),flush=True); sys.exit(1)
    c=r.x[:n]-r.x[n:2*n]; v=bf+Af@c
    if (v<E0-2e-8).sum()==0: break
    idx=np.unique(np.concatenate([idx,np.argsort(v)[:500]]))
ct=c/sc; tv=tb-tcs@np.abs(c)-abs(lds@c)
print('a %s E0 %.2e T %g atoms %d: fine-min %.4e at u=%.3f tail %.4e nnz %d sum|c| %.0f c_odd %.4g c_delta %.4g it %d'%(
    sys.argv[1],E0,T,n,v.min(),uf[v.argmin()],tv,(np.abs(c)>1e-10).sum(),np.abs(ct).sum(),ct[-1],ct[-2],it),flush=True)
json.dump({'a':sys.argv[1],'T':T,'K':K,'pps':[x for x,_ in pps],'atoms':[[at[0],at[1],float(x)] for at,x in zip(atoms,ct[:-1])],
  'c_odd':float(ct[-1]),'c_delta':float(ct[-2]),'d':0.0,'min':float(v.min()),'tail':float(tv)},open(out,'w'))
