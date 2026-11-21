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
TH=float(sys.argv[8]) if len(sys.argv)>8 else 0.0   # low-frequency hole [0,TH]: Phi may dip, cost (2a^3/3pi) int t^2 m <= E0/2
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
Af=np.hstack([np.array([atomv(uf,a,at) for at in atoms]).T,oddat(uf)[:,None]])
tc=np.append([tailc(T,*at) for at in atoms],1/T)
wt=np.append([(1/b)*(1/b**2+1) for b,w in atoms],1.0)
bf=basep(uf); tb=tailbase(T,a,K)-sum(2*L/np.sqrt(n) for n,L in pps)
sc=np.abs(Af).max(0); sc[sc==0]=1; Af/=sc; tcs=tc/sc; wts=wt/sc; n=Af.shape[1]
idx=np.unique(np.linspace(0,len(uf)-1,5000).astype(int))
for it in range(30):
    A=Af[idx]; uh=uf[idx]; hm=uh<TH; nh=int(hm.sum())
    if nh:
        du=np.gradient(uh)[hm]; wh=(2*a**3/(3*np.pi))*uh[hm]**2*du
        Mh=np.zeros((len(idx),nh)); Mh[np.nonzero(hm)[0],np.arange(nh)]=-1
    else: wh=np.zeros(0); Mh=np.zeros((len(idx),0))
    Aub=np.vstack([np.hstack([-A,A,Mh]),np.concatenate([tcs,tcs,np.zeros(nh)])[None,:],np.concatenate([0*tcs,0*tcs,wh])[None,:]])
    bub=np.concatenate([bf[idx]-E0,[tb-E0],[E0/2]])
    r=None
    for meth in ['highs-ipm','highs-ds','highs']:
        r=linprog(np.concatenate([wts,wts,np.zeros(nh)]),A_ub=Aub,b_ub=bub,bounds=[(0,1e5)]*(2*n)+[(0,None)]*nh,method=meth,
                  options={'presolve':True,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-9})
        if r.x is not None: break
    if r.x is None: print('a %s E0 %g T %g: infeasible (%s)'%(sys.argv[1],E0,T,r.message[:60]),flush=True); sys.exit(1)
    c=r.x[:n]-r.x[n:2*n]; v=bf+Af@c
    if (v[uf>=TH]<E0-2e-8).sum()==0: break
    vv=np.where(uf>=TH,v,np.inf); idx=np.unique(np.concatenate([idx,np.argsort(vv)[:500]]))
ct=c/sc; tv=tb-tcs@np.abs(c)
vh=v[uf<TH]; mh=np.maximum(E0-vh,0); hc=(2*a**3/(3*np.pi))*np.sum(uf[uf<TH]**2*mh*np.gradient(uf)[uf<TH]) if TH>0 else 0
print('hole TH=%g: min Phi on hole %.4e, hole cost %.3e (effective margin %.3e)'%(TH,vh.min() if TH>0 else 0,hc,E0-hc))
print('a %s E0 %.2e T %g atoms %d: fine-min %.4e at u=%.3f tail %.4e nnz %d sum|c| %.0f c_odd %.4g it %d'%(
    sys.argv[1],E0,T,n,v.min(),uf[v.argmin()],tv,(np.abs(c)>1e-10).sum(),np.abs(ct).sum(),ct[-1],it),flush=True)
json.dump({'a':sys.argv[1],'T':T,'K':K,'pps':[x for x,_ in pps],'atoms':[[at[0],at[1],float(x)] for at,x in zip(atoms,ct[:-1])],
  'c_odd':float(ct[-1]),'d':0.0,'min':float(v[uf>=TH].min()),'tail':float(tv),'TH':TH,'holecost':float(hc)},open(out,'w'))
