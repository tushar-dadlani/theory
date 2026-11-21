"""Move 16 H2: dual certificate LP for the mean-zero / odd class (Lean form of generation 4 plus prime 3).
Phi(u) = base(u) - sum_{p^k, log p^k < 2a} 2 Lam n^{-1/2} cos(u log n) + sum c_j atom_j(u)
         + c0 * (-sin(2au)/u)          [free sign: pairs with |f^(0)|^2 = 0]
         + d  * (-S''(u)/2), d >= 0    [nu = -x^2 on |x|<=2a: <g,nu> = 2(int x f)^2 >= 0 when int f = 0]
maximise eps with Phi >= eps on [0,T] (cutting planes) and a crude tail bound for u >= T.
usage: lp_odd.py a T pairbetas wmax wstep mode(full|odd|oddq) [out.json]"""
import sys, json, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from lp3 import atomv, tailc, base, tailbase
from scipy.optimize import linprog
from fractions import Fraction as Fr
a=float(Fr(sys.argv[1])); T=float(sys.argv[2]); pb=[float(Fr(x)) for x in sys.argv[3].split(',')]
wmax=float(sys.argv[4]); wst=float(sys.argv[5]); mode=sys.argv[6]; out=sys.argv[7] if len(sys.argv)>7 else None
K=639; b2=2*a
def vm(N):
    lam=np.zeros(N+1); s=np.ones(N+1,bool); s[:2]=False
    for p in range(2,N+1):
        if s[p]:
            s[2*p::p]=False; q=p
            while q<=N: lam[q]=np.log(p); q*=p
    return lam
lam=vm(int(np.exp(b2))+2); pps=[(n,lam[n]) for n in range(2,len(lam)) if lam[n] and np.log(n)<b2]
def basep(u):
    v=base(u,a,K)
    for n,L in pps: v=v-2*L/np.sqrt(n)*np.cos(u*np.log(n))
    return v
def oddat(u):
    u=np.asarray(u,float); r=np.empty_like(u); z=np.abs(u)<1e-8; r[~z]=-np.sin(b2*u[~z])/u[~z]; r[z]=-b2; return r
def s2at(u):   # -S''(u)/2, S(u)=2 sin(bu)/u
    u=np.asarray(u,float); b=b2; r=np.empty_like(u); z=np.abs(u)<1e-3; x=u[~z]
    r[~z]=-(-b*b*np.sin(b*x)/x-2*b*np.cos(b*x)/x**2+2*np.sin(b*x)/x**3)
    y=u[z]; r[z]=b**3/3-b**5*y*y/10   # series
    return r
atoms=[(b,0.0) for b in [2.0**k for k in range(-2,9)]]+[(b,w) for b in pb for w in np.arange(wst,wmax+1e-9,wst)]
cols=[np.array(atomv(np.array([0.0]),a,at)) for at in atoms]
uf=np.unique(np.concatenate([np.linspace(0,T,int(T*200)),np.linspace(0,30,60000)]))
Af=np.array([atomv(uf,a,at) for at in atoms]).T; tc=np.array([tailc(T,*at) for at in atoms])
free=[]; ones=[]
if mode in('odd','oddq'):
    Af=np.hstack([Af,oddat(uf)[:,None]]); tc=np.append(tc,1/T); free.append(Af.shape[1]-1)
if mode=='oddq':
    Af=np.hstack([Af,s2at(uf)[:,None]]); tc=np.append(tc,b2*b2/T+2*b2/T**2+2/T**3); ones.append(Af.shape[1]-1)
bf=basep(uf); tb=tailbase(T,a,K)-sum(2*L/np.sqrt(n) for n,L in pps)
sc=np.abs(Af).max(0); sc[sc==0]=1; Af=Af/sc; tcs=tc/sc
n=Af.shape[1]; idx=np.unique(np.linspace(0,len(uf)-1,6000).astype(int))
# vars: cp(n) cm(n) eps ; for 'ones' columns cm fixed to 0
eta=1e-9
for it in range(25):
    A=Af[idx]
    Aub=np.vstack([np.hstack([-A,A,np.ones((len(idx),1))]),np.concatenate([tcs,tcs,[1]])[None,:]])
    bub=np.concatenate([bf[idx],[tb]])
    bnds=[(0,1e5)]*n+[(0,0) if j in ones else (0,1e5) for j in range(n)]+[(None,1)]
    r=None
    for meth in ['highs-ds','highs-ipm','highs']:
        r=linprog(np.concatenate([eta*np.ones(2*n),[-1]]),A_ub=Aub,b_ub=bub,bounds=bnds,method=meth)
        if r.x is not None and r.status==0: break
    if r.x is None: print('LP fail',r.message); sys.exit(1)
    c=r.x[:n]-r.x[n:2*n]; v=bf+Af@c; e=r.x[-1]
    if v.min()>=e-1e-9: break
    idx=np.unique(np.concatenate([idx,np.argsort(v)[:400]]))
tv=tb-tcs@np.abs(c); ct=c/sc
print('a %.4f mode %s T %g atoms %d  eps_LP %.4e fine-min %.4e at u=%.3f tail %.4e nnz %d sum|c| %.0f c_odd %s d %s'%(
    a,mode,T,n,e,v.min(),uf[v.argmin()],tv,(np.abs(c)>1e-9).sum(),np.abs(ct).sum(),
    ('%.4g'%ct[free[0]]) if free else '-',('%.4g'%ct[ones[0]]) if ones else '-'),flush=True)
if out: json.dump({'a':sys.argv[1],'T':T,'K':K,'mode':mode,'pps':[int(x) for x,_ in pps],'atoms':[[at[0],at[1],float(x)] for at,x in zip(atoms,ct)],
  'c_odd':float(ct[free[0]]) if free else 0.0,'d':float(ct[ones[0]]) if ones else 0.0,'min':float(v.min()),'tail':float(tv)},open(out,'w'))
