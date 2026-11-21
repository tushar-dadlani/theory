# Almost-periodic returns of q(u)/q(0) (d = 1), zero side, assuming the first 3000 zeros (numeric; under RH q is
# Bohr almost periodic with sum |coeff| < inf, so limsup q(u)/q(0) = 1).  usage: apscan.py U K step
import sys, numpy as np
from scipy.optimize import minimize_scalar
U=float(sys.argv[1]); K=int(sys.argv[2]); st=float(sys.argv[3])
z=np.load('/home/dev/pureport/port308/weil/m16/h1/zeros.npy'); H=16*np.sin(z/2)**4/z**4; S=H.sum(); w=H/S
zk=z[:K]; wk=w[:K]
SG=float(sys.argv[4]) if len(sys.argv)>4 else 1.0
def full(u): return SG*np.sum(w*np.cos(z*u))
best=-1; rec=[]   # record maxima (coarse) with u
lo=1.0; CH=2_000_000
cands=[]
while lo<U:
    us=lo+st*np.arange(CH); us=us[us<U]
    v=np.zeros(len(us))
    for a,b in zip(zk,wk): v+=b*np.cos(a*us)
    v*=SG
    # keep chunk maximum and all points exceeding current best-0.02
    i=np.argmax(v)
    if v[i]>best-0.01:
        m=np.nonzero(v>best-0.01)[0]
        for j in m[np.argsort(-v[m])][:50]: cands.append((v[j],us[j]))
        best=max(best,v[i])
    lo=us[-1]+st
# refine candidates with all zeros
out=[]
for vc,uc in cands:
    r=minimize_scalar(lambda u:-full(u),bounds=(uc-st,uc+st),method='bounded',options={'xatol':1e-9})
    out.append((r.x,-r.fun))
out.sort()
recs=[]; b=-1
for u,v in out:
    if v>b: b=v; recs.append((u,v))
print('K',K,'step',st,'U',U)
for u,v in recs: print('record u=%.4f  sign*q/q0=%.6f  margin=%.3e'%(u,v,1-v))
