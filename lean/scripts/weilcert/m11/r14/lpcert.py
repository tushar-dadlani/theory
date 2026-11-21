"""Stage 1: LP in Lean form with rational betas; rationalise c; report true min. Writes cert json."""
import sys, json, numpy as np
from fractions import Fraction as F
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/r14')
from lpl import *
a=F(sys.argv[1]); T=int(sys.argv[2]); K=int(sys.argv[3]); nb=int(sys.argv[4]); lo=float(sys.argv[5]); hi=float(sys.argv[6])
eta=float(sys.argv[7]) if len(sys.argv)>7 else 1e-6
out=sys.argv[8] if len(sys.argv)>8 else None
bs=[F(x).limit_denominator(64) if x<4 else F(round(x)) for x in np.geomspace(lo,hi,nb)]
bs=sorted(set(bs)); betas=np.array([float(b) for b in bs])
e,v,tv,c=run(float(a),betas,T,K=K,eta=eta)
print('LP eps %.5f fine %.5f tail %.5f sum|c| %.1f'%(e,v,tv,np.abs(c).sum()))
cq=[F(round(x*10000),10000) for x in c]
cf=np.array([float(x) for x in cq])
uf=np.linspace(0,T,800000)
vr=(base(uf,float(a),K)+atoms(uf,float(a),betas)@cf).min(); tvr=tailbase(T,float(a),K)-tailcoef(T,betas)@np.abs(cf)
print('rational: fine %.5f tail %.5f'%(vr,tvr))
if out: json.dump({'a':str(a),'T':T,'K':K,'betas':[str(b) for b in bs],'c':[str(x) for x in cq],'fine':vr,'tail':tvr},open(out,'w'))
