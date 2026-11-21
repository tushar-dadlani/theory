"""LP + rationalise a generation-3 certificate. usage: mkcert3.py a T K nb nwb nw wh bl out.json [cden]"""
import sys, json, numpy as np
from fractions import Fraction as F
sys.path.insert(0,'.')
from lp3 import *
a=F(sys.argv[1]); T=int(sys.argv[2]); K=int(sys.argv[3]); nb,nwb,nw=map(int,sys.argv[4:7]); wh=float(sys.argv[7]); bl=float(sys.argv[8]); out=sys.argv[9]
cden=int(sys.argv[10]) if len(sys.argv)>10 else 10000
def rat(x): return F(x).limit_denominator(64) if x<4 else F(round(x))
bs=sorted(set(rat(x) for x in np.geomspace(0.25,256,nb)))
pb=sorted(set(rat(x) for x in np.geomspace(bl,4,nwb)))
ws=sorted(set(F(x).limit_denominator(16) for x in np.linspace(wh/nw,wh,nw)))
atoms=[(float(b),0.0) for b in bs]+[(float(b),float(w)) for b in pb for w in ws]
ratoms=[(b,F(0)) for b in bs]+[(b,w) for b in pb for w in ws]
e,c=run(float(a),atoms,T,K=K,N=60000)
print('LP eps %.5f'%e, len(atoms))
cq=[F(round(x*cden),cden) for x in c]
cf=np.array([float(x) for x in cq])
v,um,tv=fine(float(a),atoms,cf,T,K=K,N=800000)
print('rational: fine %.6f at %.3f tail %.6f'%(v,um,tv))
exp=[[str(b),str(cc)] for (b,w),cc in zip(ratoms,cq) if w==0 and cc!=0]
pairs=[[str(b),str(w),str(cc)] for (b,w),cc in zip(ratoms,cq) if w!=0 and cc!=0]
json.dump({'a':str(a),'T':T,'K':K,'exp':exp,'pairs':pairs,'fine':v,'tail':tv},open(out,'w'))
print('exp',len(exp),'pairs',len(pairs))
