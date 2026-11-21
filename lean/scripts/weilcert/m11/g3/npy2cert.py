import sys, json, numpy as np
from fractions import Fraction as F
sys.path.insert(0,'.')
from lp3 import atomv, base, tailc, tailbase
arr=np.load(sys.argv[1]); a=F(sys.argv[2]); T=340; K=639; den=int(sys.argv[4]) if len(sys.argv)>4 else 10**6
def rat(x): return F(x).limit_denominator(64) if x<4 else F(round(x))
exp=[];pairs=[];atoms=[];cs=[]
for b,w,c in arr:
    cq=F(round(c*den),den)
    if cq==0: continue
    bq=rat(b); wq=F(w).limit_denominator(16)
    atoms.append((float(bq),float(wq))); cs.append(float(cq))
    if w==0: exp.append([str(bq),str(cq)])
    else: pairs.append([str(bq),str(wq),str(cq)])
uf=np.unique(np.concatenate([np.linspace(0,T,600000),np.linspace(0,20,200000)]))
v=base(uf,float(a),K)+np.array([atomv(uf,float(a),at) for at in atoms]).T@np.array(cs)
tv=tailbase(T,float(a),K)-np.array([tailc(T,*at) for at in atoms])@np.abs(np.array(cs))
print('rational: fine min %.6f at %.3f tail %.6f exp %d pairs %d'%(v.min(),uf[v.argmin()],tv,len(exp),len(pairs)))
json.dump({'a':str(a),'T':T,'K':K,'exp':exp,'pairs':pairs,'fine':v.min(),'tail':tv},open(sys.argv[3],'w'))
