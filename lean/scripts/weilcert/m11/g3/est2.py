import sys, json, numpy as np
sys.path.insert(0,'.')
from lp3 import *
cj=json.load(open(sys.argv[1])); eps=float(eval(sys.argv[2])); infl=float(sys.argv[3]) if len(sys.argv)>3 else 4.0
a=float(eval(cj['a'])); T=cj['T']; K=cj['K']
atoms=[(float(eval(b)),0.0) for b,c in cj['exp']]+[(float(eval(b)),float(eval(w))) for b,w,c in cj['pairs']]
c=np.array([float(eval(x[-1])) for x in cj['exp']+cj['pairs']])
u=np.linspace(0,T,2000001); du=u[1]-u[0]
v=base(u,a,K)+np.array([atomv(u,a,at) for at in atoms]).T@c
d1=np.gradient(v,du); d2=np.gradient(d1,du)
# local max |phi''| over window ~0.05
from scipy.ndimage import maximum_filter1d
M2=maximum_filter1d(np.abs(d2),size=int(0.05/du)+1)*infl
slack=v-eps
# second order: h*max(0,-d1)+M2/2 h^2 <= slack
neg=np.maximum(0,-d1)
h2=np.where(M2>0,(-neg+np.sqrt(neg**2+2*M2*slack))/np.maximum(M2,1e-12),1.0)
h2=np.minimum(h2,0.5)
print('min slack',slack.min(),'second-order intervals ~',np.sum(du/h2))
for lo,hi in [(0,2),(2,10),(10,50),(50,340)]:
    m=(u>=lo)&(u<hi); print(lo,hi,'n2',round(np.sum(du/h2[m])),'min h',h2[m].min(), 'max|d1|',np.abs(d1[m]).max(),'max|d2|',np.abs(d2[m]).max())
