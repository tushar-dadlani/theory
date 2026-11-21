import sys, numpy as np
sys.path.insert(0,'.')
from lp3 import *
T=340.0
for a in [float(x) for x in sys.argv[1].split(',')]:
    for nb,nwb,nw,wh in [(16,6,30,30),(16,8,40,40),(20,10,50,50)]:
        atoms=[(b,0.0) for b in np.geomspace(0.25,256,nb)]
        atoms+=[(b,w) for b in np.geomspace(0.25,4,nwb) for w in np.linspace(wh/nw,wh,nw)]
        res=run(a,atoms,T,N=50000)
        if res is None: print(a,len(atoms),'fail',flush=True); continue
        e,c=res; v,um,tv=fine(a,atoms,c,T)
        print('a %.4f atoms %d eps %.6f fine %.6f at %.2f tail %.6f nnz %d'%(a,len(atoms),e,v,um,tv,(np.abs(c)>1e-6).sum()),flush=True)
