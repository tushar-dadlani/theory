import sys, numpy as np
sys.path.insert(0,'.')
from lp3 import *
a=0.3; T=float(sys.argv[1])
cfgs=[(12,3,10,10,0.25),(12,4,10,12,0.25),(12,3,12,12,0.5),(12,4,12,12,0.5),(10,4,12,14,0.25),(12,4,14,14,0.25),(12,5,12,12,0.25),(16,4,15,15,0.25)]
for nb,nwb,nw,wh,bl in cfgs:
    atoms=[(b,0.0) for b in np.geomspace(0.25,256,nb)]
    atoms+=[(b,w) for b in np.geomspace(bl,4,nwb) for w in np.linspace(wh/nw,wh,nw)]
    res=run(a,atoms,T,N=40000)
    if res is None: print(nb,nwb,nw,wh,bl,'fail',flush=True); continue
    e,c=res; v,um,tv=fine(a,atoms,c,T)
    ce=np.abs(c[:nb]).sum(); cp=np.abs(c[nb:]).sum()
    print(nb,nwb,nw,wh,bl,len(atoms),'eps %.5f fine %.5f at %.2f tail %.5f sum|c| exp %.0f pairs %.0f'%(e,v,um,tv,ce,cp),flush=True)
