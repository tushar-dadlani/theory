import sys; sys.path.insert(0,'.')
from lpl import *
a=float(sys.argv[1])
for K in [639]:
  for T in [240,400]:
    for nb,lo,hi in [(24,1,512),(40,0.5,1024)]:
        betas=np.geomspace(lo,hi,nb)
        e,v,tv,c=run(a,betas,T,K=K,N=100000)
        print(K,T,nb,lo,hi,'eps %.5f fine %.5f tail %.5f sum|c| %.1f'%(e,v,tv,np.abs(c).sum()),flush=True)
