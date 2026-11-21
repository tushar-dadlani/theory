import sys; sys.path.insert(0,'.')
from lpl import *
a=float(eval(sys.argv[1]))
for K in [319,1279]:
  for T in [120,240]:
    for nb,lo,hi in [(16,0.25,256),(24,0.125,512),(32,0.125,1024)]:
        betas=np.geomspace(lo,hi,nb)
        e,v,tv,c=run(a,betas,T,K=K)
        print(K,T,nb,lo,hi,'eps %.5f fine %.5f tail %.5f sum|c| %.1f'%(e,v,tv,np.abs(c).sum()),flush=True)
