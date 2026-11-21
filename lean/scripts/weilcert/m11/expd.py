import numpy as np, sys
from expc import run
a=float(sys.argv[1]); primes=len(sys.argv)>2
for nb,nw,W,bmin in [(12,8,24,0.25),(14,8,16,0.1),(10,12,36,0.5),(14,10,24,0.2)]:
    bs=np.geomspace(bmin,256,nb); ws=np.linspace(0,W,nw)
    pars=[(b,w) for b in bs for w in ws]
    try: print(a,nb,nw,W,bmin,run(a,pars,primes=primes),flush=True)
    except Exception as e: print('fail',e)
