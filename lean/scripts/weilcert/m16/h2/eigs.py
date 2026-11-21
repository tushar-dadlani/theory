# Move 16 H2: lambda_min of the full Weil form on PWL(a) in the even, odd and mean-zero (f^(0)=0) classes.
# hat basis of half-width d, k hats, a=(k+1)d/2; float64 columns from m16/fcols.py.  usage: eigs.py k a1,a2,...
import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m16')
import numpy as np
from scipy.linalg import toeplitz, eigh, null_space
from fcols import cols
k=int(sys.argv[1])
def tot(o,S=None):
    c=o['inf'].copy()
    for n,v in o['pp'].items():
        p=min(q for q in range(2,n+1) if n%q==0)
        if S is None or p in S: c=c+v
    return c
def lmin(Q,M,B):
    Qb=B.T@Q@B; Mb=B.T@M@B
    return eigh(Qb,Mb,eigvals_only=True)[:2]
for a in [float(x) for x in sys.argv[2].split(',')]:
    d=2*a/(k+1); o=cols(d,k)
    Q=toeplitz(tot(o)); M=toeplitz(o['M']); h=k//2
    Be=np.zeros((k,h+1)); Bo=np.zeros((k,h))
    for j in range(h+1): Be[j,j]=1; Be[k-1-j,j]=1
    for j in range(h): Bo[j,j]=1; Bo[k-1-j,j]=-1
    Bz=null_space(np.ones((1,k)))            # sum c_j = 0  <=>  int f = 0
    Bze=null_space(np.ones((1,h+1))@Be.T@Be*0+ (np.ones(k)@Be)[None,:]); Bze=Be@Bze   # even and mean zero
    e=lmin(Q,M,Be); od=lmin(Q,M,Bo); z=lmin(Q,M,Bz); ze=lmin(Q,M,Bze)
    print('a %.4f d %.5f pp %s | even %.4e (%.3e) | odd %.4e (%.3e) | meanzero %.4e | even&mz %.4e | odd/even %.1f'%(
        a,d,sorted(o['pp']),e[0],e[1],od[0],od[1],z[0],ze[0],od[0]/e[0]),flush=True)
