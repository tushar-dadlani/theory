# odd-sector lambda_min of W_inf + W_2 (no prime 3) vs full, to see when 3 is needed in the odd class. usage: eigs2.py k a,..
import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m16')
import numpy as np
from scipy.linalg import toeplitz, eigh
from fcols import cols
k=int(sys.argv[1])
for a in [float(x) for x in sys.argv[2].split(',')]:
    d=2*a/(k+1); o=cols(d,k); M=toeplitz(o['M']); h=k//2
    Bo=np.zeros((k,h))
    for j in range(h): Bo[j,j]=1; Bo[k-1-j,j]=-1
    def lo(c): return eigh(Bo.T@toeplitz(c)@Bo,Bo.T@M@Bo,eigvals_only=True)[0]
    c2=o['inf']+sum(v for n,v in o['pp'].items() if n in (2,4,8,16))
    cf=o['inf']+sum(o['pp'].values())
    print('a %.3f odd: W_inf+W_2 %.3e | full %.3e'%(a,lo(c2),lo(cf)),flush=True)
