import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
import famw, numpy as np
from fractions import Fraction as Fr
from mpmath import mp
mp.dps=30
def meshL(k):  # cos((k+2)z) h
    return [(k,Fr(1,2)),(k+1,-2),(k+2,3),(k+3,-2),(k+4,Fr(1,2))]
specs={0:(6,[(1,-4),(2,1)]),1:(-4,[(1,Fr(7,2)),(2,-2),(3,Fr(1,2))])}
for k in range(4): specs[k+2]=(-2*sum(c for _,c in meshL(k)), meshL(k))
vals=[]
for m,(c0,L) in specs.items():
    L2=[(l,c) for l,c in L if l>0]
    c0b=c0+2*sum(c for l,c in L if l==0)
    r=famw.closed_lean(c0b,L2)
    vals.append(float(r['W']))
    print(m,c0,L2, 'W=%.15e check=%.15e nmax=%d G=%s pole=%.6e psi=%.6e pr=%.6e'%(r['W'],r['W_check'],r['nmax'],mp.nstr(r['G'],12),r['wPole'],r['wPsi'],r['primes']))
from scipy.linalg import toeplitz, eigvalsh
for N in (2,3,4,5,6):
    print(N, eigvalsh(toeplitz(vals[:N])))
