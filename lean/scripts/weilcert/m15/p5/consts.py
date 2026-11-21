from fractions import Fraction as Fr
from math import factorial as f
L0=[(Fr(2),1,0,Fr(1,2)),(Fr(-2),-1,0,Fr(0))]
def dl(L):
    out=[]
    for q,s,d,a in L:
        out.append((q*s*a,s,d,a)); out.append((-q*s,s,d+1,a+1))
    return out
KB=lambda d: 6*(2**d*f(d+1))
KR=lambda d: 8*(25*(2**d*f(d+1))+15*(2**(d+1)*f(d+2))+2*(2**(d+2)*f(d+3)))
Ls=[L0]
for k in range(6): Ls.append(dl(Ls[-1]))
import math
for k,L in enumerate(Ls):
    sb=sum(abs(q)*KB(d) for q,s,d,a in L); sr=sum(abs(q)*KR(d) for q,s,d,a in L)
    print(k,len(L),"SB",math.ceil(sb),"SR",math.ceil(sr),"maxa",max(a for *_,a in L),"maxd",max(d for _,_,d,_ in L))
