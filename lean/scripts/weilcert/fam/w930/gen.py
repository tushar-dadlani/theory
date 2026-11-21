import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
from fractions import Fraction as F
import math
from cert import bareiss_psd
S=10**15
m=F(5,10**4)
w0=(F(1061508630000,S)-m,F(1061508700000,S)-m)
wh=(F(283719000000,S),F(283739000000,S))
w1=(F(-250297656030,S),F(-250297637385,S))
lo=[[w0[0],wh[0],w1[0]],[wh[0],w0[0],wh[0]],[w1[0],wh[0],w0[0]]]
hi=[[w0[1],wh[1],w1[1]],[wh[1],w0[1],wh[1]],[w1[1],wh[1],w0[1]]]
k=3; D=10**12
mid=[[(lo[i][j]+hi[i][j])/2 for j in range(k)] for i in range(k)]
K=[[round(D*mid[i][j]) for j in range(k)] for i in range(k)]
rho=[[math.ceil(max(K[i][j]-D*lo[i][j], D*hi[i][j]-K[i][j])) for j in range(k)] for i in range(k)]
rho=[[max(rho[i][j],rho[j][i]) for j in range(k)] for i in range(k)]
d=max(sum(r) for r in rho)
ok=bareiss_psd([[K[i][j]-(d if i==j else 0) for j in range(k)] for i in range(k)])
print(ok,K,rho,d)
def qf(x):
    x=F(x); return f"(PureReal.Q.frac ({x.numerator}) {x.denominator-1})"
def zf(n): return f"⟨{n},0⟩" if n>=0 else f"⟨0,{-n}⟩"
L=lambda M,f: "["+", ".join("["+", ".join(f(x) for x in r)+"]" for r in M)+"]"
open('data.lean','w').write(
f"def g3Lo : List (List PureReal.Q) := {L(lo,qf)}\ndef g3Hi : List (List PureReal.Q) := {L(hi,qf)}\n"
f"def g3K : List (List PureReal.Z) := {L(K,zf)}\ndef g3Rho : List (List PureReal.Z) := {L(rho,zf)}\n"
f"-- D = {D}, d = {d}\n")
# the six box bounds as Q.frac literals
for nm,(a,b) in [('0',w0),('h',wh),('1',w1)]: print(nm, qf(a), qf(b))
