import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
from fractions import Fraction as F
import math
from cert import bareiss_psd
S=10**15
w0=(F(1061508662758,S),F(1061508668759,S))
w1=(F(-250297656030,S),F(-250297637385,S))
lo=[[w0[0],w1[0]],[w1[0],w0[0]]]; hi=[[w0[1],w1[1]],[w1[1],w0[1]]]
k=2; D=10**12
mid=[[(lo[i][j]+hi[i][j])/2 for j in range(k)] for i in range(k)]
K=[[round(D*mid[i][j]) for j in range(k)] for i in range(k)]
rho=[[math.ceil(max(K[i][j]-D*lo[i][j], D*hi[i][j]-K[i][j])) for j in range(k)] for i in range(k)]
rho=[[max(rho[i][j],rho[j][i]) for j in range(k)] for i in range(k)]
d=max(sum(r) for r in rho)
ok=bareiss_psd([[K[i][j]-(d if i==j else 0) for j in range(k)] for i in range(k)])
print(ok,K,rho,d)
def qf(x):  # PureReal Q.frac literal
    x=F(x); return f"(Q.frac ({x.numerator}) {x.denominator-1})"
def zf(n): return f"⟨{n},0⟩" if n>=0 else f"⟨0,{-n}⟩"
L=lambda M,f: "["+", ".join("["+", ".join(f(x) for x in r)+"]" for r in M)+"]"
open('/home/dev/pureport/port308/weil/fam/w921/data.lean','w').write(
f"def g2Lo : List (List PureReal.Q) := {L(lo,qf)}\ndef g2Hi : List (List PureReal.Q) := {L(hi,qf)}\n"
f"def g2K : List (List PureReal.Z) := {L(K,zf)}\ndef g2Rho : List (List PureReal.Z) := {L(rho,zf)}\n"
f"-- D = {D}, d = {d}\n")
