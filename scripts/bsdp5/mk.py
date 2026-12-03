import sys, math
from fractions import Fraction as F
import gen3_files
class D(dict):
    def __missing__(self,k): return "".join("₀₁₂₃₄₅₆₇₈₉"[int(c)] for c in str(k))
gen3_files.names=D()
import gen4_files, gen4
gen4_files.names=gen3_files.names
p=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); e0=F(sys.argv[4]); k=int(sys.argv[5])
N0=int(sys.argv[6]); T=int(sys.argv[7]); Mb=int(sys.argv[8]); outdir=sys.argv[9]
B=int(sys.argv[10]) if len(sys.argv)>10 else 100
Ba=int(sys.argv[11]) if len(sys.argv)>11 else 16
r=F(a,a+b+1)
assert r > math.exp(-1.1106/p) and e0 < math.exp(-1.1108/p)
assert 90033*p <= 100000*(N0+2)
C,Lw,U,L,tb=gen4.Cc4(p,a,b,e0,k,N0,N0)
print("Cc4",float(C)); assert C>=T
I=(N0+1+3)//4
assert 4*I < (Mb+1)**2
sa=gen3_files.gen_a(p,tb,I,Mb,B=Ba).replace("`jₙ` is the shift of `BSDp5Gen3.hd3`","`jₙ` unused here")
sb=gen4_files.gen_b(p,a,b,e0,k,N0,T,float(C),U,L,B=B).replace("Cc%d_ge' does not depend on any axioms"%p,"Cc%d_ge' depends on axioms: [propext]"%p)
open(f"{outdir}/BSDp5E{p}a.lean","w").write(sa)
open(f"{outdir}/BSDp5E{p}b.lean","w").write(sb)
print("I",I,"rows",len(tb))
