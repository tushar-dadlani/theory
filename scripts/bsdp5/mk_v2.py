"""Gen4 instance generator with the sign table split into a chain of modules
BSDp5E<p>a0 -> a1 -> ... -> a (the last one holds sgnL_all / hlow), then b.
usage: mk_v2.py p a b e0 k N0 T Mb outdir [blocks_per_module | n0,n1,...] [Ba=16] [B=100]"""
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
per=sys.argv[10] if len(sys.argv)>10 else "12"   # blocks per module, or a comma list of group sizes
Ba=int(sys.argv[11]) if len(sys.argv)>11 else 16
B=int(sys.argv[12]) if len(sys.argv)>12 else 100
r=F(a,a+b+1)
assert r > math.exp(-1.1106/p) and e0 < math.exp(-1.1108/p)
assert 90033*p <= 100000*(N0+2)
C,Lw,U,L,tb=gen4.Cc4(p,a,b,e0,k,N0,N0)
print("Cc4",float(C)); assert C>=T
I=(N0+1+3)//4
assert 4*I < (Mb+1)**2
sub=gen3_files.names[p]
sa=gen3_files.gen_a(p,tb,I,Mb,B=Ba).replace("`jₙ` is the shift of `BSDp5Gen3.hd3`","`jₙ` unused here")
# split sa: header/table part, block theorems, tail (sgnL_all .. end)
head,rest=sa.split("set_option maxRecDepth 100000 in\ntheorem sgnL0_",1)
rest="set_option maxRecDepth 100000 in\ntheorem sgnL0_"+rest
blk_part,tail=rest.split("\ntheorem sgnL_all",1)
tail="\ntheorem sgnL_all"+tail
blks=["set_option maxRecDepth 100000 in\n"+x for x in blk_part.split("set_option maxRecDepth 100000 in\n") if x.strip()]
nb=len(blks)
if "," in per:
    sz=[int(x) for x in per.split(",")]; assert sum(sz)==nb, (sz,nb)
    groups=[]; o=0
    for z in sz: groups.append(blks[o:o+z]); o+=z
else:
    per=int(per); groups=[blks[i:i+per] for i in range(0,nb,per)]
pre=head.split("import TDLean.Millennium.BSDp5Gen3",1)
hdr_comment=pre[0]; body=pre[1]   # body: namespace/open + tb def
tbdef=body.split("/-- The rows",1)[1]
tbdef="/-- The rows"+tbdef
opens="\nnamespace TDLean.Millennium.BSD.MCx\n\nopen TDLean.Constructive TDLean.Constructive.Cx Q\n\n"
names_=[f"BSDp5E{p}a{i}" for i in range(len(groups)-1)]+[f"BSDp5E{p}a"]
lastthm=lambda g: g[-1].split("theorem ",1)[1].split(" ",1)[0]
off=0
for gi,g in enumerate(groups):
    mod=names_[gi]; last=gi==len(groups)-1
    lo=off; off+=len(g)
    if gi==0:
        s=f"""/-
  TDLean.Millennium.{mod} -- **BSD rank 1 for `E{sub} : y² = x³ − {p*p}x`: the signed coefficient table
  `tb{p}` and the `sgnL` blocks {lo}–{off-1}** (of {nb}; the chain `BSDp5E{p}a0` → … → `BSDp5E{p}a` ends with
  `hlow{p}`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen3
"""+opens+tbdef
    else:
        s=f"""/-
  TDLean.Millennium.{mod} -- **BSD rank 1 for `E{sub} : y² = x³ − {p*p}x`: the `sgnL` blocks {lo}–{off-1}**
  (of {nb}; table `tb{p}` in `BSDp5E{p}a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.{names_[gi-1]}
"""+opens
    if last:
        s=hdr_comment.replace("used by the certificate (","used by the certificate (`tb%d` in `BSDp5E%da0`, blocks 0–%d in `BSDp5E%da0`–`%s`; "%(p,p,lo-1,p,names_[gi-1].replace("BSDp5E%d"%p,""))) + f"import TDLean.Millennium.{names_[gi-1]}\n"+opens if gi>0 else sa
        if gi>0:
            s+="".join(g)+tail
    else:
        s+="".join(g)+f"""
end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.{lastthm(g)}' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.{lastthm(g)}
"""
    open(f"{outdir}/{mod}.lean","w").write(s)
sb=gen4_files.gen_b(p,a,b,e0,k,N0,T,float(C),U,L,B=B).replace("Cc%d_ge' does not depend on any axioms"%p,"Cc%d_ge' depends on axioms: [propext]"%p)
for t in ("upper","lower"):
    sb=sb.replace(f"/-- The {t} table (numerators", f"set_option maxRecDepth 100000 in\n/-- The {t} table (numerators")
open(f"{outdir}/BSDp5E{p}b.lean","w").write(sb)
print("I",I,"rows",len(tb),"blocks",nb,"modules",names_+[f"BSDp5E{p}b"])
