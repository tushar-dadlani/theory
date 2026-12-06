"""Split BSDp5E<p>b0.lean (from split_b.py) once more, for build time: b0 keeps the constants and the
upper table U<p> with its checks; the new b1 has the lower table L<p>, its checks and tabs<p>.
BSDp5E<p>b is re-pointed to import b1.  usage: split_b0.py p dir"""
import sys
p=int(sys.argv[1]); d=sys.argv[2]
s=open(f"{d}/BSDp5E{p}b0.lean").read()
lo_hdr="set_option maxRecDepth 100000 in\n/-- The lower table"
i0=s.index(lo_hdr); i1=s.index(f"def U{p} : List Q",i0)
Ldef=s[i0:i1]
s=s[:i0]+s[i1:]
Lline=f"def L{p} : List Q := L{p}n.map qD{p}\n"
assert Lline in s; s=s.replace(Lline,"")
tl="set_option maxRecDepth 100000 in\ntheorem tL"+str(p)+"_0"
j=s.index(tl)
endns="end TDLean.Millennium.BSD.MCx"
k=s.index(endns)
tail=s[j:k]
guard=s[k:]
b0=s[:j]+endns+f"""

/-- info: 'TDLean.Millennium.BSD.MCx.tU{p}__all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tU{p}__all
"""
b0=b0.replace("and the tables\n  `U%d`, `L%d` of `BSDp5Gen4.Tabs`** (`tabs%d`;"%(p,p,p),"and the upper table\n  `U%d` of `BSDp5Gen4.Tabs`** (`L%d` and `tabs%d` in `BSDp5E%db1`;"%(p,p,p,p))
b1=f"""/-
  TDLean.Millennium.BSDp5E{p}b1 -- **BSD rank 1 for `y² = x³ − {p*p}x`: the lower table `L{p}` of
  `BSDp5Gen4.Tabs` and `tabs{p}`** (split from `BSDp5E{p}b0` for build time).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E{p}b0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

"""+Ldef+Lline+"\n"+tail+guard
open(f"{d}/BSDp5E{p}b0.lean","w").write(b0)
open(f"{d}/BSDp5E{p}b1.lean","w").write(b1)
b=open(f"{d}/BSDp5E{p}b.lean").read()
b=b.replace(f"import TDLean.Millennium.BSDp5E{p}b0\n",f"import TDLean.Millennium.BSDp5E{p}b1\n")
b=b.replace(f"in `BSDp5E{p}b0`,",f"in `BSDp5E{p}b0`, `BSDp5E{p}b1`,")
open(f"{d}/BSDp5E{p}b.lean","w").write(b)
