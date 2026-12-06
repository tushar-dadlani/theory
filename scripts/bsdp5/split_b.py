"""Split a generated BSDp5E<p>b.lean into BSDp5E<p>b0.lean (constants, tables U/L and their
`decide +kernel` checks, `tabs<p>`) and BSDp5E<p>b.lean (`Cc<p>_ge` and the final theorems).
usage: split_b.py p dir [tabs_axioms]"""
import sys
p=int(sys.argv[1]); d=sys.argv[2]
ax=sys.argv[3] if len(sys.argv)>3 else "[propext, Quot.sound]"
s=open(f"{d}/BSDp5E{p}b.lean").read()
assert f"import TDLean.Millennium.BSDp5E{p}b0" not in s
cut="set_option maxRecDepth 100000 in\n/-- **The rational check**"
head,rest=s.split(cut,1)
comment,body=head.split("-/\n",1)
body=body.replace(f"import TDLean.Millennium.BSDp5E{p}a\n","")
opens="\nnamespace TDLean.Millennium.BSD.MCx\n\nopen TDLean.Constructive TDLean.Constructive.Cx Q\n\n"
b0=f"""/-
  TDLean.Millennium.BSDp5E{p}b0 -- **BSD rank 1 for `y² = x³ − {p*p}x`: the constants `r`, `e₀` and the tables
  `U{p}`, `L{p}` of `BSDp5Gen4.Tabs`** (`tabs{p}`; split from `BSDp5E{p}b` for build memory).
  Nothing here uses `Classical.choice`.
-/
"""+body+f"""end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.tabs{p}' depends on axioms: {ax} -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tabs{p}
"""
b=comment.replace("(`BSDp5Gen4.Tabs`,","(`BSDp5Gen4.Tabs`, in `BSDp5E%db0`,"%p)+"-/\n"+f"import TDLean.Millennium.BSDp5E{p}b0\nimport TDLean.Millennium.BSDp5E{p}a\n"+opens+cut+rest
open(f"{d}/BSDp5E{p}b0.lean","w").write(b0)
open(f"{d}/BSDp5E{p}b.lean","w").write(b)
