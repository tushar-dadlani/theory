from fractions import Fraction as F
bp=[F(l) for l in open('bp.txt').read().split()]
n=len(bp)-1
def q(x):
    if x==0: return "(0 : Q)"
    return f"⟨{x.numerator}, {x.denominator}, by decide⟩"
chunks=[]
i=0
while 20*i<n:
    a=20*i; b=min(20*i+20,n); chunks.append((a,b)); i+=1
print('chunks',len(chunks))
per=30; mods=[]
for m in range(0,len(chunks),per):
    idx=m//per+1; name=f"CxWeilP15C{idx}"; mods.append(name)
    body=[]
    for ci in range(m,min(m+per,len(chunks))):
        a,b=chunks[ci]
        body.append(f"theorem p15ck{ci} : pxChkL p15D 1048575 [{', '.join(q(x) for x in bp[a:b+1])}] = true := by decide +kernel\n")
    hdr=f"""/-
  TDLean.Constructive.{name} -- **W94{2+idx}: interval checks {m*20}–{min((m+per)*20,n)} of the rung `a = 1/5`** (move 11).

  Each theorem is one kernel evaluation of `Cx.pxChkL` on twenty consecutive intervals of the cover of `[0, 60]`
  (breakpoints from `/home/dev/pureport/port308/weil/m11/p15/gen.py`, the exact Python mirror `mirror.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilP15

namespace TDLean.Constructive

open Q

set_option Elab.async false

namespace Cx

"""
    open(f'/shared/repos/theory/lean/TDLean/Constructive/{name}.lean','w').write(hdr+"\n".join(body)+"\nend Cx\n\nend TDLean.Constructive\n")
# chain for Fin
lines=[]
last=len(chunks)-1
for ci in range(last,-1,-1):
    a,b=chunks[ci]
    nxt = f"p15_cov{ci+1} u h" if ci<last else "px_tail p15_good p15_tail (R.le_trans (R.ofQ_le (by decide)) h)"
    tl=", ".join(q(x) for x in bp[a+1:b+1])
    lines.append(f"theorem p15_cov{ci} (u : R) (hu : R.Le (R.ofQ {q(bp[a])}) u) : R.Le (R.ofQ p15D.ε) (pxR p15D.a p15D.K p15D.L u) :=\n  px_cover p15_good 1048575 [{tl}] {q(bp[a])} p15ck{ci} u hu (fun h => {nxt})\n")
open('chain.lean','w').write("\n".join(lines))
open('mods.txt','w').write("\n".join(mods))
print(mods)
