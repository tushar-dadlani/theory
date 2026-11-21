"""Emit the Lean modules of one rung (fast checker, W952): parameters, block chunks, assembly.
usage: mkrung.py blocks.json PFX NAME WAVE0 PER_MODULE [test]
  PFX e.g. p14, NAME e.g. P14 (modules CxWeilP14, CxWeilP14B1.., CxWeilP14Fin), WAVE0 first wave number."""
import sys, json, math
from fractions import Fraction as F
B=json.load(open(sys.argv[1])); pfx=sys.argv[2]; NAME=sys.argv[3]; W0=int(sys.argv[4]); PER=int(sys.argv[5])
test=len(sys.argv)>6
D='/shared/repos/theory/lean/TDLean/Constructive/'
cj=B['cert']; a=F(cj['a'])
def q(x):
    x=F(x)
    return "(0 : Q)" if x==0 else f"(⟨{x.numerator}, {x.denominator}, by decide⟩ : Q)"
atoms=[(F(b),F(c)) for b,c in zip(cj['betas'],cj['c']) if F(c)!=0]
assert len(atoms)==len([c for c in cj['c'] if F(c)!=0])
blocks=[(F(xb),[F(p) for p in pts]) for xb,pts in B['blocks']]
for i in range(len(blocks)-1): assert blocks[i][1][-1]==blocks[i+1][0]
T=blocks[-1][1][-1]; assert T==F(cj['T']), T
n=len(blocks); k=2**20-1
eps=F(B['eps'])
hdr_par=f'''/-
  TDLean.Constructive.CxWeil{NAME} -- **W{W0}: the certificate data for the rung `a = {a}`** (move 11).

  Second-generation certificate (fast checker `Cx.pyChkB`, W952): support `a = {a}`, `K = {cj['K']}` Weierstrass terms
  (`K₀ = {B['K0']}` per interval), {len(atoms)} exponential extension atoms (`Cx.{pfx}X`, LP solution in the exact Lean form, coefficients
  rounded to `10⁻⁴`), margin `ε = {eps}`, cover of `[0, {T}]` in {n} blocks, tail `u ≥ {T}`. Parameters `Cx.{pfx}D`,
  `Cx.{pfx}G`; the block checks are in `Cx.CxWeil{NAME}B1`…, the assembly in `Cx.CxWeil{NAME}Fin`.
  Generator: `/home/dev/pureport/port308/weil/m11/r14/` (`lpcert.py`, `gen.py` with the exact mirror
  `../fast/mirror2.py`, `mkrung.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCut

namespace TDLean.Constructive

open Q

namespace Cx

abbrev {pfx}a : Q := {q(a)}
abbrev {pfx}lpi : Q := ⟨114473, 100000, by decide⟩

def {pfx}X : List WbX :=
  [{(","+chr(10)+"   ").join(f"⟨{q(-b)}, {math.ceil(1/b)}, {max(1,math.ceil(b))}, {q(c)}, by decide, by decide⟩" for b,c in atoms)}]

def {pfx}D : PxPar where
  a := {pfx}a
  K := {cj['K']}
  L := {pfx}X
  P := 40
  NT := {B['NT']}
  M := {B['M']}
  M' := {B['M']}
  eT := ⟨1, 2 ^ 40, by decide⟩
  eL := {q(B['eL'])}
  eH := {q(B['eH'])}
  c0L := -{pfx}lpi + -uQ + -(mq 3 * invSucc 3 * invSucc {cj['K']})
  ε := {q(eps)}

def {pfx}G : PyPar := ⟨{B['K0']}, {B.get('NR',16)}, {B.get('MR',1)}, ⟨1, 2 ^ 40, by decide⟩, {B['PB']}⟩

end Cx

end TDLean.Constructive
'''
def blkthm(i):
    xb,pts=blocks[i]
    return f"theorem {pfx}b{i} : pyChkB {pfx}D {pfx}G {k} {q(xb)} [{', '.join(q(p) for p in pts)}] = true := by decide +kernel\n"
if test:
    open(D+f'CxWeil{NAME}.lean','w').write(hdr_par)
    idx=[int(t) for t in sys.argv[6].split(',')]
    s=f"import TDLean.Constructive.CxWeil{NAME}\nset_option Elab.async false\nset_option profiler true\nset_option profiler.threshold 100\nnamespace TDLean.Constructive\nopen Q\nnamespace Cx\n"
    for i in idx: s+=blkthm(i)
    s+="end Cx\nend TDLean.Constructive\n"
    open(f'/home/dev/pureport/port308/weil/m11/r14/test_{pfx}.lean','w').write(s); sys.exit(0)
open(D+f'CxWeil{NAME}.lean','w').write(hdr_par)
mods=[]
for m in range((n+PER-1)//PER):
    lo,hi=m*PER,min(n,(m+1)*PER); W=W0+1+m; mn=f'CxWeil{NAME}B{m+1}'; mods.append(mn)
    s=f'''/-
  TDLean.Constructive.{mn} -- **W{W}: block checks {lo}–{hi-1} of the rung `a = {a}`** (move 11).

  Each theorem is one kernel evaluation of the fast block checker `Cx.pyChkB` (W952) on one block of the cover of
  `[0, {T}]` (blocks from `/home/dev/pureport/port308/weil/m11/r14/gen.py`, exact mirror `../fast/mirror2.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeil{NAME}

namespace TDLean.Constructive

open Q

set_option Elab.async false
set_option maxHeartbeats 0

namespace Cx

'''
    for i in range(lo,hi): s+=blkthm(i)+"\n"
    s+="end Cx\n\nend TDLean.Constructive\n"
    open(D+mn+'.lean','w').write(s)
Wf=W0+1+len(mods)
s=f'''/-
  TDLean.Constructive.CxWeil{NAME}Fin -- **W{Wf}: Weil positivity for every piecewise-linear test function supported in
  `[−{a}, {a}]`** (move 11, rung `a = {a}`).

  **`Cx.weil_pos_{NAME}`**: for every `f ∈ PWL ({a})` with sorted knots, `{eps}·∫_ℝ |f̂|² ≤ 2·Re W(f ∗ f̃)`;
  **`Cx.weil_nonneg_{NAME}`**: `Re W(f ∗ f̃) ≥ 0`; **`Cx.wcut_{pfx[1:]}`**: `WCut ({a})`, i.e. `a*_cert ≥ {a}`. The certificate
  `Cx.{pfx}C` (second generation, `Cx.PyCert`) has {n} blocks; **`Cx.{pfx}_chk`**: `pyCertChk ({a}) {pfx}C = true`, glued
  (`Cx.py_chkC_cons`) from the kernel-checked block theorems `Cx.{pfx}b0`–`{pfx}b{n-1}` ({', '.join(mods)}). Unconditional;
  a proved instance of the positivity RH predicts. RH stays open.

  Nothing here uses `Classical.choice`.
-/
''' + "".join(f"import TDLean.Constructive.{mn}\n" for mn in mods) + f'''
namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

'''
for i in range(n):
    s+=f"def {pfx}B{i} : List Q := [{', '.join(q(p) for p in blocks[i][1])}]\n"
s+=f"\ndef {pfx}S{n} : List (List Q) := []\n"
for i in range(n-1,-1,-1): s+=f"def {pfx}S{i} : List (List Q) := {pfx}B{i} :: {pfx}S{i+1}\n"
s+=f"\ntheorem {pfx}h{n} : pyChkC {pfx}D {pfx}G {k} {q(T)} {pfx}S{n} = true := rfl\n"
for i in range(n-1,-1,-1):
    s+=f"theorem {pfx}h{i} : pyChkC {pfx}D {pfx}G {k} {q(blocks[i][0])} {pfx}S{i} = true := py_chkC_cons {pfx}b{i} {pfx}h{i+1}\n"
s+=f'''
/-- **The certificate of the rung `{a}`** (second generation). -/
def {pfx}C : PyCert := ⟨{pfx}D, {pfx}G, 30, {pfx}lpi, {k}, {pfx}S0⟩

theorem {pfx}_side : (decide (Q.Le {pfx}a {pfx}C.D.a) && (decide (Q.Le {pfx}C.D.a {pfx}a) && (decide (Q.Lt 0 {pfx}C.D.ε) &&
    (pxGoodB {pfx}C.D {pfx}C.KE {pfx}C.lpiU && (pyGoodB {pfx}C.D {pfx}C.G && pxHbB {pfx}C.D.a {pfx}C.KE))))) = true := by decide +kernel

theorem {pfx}_chk0 : pxChk0 {pfx}C.D {pfx}C.k = true := by decide +kernel

theorem {pfx}_tailC : pxTailOK {pfx}C.D (pyEnd 0 {pfx}C.bs) = true := by decide +kernel

/-- **`pyCertChk ({a}) {pfx}C = true`.** -/
theorem {pfx}_chk : pyCertChk {pfx}a {pfx}C = true := py_certChk_mk {pfx}_side {pfx}_chk0 {pfx}h0 {pfx}_tailC

/-- **`{a}` is in the certified Weil frontier**: `a*_cert ≥ {a}`. -/
theorem wcut_{pfx[1:]} : WCut {pfx}a := wcut_of_chk (C := .v2 {pfx}C) {pfx}_chk

/-- **Weil positivity on `PWL ({a})`** with margin `{eps}`. Unconditional; RH stays open. -/
theorem weil_pos_{NAME} (f : PWL {pfx}a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ {q(eps)} * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) :=
  py_cert_sound {pfx}_chk f hpos

/-- **`Re W(f ∗ f̃) ≥ 0` for every `f ∈ PWL ({a})` with sorted knots.** -/
theorem weil_nonneg_{NAME} (f : PWL {pfx}a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ 0) (gWArith f.spec.adm).re :=
  wcut_wpos wcut_{pfx[1:]} f hpos

end Cx

end TDLean.Constructive
'''
open(D+f'CxWeil{NAME}Fin.lean','w').write(s)
print('modules',mods,'final wave',Wf,'blocks',n,'intervals',sum(len(p) for _,p in blocks))
