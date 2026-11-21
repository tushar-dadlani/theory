"""Emit the Lean modules of one generation-3 rung: parameters, block chunks, assembly.
usage: mkrung3.py blocks.json PFX NAME WAVE0 PER_MODULE [test idx,idx,...]
  PFX e.g. p310, NAME e.g. P310 (modules CxWeilP310, CxWeilP310B1.., CxWeilP310Fin)."""
import sys, json, math, os
from fractions import Fraction as F
SL = os.environ.get('CHK', 'ps') == 'ps'
CHKB = 'psChkB' if SL else 'pzChkB'; CHKC = 'psChkC' if SL else 'pzChkC'; CONS = 'ps_chkC_cons' if SL else 'pz_chkC_cons'
CERT = 'PsCert' if SL else 'PzCert'; CCHK = 'psCertChk' if SL else 'pzCertChk'; MK = 'ps_certChk_mk' if SL else 'pz_certChk_mk'
SOUND = 'ps_cert_sound' if SL else 'pz_cert_sound'; OFCHK = 'wcutX_of_chkS' if SL else 'wcutX_of_chk3'
IMP = 'CxPhiSlope' if SL else 'CxPhiG3'
CHKNAME = 'the slope checker `Cx.psChkB`, W965' if SL else 'checker `Cx.pzChkB`, W964' 
B = json.load(open(sys.argv[1])); pfx = sys.argv[2]; NAME = sys.argv[3]; W0 = int(sys.argv[4]); PER = int(sys.argv[5])
test = len(sys.argv) > 6
D = '/shared/repos/theory/lean/TDLean/Constructive/'
cj = B['cert']; a = F(cj['a'])
def q(x):
    x = F(x)
    return "(0 : Q)" if x == 0 else f"(⟨{x.numerator}, {x.denominator}, by decide⟩ : Q)"
exps = [(F(b), F(c)) for b, c in cj['exp']]
pairs = [(F(b), F(w), F(c)) for b, w, c in cj['pairs']]
blocks = [(F(xb), [F(p) for p in pts]) for xb, pts in B['blocks']]
for i in range(len(blocks) - 1): assert blocks[i][1][-1] == blocks[i + 1][0]
T = blocks[-1][1][-1]
if not test: assert T == F(cj['T']), T
n = len(blocks); k = 2 ** 20 - 1
eps = F(B['eps'])
Kc = int(cj['K'])
def wbx(b, c): return f"⟨{q(-b)}, {math.ceil(1/b)}, {max(1, math.ceil(b))}, {q(c)}, by decide, by decide⟩"
def wby(b, w, c): return f"⟨{q(w)}, {q(-b)}, {math.ceil(1/b)}, {max(1, math.ceil(max(b, w)))}, {q(c)}, by decide, by decide, by decide, by decide, by decide⟩"
hdr_par = f'''/-
  TDLean.Constructive.CxWeil{NAME} -- **W{W0}: the certificate data for the rung `a = {a}`** (move 11).

  Third-generation certificate ({CHKNAME}): support `a = {a}`, `K = {Kc}` Weierstrass terms
  (`K₀ = {B['K0']}` per interval), {len(exps)} exponential extension atoms (`Cx.{pfx}X`) and {len(pairs)} oscillatory pairs
  (`Cx.{pfx}Y`; LP solution in the exact Lean form, coefficients rounded), margin `ε = {eps}`, cover of `[0, {T}]` in {n}
  blocks (block starts period-reduced), tail `u ≥ {T}`. Parameters `Cx.{pfx}D`, `Cx.{pfx}G`; the block checks are in
  `Cx.CxWeil{NAME}B1`…, the assembly in `Cx.CxWeil{NAME}Fin`. Generator: `/home/dev/pureport/port308/weil/m11/g3/`
  (`mkcert3.py`, `gen3.py` with the exact mirror `mirror3.py`, `mkrung3.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.{IMP}

namespace TDLean.Constructive

open Q

namespace Cx

abbrev {pfx}a : Q := {q(a)}
abbrev {pfx}lpi : Q := ⟨114473, 100000, by decide⟩

def {pfx}X : List WbX :=
  [{(","+chr(10)+"   ").join(wbx(b, c) for b, c in exps)}]

def {pfx}Y : List WbY :=
  [{(","+chr(10)+"   ").join(wby(b, w, c) for b, w, c in pairs)}]

def {pfx}D : PxPar where
  a := {pfx}a
  K := {Kc}
  L := {pfx}X
  P := 40
  NT := 2
  M := 1
  M' := {B['Mp']}
  eT := ⟨1, 2, by decide⟩
  eL := {q(B['eL'])}
  eH := {q(B['eH'])}
  c0L := -{pfx}lpi + -uQ + -(mq 3 * invSucc 3 * invSucc {Kc})
  ε := {q(eps)}

def {pfx}G : PyPar := ⟨{B['K0']}, {B['NR']}, {B['MR']}, ⟨1, 2 ^ 36, by decide⟩, 0⟩

end Cx

end TDLean.Constructive
'''
def blkthm(i):
    xb, pts = blocks[i]
    return f"theorem {pfx}b{i} : {CHKB} {pfx}D {pfx}G {pfx}Y {k} {q(xb)} [{', '.join(q(p) for p in pts)}] = true := by decide +kernel\n"
if test:
    open(D + f'CxWeil{NAME}.lean', 'w').write(hdr_par)
    idx = [int(t) for t in sys.argv[6].split(',')]
    s = f"import TDLean.Constructive.CxWeil{NAME}\nset_option Elab.async false\nset_option maxHeartbeats 0\nnamespace TDLean.Constructive\nopen Q\nnamespace Cx\n"
    for i in idx: s += blkthm(i)
    s += "end Cx\nend TDLean.Constructive\n"
    open(f'/home/dev/pureport/port308/weil/m11/g3/test_{pfx}.lean', 'w').write(s); sys.exit(0)
open(D + f'CxWeil{NAME}.lean', 'w').write(hdr_par)
mods = []
for m in range((n + PER - 1) // PER):
    lo, hi = m * PER, min(n, (m + 1) * PER); W = W0 + 1 + m; mn = f'CxWeil{NAME}B{m+1}'; mods.append(mn)
    s = f'''/-
  TDLean.Constructive.{mn} -- **W{W}: block checks {lo}–{hi-1} of the rung `a = {a}`** (move 11).

  Each theorem is one kernel evaluation of the generation-3 block checker `Cx.{CHKB}` on one block of the cover
  of `[0, {T}]` (blocks from `/home/dev/pureport/port308/weil/m11/g3/gen3.py`, exact mirror `mirror3.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeil{NAME}

namespace TDLean.Constructive

open Q

set_option Elab.async false
set_option maxHeartbeats 0

namespace Cx

'''
    for i in range(lo, hi): s += blkthm(i) + "\n"
    s += "end Cx\n\nend TDLean.Constructive\n"
    open(D + mn + '.lean', 'w').write(s)
Wf = W0 + 1 + len(mods)
s = f'''/-
  TDLean.Constructive.CxWeil{NAME}Fin -- **W{Wf}: Weil positivity for every piecewise-linear test function supported in
  `[−{a}, {a}]`** (move 11, rung `a = {a}`, checker generation 3).

  **`Cx.weil_pos_{NAME}`**: for every `f ∈ PWL ({a})` with sorted knots, `{eps}·∫_ℝ |f̂|² ≤ 2·Re W(f ∗ f̃)`;
  **`Cx.weil_nonneg_{NAME}`**: `Re W(f ∗ f̃) ≥ 0`; **`Cx.wcutX_{pfx[1:]}`**: `WCutX ({a})`, i.e. `a*_cert ≥ {a}` in the cut
  with three certificate generations (`Cx.WCutX`, W965). The certificate `Cx.{pfx}C` (`Cx.{CERT}`: {len(exps)} exponential
  atoms, {len(pairs)} oscillatory pairs) has {n} blocks; **`Cx.{pfx}_chk`**: `{CCHK} ({a}) {pfx}C = true`, glued
  (`Cx.{CONS}`) from the kernel-checked block theorems `Cx.{pfx}b0`–`{pfx}b{n-1}` ({', '.join(mods)}). Unconditional;
  a proved instance of the positivity RH predicts. RH stays open.

  Nothing here uses `Classical.choice`.
-/
''' + "".join(f"import TDLean.Constructive.{mn}\n" for mn in mods) + f'''import TDLean.Constructive.CxWeilCutX

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

'''
for i in range(n):
    s += f"def {pfx}B{i} : List Q := [{', '.join(q(p) for p in blocks[i][1])}]\n"
s += f"\ndef {pfx}S{n} : List (List Q) := []\n"
for i in range(n - 1, -1, -1): s += f"def {pfx}S{i} : List (List Q) := {pfx}B{i} :: {pfx}S{i+1}\n"
s += f"\ntheorem {pfx}h{n} : {CHKC} {pfx}D {pfx}G {pfx}Y {k} {q(T)} {pfx}S{n} = true := rfl\n"
for i in range(n - 1, -1, -1):
    s += f"theorem {pfx}h{i} : {CHKC} {pfx}D {pfx}G {pfx}Y {k} {q(blocks[i][0])} {pfx}S{i} = true := {CONS} {pfx}b{i} {pfx}h{i+1}\n"
s += f'''
/-- **The certificate of the rung `{a}`** (third generation). -/
def {pfx}C : {CERT} := ⟨{pfx}D, {pfx}Y, {pfx}G, 30, {pfx}lpi, {k}, {pfx}S0⟩

theorem {pfx}_side : (decide (Q.Le {pfx}a {pfx}C.D.a) && (decide (Q.Le {pfx}C.D.a {pfx}a) && (decide (Q.Lt 0 {pfx}C.D.ε) &&
    (pxGoodB {pfx}C.D {pfx}C.KE {pfx}C.lpiU && (pyGoodB {pfx}C.D {pfx}C.G && pxHbB {pfx}C.D.a {pfx}C.KE))))) = true := by decide +kernel

theorem {pfx}_chk0 : pzChk0 {pfx}C.D {pfx}C.Y {pfx}C.k = true := by decide +kernel

theorem {pfx}_tailC : pzTailOK {pfx}C.D {pfx}C.Y (pyEnd 0 {pfx}C.bs) = true := by decide +kernel

/-- **`{CCHK} ({a}) {pfx}C = true`.** -/
theorem {pfx}_chk : {CCHK} {pfx}a {pfx}C = true := {MK} {pfx}_side {pfx}_chk0 {pfx}h0 {pfx}_tailC

/-- **`{a}` is in the certified Weil frontier** (three generations): `a*_cert ≥ {a}`. -/
theorem wcutX_{pfx[1:]} : WCutX {pfx}a := {OFCHK} {pfx}_chk

/-- **Weil positivity on `PWL ({a})`** with margin `{eps}`. Unconditional; RH stays open. -/
theorem weil_pos_{NAME} (f : PWL {pfx}a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ {q(eps)} * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) :=
  {SOUND} {pfx}_chk f hpos

/-- **`Re W(f ∗ f̃) ≥ 0` for every `f ∈ PWL ({a})` with sorted knots.** -/
theorem weil_nonneg_{NAME} (f : PWL {pfx}a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ 0) (gWArith f.spec.adm).re :=
  wcutX_wpos wcutX_{pfx[1:]} f hpos

end Cx

end TDLean.Constructive
'''
open(D + f'CxWeil{NAME}Fin.lean', 'w').write(s)
print('modules', mods, 'final wave', Wf, 'blocks', n, 'intervals', sum(len(p) for _, p in blocks))
