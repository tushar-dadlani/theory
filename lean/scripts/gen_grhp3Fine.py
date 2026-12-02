import re
import os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'TDLean', 'Millennium') + '/'
def body_of(name, start_pat=None, end_pat='\nend TDLean.Millennium.BSD.MCx'):
    s = open(D + name).read()
    i = s.index(start_pat) if start_pat else s.index('set_option linter.unusedSimpArgs false') + len('set_option linter.unusedSimpArgs false')
    j = s.rindex(end_pat)
    return s[i:j]
ev = body_of('GRHp3Eval2G.lean', '/-! ## The error check -/')
mo = body_of('GRHp3ModelG.lean')
po = body_of('GRHp3PolyG.lean')
sy = body_of('GRHp3SymG.lean', '/-! ## Tiles give `LD` -/', '/-! ## The two symmetries -/')
chunks = [ev, mo, po, sy]
names = set()
for c in chunks:
    names |= set(re.findall(r'^(?:theorem|abbrev|def) (\S+)', c, re.M))
manual = {'TLG': 'TLF', 'TGsum': 'TFsum', 'intI_lEndG': 'intI_kEndF'}
ren = {}
for n in names:
    ren[n] = n[:-1] + 'F' if n.endswith('G') else n + 'F'
ren.update(manual)
grid = [('lMid_nonneg', 'kMid_nonneg'), ('lMid_abs', 'kMid_abs'), ('lEnd_abs', 'kEnd_abs'), ('lEnd_nonneg', 'kEnd_nonneg'),
        ('lEnd_lt', 'kEnd_lt'), ('lm_lo', 'km_lo'), ('lm_hi', 'km_hi'), ('lMid', 'kMid'), ('lEnd', 'kEnd'), ('ldel', 'kdel')]
def tr(c):
    for n in sorted(ren, key=len, reverse=True):
        c = re.sub(r'(?<![A-Za-z0-9_\.])' + re.escape(n) + r'(?![A-Za-z0-9_])', ren[n], c)
    for a, b in grid:
        c = re.sub(r'(?<![A-Za-z0-9_\.])' + a + r'(?![A-Za-z0-9_])', b, c)
    c = re.sub(r'(?<![0-9])500(?![0-9])', '1000', c)
    c = re.sub(r'(?<![0-9])200(?![0-9])', '400', c)
    return c
HDR = '''/-
  TDLean.Millennium.{name} -- **GRH for `E_3`, counting to height 9.4: {what}** (choice-free).

  The construction of `{src}` on the 1000-piece grid of half-width `1/400` (`Cx.kMid`, `Cx.kEnd`), whose
  quadrature error is about 16 times smaller; every name carries the suffix `F` in place of `G`.

  Nothing here uses `Classical.choice`.
-/
{imports}

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
'''
pre = '''
/-! ## Midpoint terms and sums on the fine grid -/

section Pre

variable (c : Nat → Int)

/-- **The midpoint term of piece `j`** of the 1000-piece grid. -/
abbrev TLF (w : Cx) (j : Nat) : Cx :=
  gPv c w (R.ofQ (kMid j)) * ofR (R.ofQ (kdel + kdel)) + L2G c w (kMid j) * ofR (R.ofQ (kdel * kdel * kdel * invSucc 2))

/-- **The midpoint sum** `Σ_{j=a}^{a+n−1} T_j(w)`. -/
def TFsum (w : Cx) : Nat → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | a, n + 1 => TLF c w a + TFsum w (a + 1) n

theorem intI_kEndF {w : Cx} {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (kEnd i)) (mq 5))
    (hb : Q.Le (Q.abs (kEnd j)) (mq 5)) (ha' : Q.Le (Q.abs (kEnd i')) (mq 5)) (hb' : Q.Le (Q.abs (kEnd j')) (mq 5)) :
    Eqv (intI (gPv c w) (gP_uci c w) ha hb) (intI (gPv c w) (gP_uci c w) ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

end Pre

'''
files = [
    ('GRHp3FineEvalG', 'the midpoint-rule errors for `Re v ≤ 2`', 'GRHp3Eval2G', 'import TDLean.Millennium.GRHp3ModelG', pre + tr(ev)),
    ('GRHp3FineModelG', 'the polynomial model of `I(w)`', 'GRHp3ModelG', 'import TDLean.Millennium.GRHp3FineEvalG', tr(mo)),
    ('GRHp3FinePolyG', 'the model of `Λ_3` on a disc and half-plane tiles', 'GRHp3PolyG', 'import TDLean.Millennium.GRHp3FineModelG\nimport TDLean.Millennium.GRHp3PolyG', tr(po)),
    ('GRHp3FineSymG', 'tiles of the fine models', 'GRHp3SymG', 'import TDLean.Millennium.GRHp3FinePolyG\nimport TDLean.Millennium.GRHp3SymG', tr(sy)),
]
for name, what, src, imp, body in files:
    s = HDR.format(name=name, what=what, src=src, imports=imp) + body + '\nend TDLean.Millennium.BSD.MCx\n'
    open(D + name + '.lean', 'w').write(s)
print(sorted(ren.items())[:10], len(ren))
