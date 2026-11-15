"""genfar_pure.py T H [OUTDIR] : the far part of Turing's side at height T (308 or 344) on the pure tower, as
OUTDIR/CFar{T}*.lean (default OUTDIR: lean/.lake/gen/far; existing files are not overwritten).
Pieces with σ ≤ 37/16 (t ≤ 37/32) keep the constructive piece numbers (p, q, m, A, B, α, β) of CxFar{T}, re-checked by the
kernel against the pure boxes (C.zcBoxNL of a ZE piece; for 308 piece 53 the Dirichlet box of ZPiece308P53); the pieces
beyond (the constructive 308f/344f pieces 1–9) are replaced by the 36 sub-pieces of the far table (C.nsTab, CZetaFarTab),
with α ≤ log A, β ≥ log B computed here and checked by the kernel. One chunk per box piece, one module for the table."""
import re,sys,os
from fractions import Fraction as F
import mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from paths import TDLEAN, scratch
mp.mp.dps=50
T=sys.argv[1]; H=int(sys.argv[2]); W=H+40
OUTDIR=sys.argv[3] if len(sys.argv)>3 else scratch('far')
os.makedirs(OUTDIR, exist_ok=True)
L=TDLEAN
src=open(f'{L}/Constructive/CxFar{T}.lean').read()
cut={'308':618,'344':690}[T]
Qr=r'(?:⟨(-?\d+), (\d+), by decide⟩|\((-?\d+) : Q\)|mq (\d+))'
def qv(n,d,a,b):
    if n is not None: return F(int(n),int(d))
    if a is not None: return F(int(a))
    return F(int(b))
def lit(x):
    x=F(x)
    s=f'(Q.frac {abs(x.numerator)} {x.denominator-1})'
    return s if x>=0 else f'(-{s})'
def grab(pat):
    out={}
    for m in re.finditer(pat,src):
        g=m.groups(); key=g[0]; vals=[]; i=1
        while i<len(g): vals.append(qv(*g[i:i+4])); i+=4
        out[key]=vals
    return out
pk=grab(rf'theorem pkf({T}f?_\d+) : pcChkF sa\S+ sb\S+ \(qr 2 0 \* \(48 : Q\)\) {Qr} {Qr} {Qr} {Qr} {Qr} \(zdBox2')
ea=grab(rf'theorem eaf({T}f?_\d+) : R.Le \(R.exp \(R.ofQ {Qr}\)\) \(R.ofQ {Qr}\)')
eb=grab(rf'theorem ebf({T}f?_\d+) : R.Le \(R.ofQ {Qr}\) \(R.exp \(R.ofQ {Qr}\)\)')
order=re.findall(rf'piece_logbox_far hb hbB hhH_{T} qbf({T}f?_\d+) ',src)
assert len(order)==16, order
keep=[k for k in order if not re.match(rf'{T}f_[1-9]$',k)]
assert len(keep)==7, keep
# piece list entries (end, lo, hi) of the constructive list: px first then pl
def ent(e):
    m=re.match(rf'\({Qr}, qhalf \* {Qr}, qhalf \* {Qr}\)',e.strip())
    g=m.groups(); return (qv(*g[0:4]),qv(*g[4:8])/2,qv(*g[8:12])/2)
px=ent(re.search(rf'abbrev pxf{T} : Q × Q × Q := (.*)',src).group(1))
plsrc=src[src.index(f'def plf{T} : List (Q × Q × Q) := ['):src.index(f'abbrev pxf{T}')]
pl=[ent(x) for x in re.findall(r'\((?:⟨|\(|mq)[^\n]*\)(?=,\n|\])',plsrc)]
cons=[px]+pl
assert len(cons)==16, len(cons)
# piece 53 at 308: the pure Dirichlet box (ZPiece308P53.zBox, widened by 1/620) is wider than the constructive box, so
# m, A, B, alpha, beta are recomputed from it (re in [1.381112, 1.418524], im in [0.203319, 0.233865], printed by #eval).
OVR={'308_53':(F(122613,524288),F(2000127,1048576),F(2167305,1048576),F(677145,1048576),F(380661,524288))}
for k,(_m,_A,_B,_al,_be) in OVR.items():
    if k in order: i=order.index(k); cons[i]=(cons[i][0],_al/2,_be/2)
bud=qv(*re.search(rf'R.ofQ \({Qr} \+ \(invSucc 29',src).groups())
# table
tab=open(f'{L}/PureReal/CZetaFarTab.lean').read()
def tq(name):
    m=re.search(rf'abbrev {name} : Q := Q.frac \(Z.ofNat (\d+)\) (\d+)',tab); return F(int(m.group(1)),int(m.group(2))+1)
nT=len(re.findall(r'abbrev dFar_\d+ ',tab))
dd=[tq(f'dFar_{k}') for k in range(nT)]; AA=[tq(f'aFar_{k}') for k in range(nT)]; BB=[tq(f'bFar_{k}') for k in range(nT)]
assert dd[0]==F(5,16)
sig=[2+d for d in dd]+[F(8)]
G=2**20
def down(x): return F(int(mp.floor(x*G))-1,G)
def up(x): return F(int(mp.ceil(x*G))+1,G)
tabP=[]
for k in range(nT):
    A=AA[k]; B=BB[k]
    al=down(mp.log(mp.mpf(A.numerator)/A.denominator)); be=up(mp.log(mp.mpf(B.numerator)/B.denominator))
    tabP.append((k,sig[k],sig[k+1],A,B,al,be))
# pure piece list: the 7 kept constructive entries then the table
ents=cons[:7]+[(s2/2,al/2,be/2) for (k,s1,s2,A,B,al,be) in tabP]
assert cons[6][0]==F(37,32), cons[6]
assert ents[-1][0]==4
p=F(17,20); lo=hi=F(0)
for (q,l,h) in ents:
    lo+=(q-p)*l; hi+=(q-p)*h; p=q
print(f'T={T}: pcLo={float(lo):.4f} pcHi={float(hi):.4f} budget={float(bud)} margin={float(bud-max(hi,-lo)):.4f}')
assert -bud<=lo and hi<=bud
P=f'PZE{T}P'
def boxsrc(k):
    kk=k.split('_')
    if kk[0]==f'{T}f': return f'PZE{T}fP0', f'ZE{T}fP0'
    if T=='308' and kk[1]=='53': return 'PZSeg308P53','ZPiece308P53'
    return f'{P}{kk[1]}', f'ZE{T}P{kk[1]}'
hdr=lambda name,txt: f'/-\n  TDLean.PureReal.{name} -- {txt}\n-/\n'
pre='''
set_option Elab.async false
set_option maxRecDepth 100000

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

'''
def wr(path,txt):
    assert not os.path.exists(path), path
    open(path,'w').write(txt)
TAU='(Q.frac (Z.ofNat %s) 0)'%T
for k in keep:
    ns,mod=boxsrc(k)
    pp,qq,mm,A,B=pk[k]; al,A2=ea[k]; B2,be=eb[k]; assert A2==A and B2==B, k
    if k in OVR: mm,A,B,al,be=OVR[k]
    name=f'CFar{T}P{k.replace(T+"f_","f").replace(T+"_","")}'
    t=hdr(name,f'the far piece `{k}` at height {T} (generated by `scripts/genfar_pure.py`): the box of `ζ_C` from `{mod}`, '
          f'the constructive piece numbers re-checked against it (`C.pcChkF`) and the `exp` bounds, with no axioms at all. '
          f'Guards are added with `C.far{T}` (`CFar{T}`).')
    t+='import TDLean.PureReal.CFarNS\nimport TDLean.PureReal.CXiEval\n'+f'import TDLean.PureReal.{mod}\n'+pre
    if mod=='ZPiece308P53':
        t+=f'''theorem qbf{k} {{x : R}} (h1 : R.Le (R.ofQ {ns}.sa) x) (h2 : R.Le x (R.ofQ {ns}.sb)) {{j S : Nat}}
    (hs : ZStrip j ⟨x, R.ofQ {ns}.tau⟩) (hS : R.Le (n1 ⟨x, R.ofQ {ns}.tau⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ {ns}.tau⟩ (ofR (R.ofQ 1))) : TC.InPB (zetaC j S ⟨x, R.ofQ {ns}.tau⟩ hs hS a) {ns}.zBox := by
  have hS2 := fns_n1 (sa := {ns}.sa) (sb := {ns}.sb) (tau := {ns}.tau) (by decide) (by decide) h1 h2
  have hσ0 : R.Le (R.ofQ 0) (⟨x, R.ofQ {ns}.tau⟩ : C).re := R.le_trans (R.ofQ_le (by decide)) h1
  have hN : Q.Le ({ns}.sb + {ns}.tau + 2) (qn (400 + 2)) := by decide
  have e1 := zcEL (by decide) hS2 hσ0 (normSqPB a) hN hs hS a
  have e2 := zetaE_eq_zeta2 _ (by decide) hS2 hσ0 (normSqPB a) 400 hN ({ns}.two_le h1)
  exact inPB_eqv (eqv_trans (eqv_symm e1) e2) ({ns}.zeta_in_box h1 h2)
'''
        box=f'{ns}.zBox'
    else:
        c2=cut
        t+=f'''def bxf{k} : TC.PBox := zBoxN {ns}.sa {ns}.sb {ns}.tau ({ns}.getL {ns}.ds {c2+1} {ns}.d0).p2 {c2} 8
  (fun n => {ns}.getL {ns}.bs n {ns}.b0)
theorem qbf{k} {{x : R}} (h1 : R.Le (R.ofQ {ns}.sa) x) (h2 : R.Le x (R.ofQ {ns}.sb)) {{j S : Nat}}
    (hs : ZStrip j ⟨x, R.ofQ {ns}.tau⟩) (hS : R.Le (n1 ⟨x, R.ofQ {ns}.tau⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ {ns}.tau⟩ (ofR (R.ofQ 1))) : TC.InPB (zetaC j S ⟨x, R.ofQ {ns}.tau⟩ hs hS a) bxf{k} :=
  zcBoxNL (ds := fun n => {ns}.getL {ns}.ds n {ns}.d0) (fun n hn => {ns}.terms_all n (Nat.lt_succ_of_le hn)) rfl
    {ns}.zok h1 h2 hs hS a
'''
        box=f'bxf{k}'
    t+=f'''theorem pkf{k} : pcChkF {ns}.sa {ns}.sb (qr 2 0 * qn 48) {lit(pp)} {lit(qq)} {lit(mm)} {lit(A)} {lit(B)} {box} := by decide +kernel
theorem eaf{k} : R.Le (R.exp (R.ofQ {lit(al)})) (R.ofQ {lit(A)}) :=
  R.le_trans (exp_hi_stepM (by decide) 80 (M := 5) (K := 40) (by decide) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf{k} : R.Le (R.ofQ {lit(B)}) (R.exp (R.ofQ {lit(be)})) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (exp_lo_stepM (by decide) 80 (M := 5) (K := 40) (by decide) (by decide))

end C

end TDLean.PureReal
'''
    assert al>=0, (k,al)
    wr(f'{OUTDIR}/{name}.lean',t)
# table module
tname=f'CFar{T}Tab'
t=hdr(tname,f'the far pieces `σ ∈ [37/16, 8]` at height {T} from the far table (generated by `scripts/genfar_pure.py`): '
      f'`A ≤ |ζ_C|² ≤ B` on each of the {nT} sub-pieces (`C.nsTab`), with `α ≤ log A`, `β ≥ log B` checked by the kernel, '
      f'with no axioms at all. Guards are added with `C.far{T}` (`CFar{T}`).')
t+='import TDLean.PureReal.CFarNS\nimport TDLean.PureReal.CXiEval\n'+pre
for (k,s1,s2,A,B,al,be) in tabP:
    t+=f'''theorem nsf{T}_{k} : ∀ {{x : R}}, R.Le (R.ofQ (2 + dFar_{k})) x → R.Le x (R.ofQ {lit(s2)}) → ∀ {{j S : Nat}}
    (hs : ZStrip j ⟨x, R.ofQ {TAU}⟩) (hS : R.Le (n1 ⟨x, R.ofQ {TAU}⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ {TAU}⟩ (ofR (R.ofQ 1))),
    R.Le (R.ofQ aFar_{k}) (normSq (zetaC j S ⟨x, R.ofQ {TAU}⟩ hs hS a)) ∧
      R.Le (normSq (zetaC j S ⟨x, R.ofQ {TAU}⟩ hs hS a)) (R.ofQ bFar_{k}) :=
  nsTab (N0 := 400) (by decide +kernel) far_{k}_t far_{k}_u far_{k}_e far_{k}_a far_{k}_b (by decide) (by decide) (by decide) (by decide)
theorem pnf{T}_{k} : pcChkN (2 + dFar_{k}) {lit(s2)} (qr 2 0 * qn 48) {lit(s1/2)} {lit(s2/2)} aFar_{k} := by decide +kernel
'''
    if al>=0:
        t+=f'''theorem eaf{T}_{k} : R.Le (R.exp (R.ofQ {lit(al)})) (R.ofQ aFar_{k}) :=
  R.le_trans (exp_hi_stepM (by decide) 80 (M := 5) (K := 40) (by decide) (by decide)) (R.ofQ_le (by decide +kernel))
'''
    else:
        y=-al; Lq=F(int(mp.floor(mp.exp(mp.mpf(y.numerator)/y.denominator)*2**40))-1,2**40)
        assert A*Lq>=1, (k,float(A*Lq))
        t+=f'''theorem eaf{T}_{k} : R.Le (R.exp (R.ofQ (-{lit(y)}))) (R.ofQ aFar_{k}) :=
  exp_negQ_le (L := {lit(Lq)}) (R.le_trans (R.ofQ_le (by decide +kernel)) (exp_lo_stepM (by decide) 80 (M := 5) (K := 40) (by decide) (by decide)))
    (by decide +kernel) (by decide +kernel)
'''
    t+=f'''theorem ebf{T}_{k} : R.Le (R.ofQ bFar_{k}) (R.exp (R.ofQ {lit(be)})) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (exp_lo_stepM (by decide) 80 (M := 5) (K := 40) (by decide) (by decide))
'''
    assert be>=0
t+='\nend C\n\nend TDLean.PureReal\n'
wr(f'{OUTDIR}/{tname}.lean',t)
# assembly
def litneg(x): return lit(x)
names=[f'CFar{T}P{k.replace(T+"f_","f").replace(T+"_","")}' for k in keep]
a=hdr(f'CFar{T}',f'**H{H}: the far part of the side at height {T} by certified quadrature, with no axioms at all** (the pure '
      f'counterpart of `TDLean.Constructive.CxFar{T}`, generated by `scripts/genfar_pure.py`): on `t ∈ [17/20, 37/32]` the '
      f'boxes of `ζ` from the pure certificates with the constructive piece numbers re-checked (`C.piece_logbox_far`), on '
      f'`t ∈ [37/32, 4]` the {nT} sub-pieces of the far table (`C.piece_logbox_farN`, `C.nsTab`), beyond the theoretical pieces '
      f'of `C.side_far_num`: **`|∫_{{17/20}}^{{48}} log |ζ(2t + {T}i)| dt| ≤ {bud.numerator}/{bud.denominator} + 4/30 + 1/200`** '
      f'(`C.far{T}`). Numerically the pieces give `[{float(lo):.4f}, {float(hi):.4f}]` against the budget {float(bud)}.\n\n'
      f'  Guards: `TDLean/Audit/PureRealWave{W}.lean` (every headline: "does not depend on any axioms").')
for n in names: a+=f'import TDLean.PureReal.{n}\n'
a+=f'import TDLean.PureReal.{tname}\n'+pre
a+=f'theorem hhHf_{T} : Q.Le (Q.abs {TAU}) (qn {T}) := by decide\n\n'
a+=f'def plf{T} : List (Q × Q × Q) := [\n'+',\n'.join(f'  ({lit(q)}, invSucc 1 * {lit(2*l)}, invSucc 1 * {lit(2*h)})' for (q,l,h) in ents[1:])+']\n\n'
a+=f'abbrev pxf{T} : Q × Q × Q := ({lit(ents[0][0])}, invSucc 1 * {lit(2*ents[0][1])}, invSucc 1 * {lit(2*ents[0][2])})\n\n'
a+=f'''theorem pcokf{T} {{Bb : Nat}} (hb : Q.Le s17 (qr 2 0 * qn 48)) (hbB : Q.Le (Q.abs (qr 2 0 * qn 48)) (qn Bb)) :
    PcOK (fun t => logAbsU (zfar {TAU} (qr 2 0 * qn 48) {T} Bb hb hbB hhHf_{T}) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (pxf{T} :: plf{T}) :=
'''
items=[f'piece_logbox_far hb hbB hhHf_{T} qbf{k} pkf{k} eaf{k} ebf{k}' for k in keep]+\
      [f'piece_logbox_farN hb hbB hhHf_{T} nsf{T}_{k} pnf{T}_{k} eaf{T}_{k} ebf{T}_{k}' for (k,*_ ) in tabP]
for i,it in enumerate(items): a+=('  ' if i==0 else '    ')+f'⟨by decide, by decide, {it},\n'
a+='    trivial'+'⟩'*len(items)+'\n\n'
a+=f'''/-- **The far part at height {T}**: `|∫_{{17/20}}^{{48}} log |ζ(2t + {T}i)| dt| ≤ {bud.numerator}/{bud.denominator} + 4/30 + 1/200`. -/
theorem far{T} {{Bb : Nat}} (hb : Q.Le s17 (qr 2 0 * qn 48)) (hbB : Q.Le (Q.abs (qr 2 0 * qn 48)) (qn Bb)) :
    ∀ {{h : R → R}} {{M : Nat}} {{ωh : Nat → Nat}} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (qn M))
      (h2 : Q.Le (Q.abs (qn 48)) (qn M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q (qn 48) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar {TAU} (qr 2 0 * qn 48) {T} Bb hb hbB hhHf_{T}) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ ({lit(bud)} + (invSucc 29 * Q.abs (qn 8 - qn 4) + invSucc 7999 * Q.abs (qn 48 - qn 8)))) :=
  side_far_num hb hbB hhHf_{T} (by decide) plf{T} pxf{T} (pcokf{T} hb hbB) rfl (by decide +kernel) (by decide +kernel)

end C

end TDLean.PureReal
'''
wr(f'{OUTDIR}/CFar{T}.lean',a)
print('written', names, tname)
