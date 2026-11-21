import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil')
from fractions import Fraction as F
import math
from cert import bareiss_psd
S=10**15
# entry bounds (Lean names, exact Q)
B={0:(F(1061508630000,S),F(1061508700000,S),'wZL','wZU','qM0_b'),
   1:(F(-250297656030,S),F(-250297637385,S),'wFL','wFU','qM1_b'),
   2:(F(round((-7.150077496880647e-04-2e-8)*1e15),S),F(round((-7.150077496880647e-04+2e-8)*1e15),S),'mQ2L','mQ2U','qM2_in'),
   3:(F(round((2.681522247318479e-04-2e-8)*1e15),S),F(round((2.681522247318479e-04+2e-8)*1e15),S),'mQ3L','mQ3U','qM3_in')}
def qf(x):
    x=F(x); return f"(PureReal.Q.frac ({x.numerator}) {x.denominator-1})"
def zf(n): return f"⟨{n},0⟩" if n>=0 else f"⟨0,{-n}⟩"
Lm=lambda M,f: "["+", ".join("["+", ".join(f(x) for x in r)+"]" for r in M)+"]"
out=[]
for N,eps in [(3,F(1,10**4)),(4,F(3,10**5))]:
    lo=[[None]*N for _ in range(N)]; hi=[[None]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            d=abs(i-j); a,b=B[d][0],B[d][1]
            if d==0: a,b=a-eps,b-eps
            lo[i][j]=a; hi[i][j]=b
    D=10**12
    mid=[[(lo[i][j]+hi[i][j])/2 for j in range(N)] for i in range(N)]
    K=[[round(D*mid[i][j]) for j in range(N)] for i in range(N)]
    rho=[[math.ceil(max(K[i][j]-D*lo[i][j], D*hi[i][j]-K[i][j])) for j in range(N)] for i in range(N)]
    rho=[[max(rho[i][j],rho[j][i]) for j in range(N)] for i in range(N)]
    d=max(sum(r) for r in rho)
    ok=bareiss_psd([[K[i][j]-(d if i==j else 0) for j in range(N)] for i in range(N)])
    print(N,ok,d,file=sys.stderr)
    e=f"m{N}e"
    s=[]
    s.append(f"/-- The shift `ε = {eps}`. -/\nabbrev {e} : Q := ⟨{eps.numerator}, {eps.denominator}, by decide⟩\n")
    s.append(f"def m{N}Lo : List (List PureReal.Q) := {Lm(lo,qf)}\ndef m{N}Hi : List (List PureReal.Q) := {Lm(hi,qf)}\n"
             f"def m{N}K : List (List PureReal.Z) := {Lm(K,zf)}\ndef m{N}Rho : List (List PureReal.Z) := {Lm(rho,zf)}\n-- D = {D}, d = {d}\n")
    ent=lambda i,j: ("(qM 0 + -R.ofQ %s)"%e) if i==j else f"qM {abs(i-j)}"
    s.append(f"/-- **The shifted section** `T_{N} − ε·I`. -/\ndef mesh{N}S : List (List R) := ["+", ".join("["+", ".join(ent(i,j) for j in range(N))+"]" for i in range(N))+"]\n")
    # box lemmas
    for dd in range(N):
        a,b,ln,hn,bn=B[dd]
        if dd==0:
            s.append(f"theorem m{N}_l0 : Q.Le (toQ {qf(a-eps)}) ({ln} + -{e}) := by decide +kernel\n"
                     f"theorem m{N}_h0 : Q.Le ({hn} + -{e}) (toQ {qf(b-eps)}) := by decide +kernel\n"
                     f"theorem m{N}_b0l : R.Le (R.ofQ (toQ {qf(a-eps)})) (qM 0 + -R.ofQ {e}) := mshift_lo m{N}_l0 qM0_b.1\n"
                     f"theorem m{N}_b0h : R.Le (qM 0 + -R.ofQ {e}) (R.ofQ (toQ {qf(b-eps)})) := mshift_hi m{N}_h0 qM0_b.2\n")
        else:
            s.append(f"theorem m{N}_l{dd} : Q.Le (toQ {qf(a)}) {ln} := by decide +kernel\n"
                     f"theorem m{N}_h{dd} : Q.Le {hn} (toQ {qf(b)}) := by decide +kernel\n"
                     f"theorem m{N}_b{dd}l : R.Le (R.ofQ (toQ {qf(a)})) (qM {dd}) := R.le_trans (R.ofQ_le m{N}_l{dd}) {bn}.1\n"
                     f"theorem m{N}_b{dd}h : R.Le (qM {dd}) (R.ofQ (toQ {qf(b)})) := R.le_trans {bn}.2 (R.ofQ_le m{N}_h{dd})\n")
    rows=[]
    for i in range(N):
        rows.append("⟨"+", ".join(f"m{N}_b{abs(i-j)}l, m{N}_b{abs(i-j)}h" for j in range(N))+", trivial⟩")
    s.append(f"theorem m{N}_box : InBoxC m{N}Lo m{N}Hi mesh{N}S :=\n  ⟨"+", ".join(rows)+", trivial⟩\n")
    s.append(f"theorem m{N}_cert : PureReal.Ram.gramCert {N} {D} {d} 1 m{N}K m{N}Rho m{N}Lo m{N}Hi = true := by decide +kernel\n")
    cs=[f"c{i}" for i in range(N)]; cl="["+", ".join(cs)+"]"
    s.append(f"theorem mesh{N}_shift ({' '.join(cs)} : R) : R.Le (R.ofQ 0) (qfC mesh{N}S {cl} {cl}) :=\n  gram_psd_cx m{N}_cert mesh{N}S m{N}_box {cl} rfl\n")
    # RE identity: vars c0..c_{N-1}, q0..q_{N-1}
    V=lambda i: f"(.var {i})"; Qv=lambda dd: f"(.var {N+dd})"
    def qtree(shift):
        t="(.const 0)"
        for i in reversed(range(N)):
            inner="(.const 0)"
            for j in reversed(range(N)):
                dd=abs(i-j); x=Qv(dd) if not(shift and dd==0) else f"(.add {Qv(0)} (.neg (.const {e})))"
                inner=f"(.add (.mul {V(j)} {x}) {inner})"
            t=f"(.add (.mul {V(i)} {inner}) {t})"
        return t
    sq="(.const 0)"
    for i in reversed(range(N)): sq=f"(.add (.mul {V(i)} {V(i)}) {sq})"
    atoms=", ".join(cs+[f"qM {dd}" for dd in range(N)])
    EX="["+", ".join("["+", ".join(f"qM {abs(i-j)}" for j in range(N))+"]" for i in range(N))+"]"
    s.append(f"theorem mesh{N}_T : meshT {N} = {EX} := rfl\n")
    s.append(f"""theorem mesh{N}_qf ({' '.join(cs)} : R) : R.Eqv (qfC {EX} {cl} {cl})
    (qfC mesh{N}S {cl} {cl} + R.ofQ {e} * innerC {cl} {cl}) :=
  RE.eqv [{atoms}] (e1 := {qtree(False)})
    (e2 := .add {qtree(True)} (.mul (.const {e}) {sq}))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]
      push_cast; ring
""")
    s.append(f"""/-- **Rung `N = {N}` at mesh 1**: `Σ_{{i,j<{N}}} c_i c_j qM |i − j| ≥ ε·Σ c_i²` (`ε = {eps}`), unconditionally. -/
theorem mesh_psd{N} ({' '.join(cs)} : R) : R.Le (R.ofQ {e} * innerC {cl} {cl}) (qfC (meshT {N}) {cl} {cl}) := by
  have h := mesh{N}_shift {' '.join(cs)}
  rw [mesh{N}_T]
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (mesh{N}_qf {' '.join(cs)})))
  generalize qfC mesh{N}S {cl} {cl} = X at h
  generalize R.ofQ {e} * innerC {cl} {cl} = Y
  exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

/-- `mesh_psd{N}` for a list of length {N}. -/
theorem mesh_psd{N}_list (c : List R) (hc : c.length = {N}) : R.Le (R.ofQ {e} * innerC c c) (qfC (meshT {N}) c c) := by
  match c, hc with
  | {cl.replace('[','[').replace(']',']')}, _ => exact mesh_psd{N} {' '.join(cs)}
""")
    out.append("\n".join(s))
open('psd_body.lean','w').write("\n".join(out))
