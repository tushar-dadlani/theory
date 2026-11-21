"""Generate CxWeilCut15 (W954): wcut_15 from the W943-W948 chunk theorems."""
import re
D='/shared/repos/theory/lean/TDLean/Constructive/'
ch={}
for m in range(1,7):
    s=open(D+f'CxWeilP15C{m}.lean').read()
    for i,lst in re.findall(r'theorem p15ck(\d+) : pxChkL p15D 1048575 \[(.*?)\] = true',s):
        ch[int(i)]=re.findall(r'\(0 : Q\)|⟨[^⟩]*⟩',lst)
n=len(ch); assert sorted(ch)==list(range(n)), n
for i in range(n-1): assert ch[i][-1]==ch[i+1][0], i
print('chunks',n,'points',sum(len(v)-1 for v in ch.values()))
out=[]
out.append('''/-
  TDLean.Constructive.CxWeilCut15 -- **W954: `1/5` is in the certified Weil frontier** (move 11, phase B).

  **`Cx.wcut_15`**: `WCut (1/5)`, i.e. `a*_cert ≥ 1/5`. The certificate `Cx.p15C` (a first-generation `Cx.PxCert`)
  is the data of W942–W948: parameters `Cx.p15D`, Taylor degree `30` for `e^{1/5}` and `e^{2/5}`, `log π ≤ 1.14473`,
  near-zero index `2^20 − 1`, and the 3552 breakpoints `Cx.p15xs` of `[0, 60]` (the tails `Cx.p15T0`–`p15T177` of the
  178 chunks). **`Cx.p15_chk`**: `pxCertChk (1/5) p15C = true`, assembled from the kernel-checked chunk theorems
  `Cx.p15ck0`–`p15ck177` (`Cx.px_chkL_app` glues consecutive chunks) without re-running them.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCut
import TDLean.Constructive.CxWeilP15Fin

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- Gluing interval lists that share an endpoint. -/
theorem px_chkL_app {D : PxPar} {k : Nat} : ∀ (xs ys : List Q) (x : Q), pxChkL D k (x :: xs) = true →
    pxChkL D k (pxLast x xs :: ys) = true → pxChkL D k (x :: (xs ++ ys)) = true
  | [], _, _, _, h2 => h2
  | y :: r, ys, x, h1, h2 => by
    simp only [pxChkL, Bool.and_eq_true] at h1
    show (pxChkI D x (y + invSucc k + invSucc k) && pxChkL D k (y :: (r ++ ys))) = true
    rw [h1.1, px_chkL_app r ys y h1.2 h2]
    rfl

theorem px_certChk_mk {q : Q} {C : PxCert}
    (hs : (decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
      pxHbB C.D.a C.KE)))) = true)
    (h0 : pxChk0 C.D C.k = true) (hL : pxChkL C.D C.k (0 :: C.xs) = true) (hT : pxTailOK C.D (pxLast 0 C.xs) = true) :
    pxCertChk q C = true := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := hs
  simp only [pxCertChk, a1, a2, a3, a4, a5, h0, hL, hT, Bool.and_self]

/-! ## The breakpoints (tails of the chunks of W943–W948) -/
''')
for i in range(n):
    out.append(f"def p15T{i} : List Q := [{', '.join(ch[i][1:])}]\n")
out.append("\n/-- The 3552 breakpoints after `0`. -/\ndef p15xs : List Q :=\n  " + " ++ (".join(f"p15T{i}" for i in range(n)) + ")"*(n-1) + "\n")
out.append("\n/-! ## Gluing the chunks -/\n")
def tailexpr(i): return " ++ (".join(f"p15T{j}" for j in range(i,n)) + ")"*(n-1-i)
out.append(f"theorem p15g{n-1} : pxChkL p15D 1048575 ({ch[n-1][0]} :: p15T{n-1}) = true := p15ck{n-1}\n")
for i in range(n-2,-1,-1):
    out.append(f"theorem p15g{i} : pxChkL p15D 1048575 ({ch[i][0]} :: ({tailexpr(i)})) = true :=\n  px_chkL_app p15T{i} _ _ p15ck{i} p15g{i+1}\n")
out.append('''
/-! ## The certificate -/

/-- **The certificate of the rung `1/5`** (first generation). -/
def p15C : PxCert := ⟨p15D, 30, p15lpi, 1048575, p15xs⟩

theorem p15_side : (decide (Q.Le p15a p15C.D.a) && (decide (Q.Le p15C.D.a p15a) && (decide (Q.Lt 0 p15C.D.ε) &&
    (pxGoodB p15C.D p15C.KE p15C.lpiU && pxHbB p15C.D.a p15C.KE)))) = true := by decide +kernel

theorem p15_tailC : pxTailOK p15C.D (pxLast 0 p15C.xs) = true := by decide +kernel

/-- **`pxCertChk (1/5) p15C = true`.** -/
theorem p15_chk : pxCertChk p15a p15C = true := px_certChk_mk p15_side p15_chk0 p15g0 p15_tailC

/-- **`1/5` is in the certified Weil frontier**: `a*_cert ≥ 1/5`. -/
theorem wcut_15 : WCut p15a := wcut_of_chk (C := .v1 p15C) p15_chk

/-- **`P(1/5)`** through the cut. -/
theorem wpos_15 : WPos p15a := wcut_wpos wcut_15

end Cx

end TDLean.Constructive
''')
open(D+'CxWeilCut15.lean','w').write(''.join(out))
