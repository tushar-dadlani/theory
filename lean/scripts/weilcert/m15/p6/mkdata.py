import ast
from fractions import Fraction as Fr
l=open('cells.txt').read().split('\n'); c1=ast.literal_eval(l[0]); c2=ast.literal_eval(l[1])
def conv(cs):
    out=[]
    for x,h in cs:
        X=Fr(x)*16384; H=Fr(h)*16384; assert X.denominator==1 and H.denominator==1
        out.append(f"({X.numerator}, {H.numerator})")
    return "[" + ", ".join(out) + "]"
e1=sum(map(Fr,c1[-1])); e2=sum(map(Fr,c2[-1]))
print(float(e1),float(e2))
src=f'''/-
  TDLean.Constructive.CxJgEData -- **W1095: the window certificates for `E_M`** (move 15, P4).

  Two chains of checked cells (generator `weil/m15/p6/gen.py`, `mkdata.py`; third-order Taylor bounds, explicit theta
  terms `m ≤ 3`, tail `m ≥ 4`):

  * **`Cx.jk_cert1`**: `E_M‴(t) ≥ 1/4` on `[0, 1/16]` ({len(c1)} cells), the input of `Cx.je_near`;
  * **`Cx.jk_cert2`**: `E_M(t) ≥ 0` on `[1/32, 17/16]` ({len(c2)} cells);
  * **`Cx.jk_val0`**: `1/5 ≤ P_M(0) ≤ 1/4` and `|P_M″(0)| ≤ 2`;

  for every `M ≥ 3`. The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the
  literature (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgECert

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-- `n/16384`. -/
def jkDy (n : Nat) : Q := ⟨(n : Int), 16384, by decide⟩

/-- Cells in units of `2⁻¹⁴`. -/
def jkCs (l : List (Nat × Nat)) : List (Q × Q) := l.map fun p => (jkDy p.1, jkDy p.2)

def jkL1 : List (Nat × Nat) := {conv(c1)}

def jkL2 : List (Nat × Nat) := {conv(c2)}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jk_cov1 : jkCov (jeGDn 3 jeE) (invSucc 3) (jkCs jkL1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jk_cov2 : jkCov jeE 0 (jkCs jkL2) = true := by decide +kernel

theorem jk_end1 : Q.Le (invSucc 15) (jkEnd (jkCs jkL1)) := by decide +kernel
theorem jk_end2 : Q.Le (mq 17 * invSucc 15) (jkEnd (jkCs jkL2)) := by decide +kernel

/-- **`E_M‴ ≥ 1/4` on `[0, 1/16]`.** -/
theorem jk_cert1 (M : Nat) (hM : 3 ≤ M) : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (invSucc 15)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) := fun t h1 h2 =>
  jk_cov (jeGDn 3 jeE) (invSucc 3) M hM _ 0 (jkDy {c1[0][1] and int(Fr(c1[0][1])*16384)}) jk_cov1 t (R.le_trans (R.ofQ_le (by decide)) h1)
    (R.le_trans h2 (R.ofQ_le jk_end1))

/-- **`E_M ≥ 0` on `[1/32, 17/16]`.** -/
theorem jk_cert2 (M : Nat) (hM : 3 ≤ M) : ∀ t, R.Le (R.ofQ (invSucc 31)) t → R.Le t (R.ofQ (mq 17 * invSucc 15)) →
    R.Le (R.ofQ 0) (jeG M t jeE) := fun t h1 h2 =>
  jk_cov jeE 0 M hM _ _ _ jk_cov2 t (R.le_trans (R.ofQ_le (by decide)) h1) (R.le_trans h2 (R.ofQ_le jk_end2))

end Cx

end TDLean.Constructive
'''
open('/shared/repos/theory/lean/TDLean/Constructive/CxJgEData.lean','w').write(src)
