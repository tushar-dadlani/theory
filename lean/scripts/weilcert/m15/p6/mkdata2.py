import ast
from fractions import Fraction as Fr
l=open('cells.txt').read().split('\n'); c1=ast.literal_eval(l[0]); c2=ast.literal_eval(l[1])
def nat(q): v=Fr(q)*16384; assert v.denominator==1; return v.numerator
def chain(tag,L,mu,cells):
    out=[]; n=len(cells)
    for i,(x,h) in enumerate(cells):
        out.append(f"set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem jk{tag}c{i} : jkCell {L} {mu} (jkDy {nat(x)}) (jkDy {nat(h)}) = true := by decide +kernel\n")
    end=nat(Fr(cells[-1][0])+Fr(cells[-1][1]))
    for i in reversed(range(n)):
        x,h=cells[i]
        hdr=f"theorem jk{tag}r{i} (M : Nat) (hM : 3 ≤ M) : ∀ t : R, R.Le (R.ofQ (jkDy {nat(x)})) t → R.Le t (R.ofQ (jkDy {end})) →\n    R.Le (R.ofQ {mu}) (jeG M t {L}) :="
        if i==n-1:
            out.append(hdr+f"\n  fun t h1 h2 => jk_cell {L} jk{tag}c{i} M hM h1 (R.le_trans h2 (R.le_of_eqv_of_le (R.ofQ_eqv (jk_dy_add _ _)) (R.le_of_eqv (jk_ofQ_add _ _))))\n")
        else:
            xn=cells[i+1][0]
            out.append(hdr+f"\n  jk_join (fun t h1 h2 => jk_cell {L} jk{tag}c{i} M hM h1 (R.le_trans h2 (R.le_of_eqv_of_le (R.ofQ_eqv (jk_dy_add _ _)) (R.le_of_eqv (jk_ofQ_add _ _)))))\n    (jk{tag}r{i+1} M hM) (by decide)\n")
    return "\n".join(out), end
s1,e1=chain("A","(jeGDn 3 jeE)","(invSucc 3)",c1)
s2,e2=chain("B","jeE","0",c2)
src=f'''/-
  TDLean.Constructive.CxJgEData -- **W1095: the window certificates for `E_M`** (move 15, P4).

  Two chains of checked cells (generators `weil/m15/p6/gen.py`, `mkdata2.py`; third-order Taylor bounds with explicit
  theta terms `m ≤ 3` and the tail `m ≥ 4`), one kernel `decide` per cell:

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

theorem jk_dy_add (a b : Nat) : Q.Eqv (jkDy a + jkDy b) (jkDy (a + b)) := by
  unfold Q.Eqv jkDy; simp only [add_num, add_den]; push_cast; ring

/-- **Joining two overlapping intervals.** -/
theorem jk_join {{P : R → Prop}} {{a b a' c : Q}} (h1 : ∀ t : R, R.Le (R.ofQ a) t → R.Le t (R.ofQ b) → P t)
    (h2 : ∀ t : R, R.Le (R.ofQ a') t → R.Le t (R.ofQ c) → P t)
    (hov : Q.Le (a' + invSucc 65535 + invSucc 65535) b) :
    ∀ t : R, R.Le (R.ofQ a) t → R.Le t (R.ofQ c) → P t := fun t ha hc => by
  rcases R.dichQ t a' 65535 with ht | ht
  · exact h1 t ha (R.le_trans ht (R.ofQ_le hov))
  · exact h2 t ht hc

{s1}
{s2}
/-- **`E_M‴ ≥ 1/4` on `[0, 1/16]`.** -/
theorem jk_cert1 (M : Nat) (hM : 3 ≤ M) : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (invSucc 15)) →
    R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE)) := fun t h1 h2 =>
  jkAr0 M hM t (R.le_trans (R.ofQ_le (show Q.Le (jkDy 0) 0 by decide)) h1)
    (R.le_trans h2 (R.ofQ_le (show Q.Le (invSucc 15) (jkDy {e1}) by decide)))

/-- **`E_M ≥ 0` on `[1/32, 17/16]`.** -/
theorem jk_cert2 (M : Nat) (hM : 3 ≤ M) : ∀ t, R.Le (R.ofQ (invSucc 31)) t → R.Le t (R.ofQ (mq 17 * invSucc 15)) →
    R.Le (R.ofQ 0) (jeG M t jeE) := fun t h1 h2 =>
  jkBr0 M hM t (R.le_trans (R.ofQ_le (show Q.Le (jkDy 512) (invSucc 31) by decide)) h1)
    (R.le_trans h2 (R.ofQ_le (show Q.Le (mq 17 * invSucc 15) (jkDy {e2}) by decide)))

end Cx

end TDLean.Constructive
'''
open('/shared/repos/theory/lean/TDLean/Constructive/CxJgEData.lean','w').write(src)
print(len(c1),len(c2))
