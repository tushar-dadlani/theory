/-
  TDLean.Constructive.CxJgHyp2 -- **W1098: the degree-2 Jensen polynomials of Ξ are hyperbolic at every shift**
  (move 15, after P4).

      **`Cx.jhyp2 : ∀ n, JHyp 2 n`**

  i.e. every complex zero of `J^{2,n}(X) = γ(n) + 2γ(n+1)X + γ(n+2)X²` is real. Unconditional: a consequence of the
  Turán family `Cx.turan_all` (W1097, at `n + 1`: the discriminant `4(γ(n+1)² − γ(n)γ(n+2))` is `≥ 0`) and
  `γ(n+2) ≥ 1/(e+1)` (`Cx.jg_gam_pos`, W1078). Proof (`Cx.jh2_core`, generic in the coefficients): for a zero
  `x + iy` of `aX² + bX + c` with `b = 2B`, the identity
  `(a y²)² + y²(B² − ca) = (1/4)·(Im)² − a y²·(Re)` gives `(a y²)² ≤ 0`, so `a y² ≤ 0`, so `y² ≤ 0`, so `y = 0`.

  This is the case `d = 2` of the Jensen-polynomial programme (all `d` would give RH by `Cx.jensen_rh`); `d = 2` is
  classical and does not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgTuranAll
import TDLean.Constructive.CxJgPos1
import TDLean.Constructive.CxJgHyp
import TDLean.Constructive.CxZetaLineZero
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Real part of `(ofR (1·C)·z⁰ + ofR (2·B)·z¹) + ofR (1·A)·z²`, variables `[x, y, A, B, C]`. -/
def jh2Re : RE :=
  .add (.add
    (.add (.mul (.mul (.const (mq 1)) (.var 4)) (.const 1)) (.neg (.mul (.const 0) (.const 0))))
    (.add (.mul (.mul (.const (mq 2)) (.var 3))
        (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))))))
    (.add (.mul (.mul (.const (mq 1)) (.var 2))
        (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0))
          (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1)))))
      (.neg (.mul (.const 0)
        (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1))
          (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))))

/-- Imaginary part of the same quadratic. -/
def jh2Im : RE :=
  .add (.add
    (.add (.mul (.mul (.const (mq 1)) (.var 4)) (.const 0)) (.mul (.const 0) (.const 1)))
    (.add (.mul (.mul (.const (mq 2)) (.var 3))
        (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
      (.mul (.const 0) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))
    (.add (.mul (.mul (.const (mq 1)) (.var 2))
        (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1))
          (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))
      (.mul (.const 0)
        (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0))
          (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))))))

/-- **The discriminant identity**: `(A y²)² + y²(B² − CA) = (1/4)·Im² − A y²·Re` for the quadratic
`C + 2B z + A z²` at `z = x + iy`. -/
theorem jh2_ident (z : Cx) (A B C : R) :
    R.Eqv ((A * (z.im * z.im)) * (A * (z.im * z.im)) + (z.im * z.im) * (B * B + -(C * A)))
      ((R.ofQ (invSucc 3) * ((ofR (R.ofQ (mq 1) * C) * pow z 0 + ofR (R.ofQ (mq 2) * B) * pow z 1)
          + ofR (R.ofQ (mq 1) * A) * pow z 2).im)
        * ((ofR (R.ofQ (mq 1) * C) * pow z 0 + ofR (R.ofQ (mq 2) * B) * pow z 1)
          + ofR (R.ofQ (mq 1) * A) * pow z 2).im
       + -((A * (z.im * z.im)) * ((ofR (R.ofQ (mq 1) * C) * pow z 0 + ofR (R.ofQ (mq 2) * B) * pow z 1)
          + ofR (R.ofQ (mq 1) * A) * pow z 2).re)) :=
  RE.eqv [z.re, z.im, A, B, C]
    (e1 := .add (.mul (.mul (.var 2) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.mul (.var 1) (.var 1))))
      (.mul (.mul (.var 1) (.var 1)) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 4) (.var 2))))))
    (e2 := .add (.mul (.mul (.const (invSucc 3)) jh2Im) jh2Im)
      (.neg (.mul (.mul (.var 2) (.mul (.var 1) (.var 1))) jh2Re))) fun v => by
    simp only [jh2Re, jh2Im, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **Generic core**: a zero of `C + 2B z + A z²` with `A ≥ 1/(e+1)` and `CA ≤ B²` is real. -/
theorem jh2_core (z : Cx) (A B C : R) (e : Nat) (hA : R.Le (R.ofQ (invSucc e)) A)
    (hD : R.Le (C * A) (B * B))
    (h : Eqv ((ofR (R.ofQ (mq 1) * C) * pow z 0 + ofR (R.ofQ (mq 2) * B) * pow z 1)
      + ofR (R.ofQ (mq 1) * A) * pow z 2) (ofR (R.ofQ 0))) : R.Eqv z.im (R.ofQ 0) := by
  have k2 := R.eqv_trans (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl (R.ofQ (invSucc 3))) h.2) h.2)
      (R.neg_respects (R.mul_respects (R.eqv_refl (A * (z.im * z.im))) h.1)))
    (RE.eqv [A, z.im] (e1 := .add (.mul (.mul (.const (invSucc 3)) (.const 0)) (.const 0))
      (.neg (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.const 0)))) (e2 := .const 0) fun v => by qrc)
  have key := R.eqv_trans (jh2_ident z A B C) k2
  have hDn : R.Le (R.ofQ 0) (B * B + -(C * A)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [C * A] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
      fun v => by qrc)) (R.add_le_add hD (R.le_refl _))
  have hT := R.mul_nonneg (R.mul_self_nonneg z.im) hDn
  have hS : R.Le ((A * (z.im * z.im)) * (A * (z.im * z.im))) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(A * (z.im * z.im)) * (A * (z.im * z.im))] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.le_refl _) hT) (R.le_of_eqv key))
  have h1 := le_zero_of_sq hS
  have h2 := R.le_trans (R.mul_le_mul_nonneg hA (R.mul_self_nonneg z.im)) h1
  have h3 : R.Le (z.im * z.im) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.const (mq (e + 1))) (.mul (.const (invSucc e)) (.mul (.var 0) (.var 0)))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg (e + 1)) h2)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (e + 1))) (.const 0)) (e2 := .const 0) fun v => by qrc)))
  have hy1 := le_zero_of_sq h3
  have hy2 : R.Le (-z.im) (R.ofQ 0) := le_zero_of_sq (R.le_trans (R.le_of_eqv (RE.eqv [z.im]
    (e1 := .mul (.neg (.var 0)) (.neg (.var 0))) (e2 := .mul (.var 0) (.var 0)) fun v => by qrc)) h3)
  have hy3 : R.Le (R.ofQ 0) z.im :=
    R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .const 0) (e2 := .add (.neg (.var 0)) (.var 0)) fun v => by qrc))
      (R.le_trans (R.add_le_add hy2 (R.le_refl _))
        (R.le_of_eqv (RE.eqv [z.im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrc)))
  exact R.le_antisymm hy1 hy3

/-- **W1098: every degree-2 Jensen polynomial `J^{2,n}` of `Ξ` is hyperbolic** (unconditional; from the Turán
inequality at `n + 1` and `γ(n+2) > 0`; does not bear on RH, which is open). -/
theorem jhyp2 : ∀ n, JHyp 2 n := fun n z h => by
  obtain ⟨e, he⟩ := jg_gam_pos (n + 1)
  exact jh2_core z (jgam (n + 2)) (jgam (n + 1)) (jgam n) e he
    (turan_all (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) h

end Cx

end TDLean.Constructive
