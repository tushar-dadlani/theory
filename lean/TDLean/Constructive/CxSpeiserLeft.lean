/-
  TDLean.Constructive.CxSpeiserLeft -- **the sign of `ξ′/ξ` left of the critical line, from the sign statement
  `Cx.XiSign`** (consequences of the hypothesis `XiSign`; one direction only; RH stays open).

  `Cx.XiSign` (`CxMonoSDef`) is the statement `Re (ξ′(w)·conj ξ(w)) ≥ 0` for `Re w ≥ 1/4` (coordinate `w = s/2` of
  `Cx.Xi`). Classically it is a consequence of RH (`|ξ|` increases to the right of the critical line). It is a
  hypothesis here: this module does not prove it and does not use RH.

  * **`Cx.sp_sign_left`**: under `XiSign`, `Re (ξ′(w)·conj ξ(w)) ≤ 0` for `Re w ≤ 1/4`, by the symmetries
    `ξ(1/2 − w) = ξ(w)` and `ξ′(1/2 − w) = −ξ′(w)`.
  * `Cx.sp_quot_nonpos`: `Re (D/X) ≤ 0` from `Re (D·conj X) ≤ 0`; **`Cx.sp_quot_left`**: under `XiSign`,
    `Re ξ′/ξ(w) ≤ 0` for `Re w ≤ 1/4`, wherever `ξ(w)` is apart from `0`.
  * Elementary bounds: `Cx.sp_sq_low` (`a² ≤ y²` from `0 ≤ a ≤ |y|`), `Cx.sp_inv_le` (`1/N ≤ 1/(c+1)` from
    `N ≥ c + 1`), `R.sp_prod_low`, **`Cx.sp_pole_re`** (`Re 1/(w − 1/2) ≥ −1/72` for `Re w ≥ 0`, `|Im w| ≥ 6`),
    `R.sp_isolate` (a bound for the last term of a sum that is `≤ 0`).

  Scope: statements under the hypothesis `XiSign`; no converse is claimed, and `XiSign` is not proved here.
  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoSDef
import TDLean.Constructive.CxLogdFESign
import TDLean.Constructive.CxXiFarSign

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `t ≤ −l` from `a + b + (c + d + t) ≤ 0` and `l ≤ (a + b) + (c + d)`. -/
theorem R.sp_isolate {a b c d t : R} {l : Q} (h : R.Le (a + b + (c + d + t)) (R.ofQ 0))
    (hl : R.Le (R.ofQ l) ((a + b) + (c + d))) : R.Le t (R.ofQ (-l)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a, b, c, d, t] (e1 := .var 4)
      (e2 := .add (.add (.add (.var 0) (.var 1)) (.add (.add (.var 2) (.var 3)) (.var 4)))
        (.neg (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))) fun v => by qring))
    (R.le_trans (R.add_le_add h (R.neg_le_neg hl))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const l))) (e2 := .const (-l))
        fun _ => by qringc)))

/-- `−1/72 ≤ x·I` from `x ≥ −1/2` and `0 ≤ I ≤ 1/36`. -/
theorem R.sp_prod_low {x I : R} (hx : R.Le (R.ofQ 0) (x + R.ofQ (invSucc 1))) (hI0 : R.Le (R.ofQ 0) I)
    (hI : R.Le I (R.ofQ (invSucc 35))) : R.Le (R.ofQ (-invSucc 71)) (x * I) := by
  have h1 : R.Le (R.ofQ 0) ((x + R.ofQ (invSucc 1)) * I) := R.mul_nonneg hx hI0
  have h2 : R.Le (R.ofQ (invSucc 1) * I) (R.ofQ (invSucc 1) * R.ofQ (invSucc 35)) :=
    R.mul_le_mul_ofQ (invSucc_nonneg 1) hI
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc 71))
      (e2 := .add (.const 0) (.neg (.mul (.const (invSucc 1)) (.const (invSucc 35)))))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.le_trans (R.add_le_add h1 (R.neg_le_neg h2))
      (R.le_of_eqv (RE.eqv [x, I]
        (e1 := .add (.mul (.add (.var 0) (.const (invSucc 1))) (.var 1)) (.neg (.mul (.const (invSucc 1)) (.var 1))))
        (e2 := .mul (.var 0) (.var 1)) fun v => by qrpr)))

namespace Cx

/-! ## The sign left of the line -/

/-- `1/4 ≤ Re (1/2 − w)` for `Re w ≤ 1/4`. -/
theorem sp_refl_re {w : Cx} (hw : R.Le w.re (R.ofQ (invSucc 3))) : R.Le (R.ofQ (invSucc 3)) (hf + -w).re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
    (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg hw))

/-- **The sign left of the line**: under `XiSign`, `Re (ξ′(w)·conj ξ(w)) ≤ 0` for `Re w ≤ 1/4`. -/
theorem sp_sign_left (hSg : XiSign) {w : Cx} (hw : R.Le w.re (R.ofQ (invSucc 3))) :
    R.Le (Xid w * conj (Xi w)).re (R.ofQ 0) := by
  have h : R.Le (R.ofQ 0) (Xid (hf + -w) * conj (Xi (hf + -w))).re := hSg (hf + -w) (sp_refl_re hw)
  have e : Eqv (Xid (hf + -w) * conj (Xi (hf + -w))) (-(Xid w * conj (Xi w))) :=
    eqv_trans (mul_respects (Xid_symm w) (conj_resp (Xi_symm w))) (lf3_alg _ _)
  have h2 : R.Le (R.ofQ 0) (-(Xid w * conj (Xi w)).re) := R.le_of_le_of_eqv h e.1
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv h2 (RE.eqv [(Xid w * conj (Xi w)).re] (e1 := .neg (.var 0))
    (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc))

theorem sp_quot_alg (d e x y I : R) : R.Eqv (d * (x * I) + -(e * -(y * I))) ((d * x + -(e * -y)) * I) :=
  RE.eqv [d, e, x, y, I]
    (e1 := .add (.mul (.var 0) (.mul (.var 2) (.var 4))) (.neg (.mul (.var 1) (.neg (.mul (.var 3) (.var 4))))))
    (e2 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.neg (.var 3))))) (.var 4))
    fun v => by qring

/-- `Re (D/X) ≤ 0` from `Re (D·conj X) ≤ 0`. -/
theorem sp_quot_nonpos {D X : Cx} (a : Apart0 X) (h : R.Le (D * conj X).re (R.ofQ 0)) :
    R.Le (D * inv X a).re (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (sp_quot_alg D.re D.im X.re X.im (R.inv (normSq X) (normSqPB a))))
    (R.le_trans (R.mul_le_mul_nonneg h (R.inv_nonneg _ _))
      (R.le_of_eqv (RE.eqv [R.inv (normSq X) (normSqPB a)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
        fun v => by qringc)))

/-- **The logarithmic derivative left of the line**: under `XiSign`, `Re ξ′/ξ(w) ≤ 0` for `Re w ≤ 1/4`, wherever
  `ξ(w)` is apart from `0`. -/
theorem sp_quot_left (hSg : XiSign) {w : Cx} (hw : R.Le w.re (R.ofQ (invSucc 3))) (aX : Apart0 (Xi w)) :
    R.Le (Xid w * inv (Xi w) aX).re (R.ofQ 0) :=
  sp_quot_nonpos aX (sp_sign_left hSg hw)

/-! ## Elementary bounds -/

/-- `a² ≤ y²` from `0 ≤ a ≤ |y|`. -/
theorem sp_sq_low {y : R} {a : Q} (ha : Q.Le 0 a) (h : R.Le (R.ofQ a) (R.abs y)) :
    R.Le (R.ofQ a * R.ofQ a) (y * y) :=
  R.le_trans (rmul_le2 h h (R.abs_nonneg y) (R.ofQ_le ha))
    (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv y y)) (R.abs_of_nonneg (R.mul_self_nonneg y))))

/-- `1/N ≤ 1/(c+1)` from `N ≥ c + 1`. -/
theorem sp_inv_le {N : R} (hN : R.PosBound N) {c : Nat} (h : R.Le (R.ofQ (mq (c + 1))) N) :
    R.Le (R.inv N hN) (R.ofQ (invSucc c)) := by
  have hI : R.Le (R.ofQ 0) (R.inv N hN) := R.inv_nonneg N hN
  have h1 : R.Le (R.ofQ (mq (c + 1)) * R.inv N hN) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg h hI) (R.le_of_eqv (R.mul_inv N hN))
  have h2 : R.Le (R.ofQ (invSucc c) * (R.ofQ (mq (c + 1)) * R.inv N hN)) (R.ofQ (invSucc c) * R.ofQ 1) :=
    R.mul_le_mul_ofQ (invSucc_nonneg c) h1
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.inv N hN] (e1 := .var 0)
    (e2 := .mul (.const (invSucc c)) (.mul (.const (mq (c + 1))) (.var 0))) fun v => by qrpr))
    (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc c)) (.const 1))
      (e2 := .const (invSucc c)) fun v => by qrpr)))

/-- **`Re 1/(w − 1/2) ≥ −1/72`** for `Re w ≥ 0`, `|Im w| ≥ 6`: `Re (w − 1/2) ≥ −1/2` and `|w − 1/2|² ≥ 36`. -/
theorem sp_pole_re {w : Cx} (a : Apart0 (w + -hf)) (h0 : R.Le (R.ofQ 0) w.re)
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) : R.Le (R.ofQ (-invSucc 71)) (inv (w + -hf) a).re := by
  have hy' : R.Le (R.ofQ (mq (5 + 1))) (R.abs (w + -hf).im) :=
    R.le_of_le_of_eqv hy (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
      fun v => by qr2))
  have hN : R.Le (R.ofQ (mq (35 + 1))) (normSq (w + -hf)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (35 + 1)))
      (e2 := .add (.const 0) (.mul (.const (mq (5 + 1))) (.const (mq (5 + 1)))))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
      (R.add_le_add (R.mul_self_nonneg _) (sp_sq_low (by decide) hy'))
  have hr : R.Le (R.ofQ 0) ((w + -hf).re + R.ofQ (invSucc 1)) :=
    R.le_trans h0 (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 1))) fun v => by qrpr))
  show R.Le (R.ofQ (-invSucc 71)) ((w + -hf).re * R.inv (normSq (w + -hf)) (normSqPB a))
  exact R.sp_prod_low hr (R.inv_nonneg _ _) (sp_inv_le _ hN)

end Cx

end TDLean.Constructive
