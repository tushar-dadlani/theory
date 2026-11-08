/-
  TDLean.PureReal.CStirSharp308 -- **H206: the Stirling remainder, sharply, with no axioms at all** (the parts of
  `TDLean.Constructive.CxStirSharp` the height-308 chain uses): `r(z) = (z + ½)(log(z+1) − log z) − 1` (`C.rS`)
  equals `∫_{−1}^{1} (t²/8) · 1/((z+½)P(t)) dt` along `P(t) = z + ½ + t/2` (`C.rS_int`), so
  `|z|² |Im r(z)| ≤ 1/12` and `|z|² |Re r(z)| ≤ 1/12` (`C.rS_im_sharp`, `C.rS_re_sharp`, `C.rS_norm_sharp`).

  Guards: `TDLean/Audit/PureRealWave246.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirPre308
import TDLean.PureReal.CMidpoint2
import TDLean.PureReal.CStir2
import TDLean.PureReal.CStirling

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The path -/

/-- The clamp bound `1 + 1/(2e+3)`. -/
abbrev sbq (e : Nat) : Q := 1 + invSucc (2 * e + 2)

theorem sb_one (e : Nat) : Q.Le 1 (sbq e) := q_le_add 1 _ (Q.invSucc_nonneg _)

theorem sb_nonneg (e : Nat) : Q.Le 0 (sbq e) := Q.le_trans (show Q.Le 0 1 by decide) (sb_one e)

theorem sb_le_two (e : Nat) : Q.Le (sbq e) (qn 2) :=
  Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.invSucc_le_one _)) (show Q.Le (1 + 1) (qn 2) by decide)

theorem sb_symm (e : Nat) : Q.Le (-(sbq e)) (sbq e) :=
  Q.le_trans (Q.neg_le_neg' (sb_nonneg e)) (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-(0 : Q)) 0 by decide)) (sb_nonneg e))

/-- `t` clamped to `[−(1 + 1/(2e+3)), 1 + 1/(2e+3)]`. -/
abbrev scl (e : Nat) (t : R) : R := R.clampQ (-(sbq e)) (sbq e) t

/-- The path `P(t) = z + ½ + t/2` (with `t` clamped). -/
abbrev spth (e : Nat) (z : C) (t : R) : C := z + ofR (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t)

theorem scl_lo (e : Nat) (t : R) : R.Le (R.ofQ (-(sbq e))) (scl e t) := R.clampQ_lo _ _ _
theorem scl_hi (e : Nat) (t : R) : R.Le (scl e t) (R.ofQ (sbq e)) := R.clampQ_hi (sb_symm e) _

theorem scl_abs (e : Nat) (t : R) : R.Le (R.abs (scl e t)) (R.ofQ (sbq e)) :=
  R.abs_le_of_two (scl_lo e t) (scl_hi e t)

theorem scl_abs2 (e : Nat) (t : R) : R.Le (R.abs (scl e t)) (R.ofQ (qn 2)) :=
  R.le_trans (scl_abs e t) (R.ofQ_le (sb_le_two e))

theorem ss_re2  :
    Q.Eqv (-1) (-(qn 1)) := by pring

theorem ofQ_neg1 : R.Eqv (R.ofQ (-1)) (-R.ofQ (qn 1)) :=
  RE.eqv [] (e1 := .const (-1)) (e2 := .neg (.const (qn 1))) fun v => ss_re2 

theorem ss_re3  :
    Q.Eqv (1) (qn 1) := by pring

theorem ofQ_one_mq : R.Eqv (R.ofQ 1) (R.ofQ (qn 1)) :=
  RE.eqv [] (e1 := .const 1) (e2 := .const (qn 1)) fun v => ss_re3 

/-- On `[−1, 1]` the clamp is the identity. -/
theorem scl_eqv (e : Nat) {t : R} (h1 : R.Le (R.ofQ (-1)) t) (h2 : R.Le t (R.ofQ 1)) : R.Eqv (scl e t) t :=
  R.clampQ_eqv (R.le_trans (R.ofQ_le (Q.neg_le_neg' (sb_one e))) h1) (R.le_trans h2 (R.ofQ_le (sb_one e)))

theorem ss_re4 (v0 : Q) :
    Q.Eqv (v0) ((qn (0 + 1)) * (v0)) := by pring

theorem scl_lip (e : Nat) (x y : R) : R.Le (R.abs (scl e x + -scl e y)) (R.ofQ (qn (0 + 1)) * R.abs (x + -y)) :=
  R.le_trans (R.clampQ_lip _ _ x y) (R.le_of_eqv (RE.eqv [R.abs (x + -y)] (e1 := .var 0)
    (e2 := .mul (.const (qn (0 + 1))) (.var 0)) fun v => ss_re4 (v 0)))

theorem ss_sub_alg (z : C) (a b : R) :
    Eqv ((z + ofR a) + -(z + ofR b))
      (ofR (a + -b)) :=
  ⟨RE.eqvQ [(z).re, (z).im, a, b]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 0) (.var 3)))))
      (e2 := (.add (.var 2) (.neg (.var 3))))
      (by decide +kernel),
    RE.eqvQ [(z).re, (z).im, a, b]
      (e1 := (.add (.add (.var 1) (.const 0)) (.neg (.add (.var 1) (.const 0)))))
      (e2 := (.const 0))
      (by decide +kernel)⟩

theorem ss_split_alg (z : C) (u v : R) :
    Eqv (z + ofR (u + v))
      ((z + ofR u) + ofR v) :=
  ⟨RE.eqvQ [(z).re, (z).im, u, v]
      (e1 := (.add (.var 0) (.add (.var 2) (.var 3))))
      (e2 := (.add (.add (.var 0) (.var 2)) (.var 3)))
      (by decide +kernel),
    RE.eqvQ [(z).re, (z).im, u, v]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.add (.add (.var 1) (.const 0)) (.const 0)))
      (by decide +kernel)⟩

theorem ss_gh_alg (iP : C) (h : R) :
    Eqv ((ofR (R.ofQ (invSucc 1)) * iP) * ofR h)
      (iP * ofR (R.ofQ (invSucc 1) * h)) :=
  ⟨RE.eqvQ [(iP).re, (iP).im, h]
      (e1 := (.add (.mul (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0)))))
      (e2 := (.add (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 2))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [(iP).re, (iP).im, h]
      (e1 := (.add (.mul (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const 0)) (.mul (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.var 2))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.const (invSucc 1)) (.var 2)))))
      (by decide +kernel)⟩

theorem ss_pth_alg (z : C) (s : R) :
    Eqv (z + ofR (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * s))
      ((z + ofR (R.ofQ (invSucc 1))) + ofR (R.ofQ (invSucc 1)) * ofR s) :=
  ⟨RE.eqvQ [(z).re, (z).im, s]
      (e1 := (.add (.var 0) (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 2)))))
      (e2 := (.add (.add (.var 0) (.const (invSucc 1))) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
      (by decide +kernel),
    RE.eqvQ [(z).re, (z).im, s]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.add (.add (.var 1) (.const 0)) (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 2)))))
      (by decide +kernel)⟩

def ss_sk1_algL : CE := (.add (.mul (.var 0) (.mul (.ofQ (invSucc 1)) (.mul (.var 3) (.mul (.var 0) (.var 2))))) (.neg (.mul (.ofQ (invSucc 1)) (.mul (.mul (.var 0) (.var 2)) (.mul (.add (.var 0) (.mul (.ofQ (invSucc 1)) (.var 1))) (.var 3))))))
def ss_sk1_algR : CE := (.mul (.mul (.ofQ (-(invSucc 3))) (.var 1)) (.mul (.var 0) (.mul (.var 2) (.var 3))))

theorem ss_sk1_alg (a c ia iP : C) : Eqv (a * (ofR (R.ofQ (invSucc 1)) * (iP * (a * ia))) + -(ofR (R.ofQ (invSucc 1)) * ((a * ia) * ((a + ofR (R.ofQ (invSucc 1)) * c) * iP)))) ((ofR (R.ofQ (-(invSucc 3))) * c) * (a * (ia * iP))) := by
  have e : Eqv (ss_sk1_algL.toC [a, c, ia, iP]) (ss_sk1_algR.toC [a, c, ia, iP]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ss_sk2_algL : CE := (.add (.mul (.mul (.ofQ (invSucc 7)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 3))) (.mul (.var 2) (.mul (.mul (.ofQ (-(invSucc 3))) (.var 1)) (.mul (.add (.var 0) (.mul (.ofQ (invSucc 1)) (.var 1))) (.var 3)))))
def ss_sk2_algR : CE := (.mul (.mul (.ofQ (-(invSucc 3))) (.var 1)) (.mul (.var 0) (.mul (.var 2) (.var 3))))

theorem ss_sk2_alg (a c ia iP : C) : Eqv (ofR (R.ofQ (invSucc 7)) * (c * c) * (ia * iP) + ia * ((ofR (R.ofQ (-(invSucc 3))) * c) * ((a + ofR (R.ofQ (invSucc 1)) * c) * iP))) ((ofR (R.ofQ (-(invSucc 3))) * c) * (a * (ia * iP))) := by
  have e : Eqv (ss_sk2_algL.toC [a, c, ia, iP]) (ss_sk2_algR.toC [a, c, ia, iP]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem ss_w8_alg (s : R) :
    Eqv (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s))
      (ofR (R.ofQ (invSucc 3)) * ofR ((s + -R.ofQ 0) * (s + -R.ofQ 0) * R.ofQ (invSucc 1))) :=
  ⟨RE.eqvQ [s]
      (e1 := (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))))))
      (e2 := (.add (.mul (.const (invSucc 3)) (.mul (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0)))) (.const (invSucc 1)))) (.neg (.mul (.const 0) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [s]
      (e1 := (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.mul (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0)))) (.const (invSucc 1))))))
      (by decide +kernel)⟩

theorem ss_re9 (v0 : Q) :
    Q.Eqv (((-(invSucc 3)) * (v0)) + (-((0) * (0)))) (((-(invSucc 3)) * ((v0) + (-(0)))) + (-((0) * (0)))) := by pring

theorem ss_re10 (v0 : Q) :
    Q.Eqv (((-(invSucc 3)) * (0)) + ((0) * (v0))) (((-(invSucc 3)) * (0)) + ((0) * ((v0) + (-(0))))) := by pring

theorem ss_odd_alg (s : R) :
    Eqv (ofR (R.ofQ (-(invSucc 3))) * ofR s)
      (ofR (R.ofQ (-(invSucc 3))) * ofR (s + -R.ofQ 0)) :=
  ⟨RE.eqv [s]
      (e1 := (.add (.mul (.const (-(invSucc 3))) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := (.add (.mul (.const (-(invSucc 3))) (.add (.var 0) (.neg (.const 0)))) (.neg (.mul (.const 0) (.const 0)))))
      fun v => ss_re9 (v 0),
    RE.eqv [s]
      (e1 := (.add (.mul (.const (-(invSucc 3))) (.const 0)) (.mul (.const 0) (.var 0))))
      (e2 := (.add (.mul (.const (-(invSucc 3))) (.const 0)) (.mul (.const 0) (.add (.var 0) (.neg (.const 0))))))
      fun v => ss_re10 (v 0)⟩

theorem ss_re11  :
    Q.Eqv ((((invSucc 3) * (((((1) + (-(0))) * ((1) + (-(0)))) * ((1) + (-(0)))) * (invSucc 5))) + (-((0) * (0)))) + (-(((invSucc 3) * (((((-1) + (-(0))) * ((-1) + (-(0)))) * ((-1) + (-(0)))) * (invSucc 5))) + (-((0) * (0)))))) (invSucc 11) := by pring

theorem ss_re12  :
    Q.Eqv ((((invSucc 3) * (0)) + ((0) * (((((1) + (-(0))) * ((1) + (-(0)))) * ((1) + (-(0)))) * (invSucc 5)))) + (-(((invSucc 3) * (0)) + ((0) * (((((-1) + (-(0))) * ((-1) + (-(0)))) * ((-1) + (-(0)))) * (invSucc 5)))))) (0) := by pring

theorem ss_cub_alg :
    Eqv (ofR (R.ofQ (invSucc 3)) * ofR ((R.ofQ 1 + -R.ofQ 0) * (R.ofQ 1 + -R.ofQ 0) * (R.ofQ 1 + -R.ofQ 0) * R.ofQ (invSucc 5)) + -(ofR (R.ofQ (invSucc 3)) * ofR ((R.ofQ (-1) + -R.ofQ 0) * (R.ofQ (-1) + -R.ofQ 0) * (R.ofQ (-1) + -R.ofQ 0) * R.ofQ (invSucc 5))))
      (ofR (R.ofQ (invSucc 11))) :=
  ⟨RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 3)) (.mul (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 5)))) (.neg (.mul (.const 0) (.const 0)))) (.neg (.add (.mul (.const (invSucc 3)) (.mul (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 5)))) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.const (invSucc 11)))
      fun v => ss_re11 ,
    RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.mul (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 5))))) (.neg (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.mul (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 5))))))))
      (e2 := (.const 0))
      fun v => ss_re12 ⟩

theorem ss_re13 (v0 v1 : Q) :
    Q.Eqv ((((v0) * ((((1) + (-(0))) * ((1) + (-(0)))) * (invSucc 1))) + (-((v1) * (0)))) + (-(((v0) * ((((-1) + (-(0))) * ((-1) + (-(0)))) * (invSucc 1))) + (-((v1) * (0)))))) (0) := by pring

theorem ss_re14 (v0 v1 : Q) :
    Q.Eqv ((((v0) * (0)) + ((v1) * ((((1) + (-(0))) * ((1) + (-(0)))) * (invSucc 1)))) + (-(((v0) * (0)) + ((v1) * ((((-1) + (-(0))) * ((-1) + (-(0)))) * (invSucc 1)))))) (0) := by pring

theorem ss_quad_alg (D : C) :
    Eqv (D * ofR ((R.ofQ 1 + -R.ofQ 0) * (R.ofQ 1 + -R.ofQ 0) * R.ofQ (invSucc 1)) + -(D * ofR ((R.ofQ (-1) + -R.ofQ 0) * (R.ofQ (-1) + -R.ofQ 0) * R.ofQ (invSucc 1))))
      (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.const 0))
      fun v => ss_re13 (v 0) (v 1),
    RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 1))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 1))))))))
      (e2 := (.const 0))
      fun v => ss_re14 (v 0) (v 1)⟩

theorem ss_re15  :
    Q.Eqv ((((invSucc 1) * (1)) + (-((0) * (0)))) + (-(((invSucc 1) * (-1)) + (-((0) * (0)))))) (1) := by pring

theorem ss_re16  :
    Q.Eqv ((((invSucc 1) * (0)) + ((0) * (1))) + (-(((invSucc 1) * (0)) + ((0) * (-1))))) (0) := by pring

theorem ss_lin_alg :
    Eqv (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 1) + -(ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ (-1))))
      (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.add (.mul (.const (invSucc 1)) (.const (-1))) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.const 1))
      fun v => ss_re15 ,
    RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const 1))) (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const (-1)))))))
      (e2 := (.const 0))
      fun v => ss_re16 ⟩

theorem ss_re17  :
    Q.Eqv ((((-(invSucc 1)) * (1)) + (-((-(0)) * (0)))) + (-(((-(invSucc 1)) * (-1)) + (-((-(0)) * (0)))))) (-(1)) := by pring

theorem ss_re18  :
    Q.Eqv ((((-(invSucc 1)) * (0)) + ((-(0)) * (1))) + (-(((-(invSucc 1)) * (0)) + ((-(0)) * (-1))))) (-(0)) := by pring

theorem ss_linneg_alg :
    Eqv ((-ofR (R.ofQ (invSucc 1))) * ofR (R.ofQ 1) + -((-ofR (R.ofQ (invSucc 1))) * ofR (R.ofQ (-1))))
      (-ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
      (e1 := (.add (.add (.mul (.neg (.const (invSucc 1))) (.const 1)) (.neg (.mul (.neg (.const 0)) (.const 0)))) (.neg (.add (.mul (.neg (.const (invSucc 1))) (.const (-1))) (.neg (.mul (.neg (.const 0)) (.const 0)))))))
      (e2 := (.neg (.const 1)))
      fun v => ss_re17 ,
    RE.eqv []
      (e1 := (.add (.add (.mul (.neg (.const (invSucc 1))) (.const 0)) (.mul (.neg (.const 0)) (.const 1))) (.neg (.add (.mul (.neg (.const (invSucc 1))) (.const 0)) (.mul (.neg (.const 0)) (.const (-1)))))))
      (e2 := (.neg (.const 0)))
      fun v => ss_re18 ⟩

theorem ss_imK_re (n s : R) (Qv : C) :
    R.Eqv (((⟨R.ofQ 0, -n⟩ : C) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (n * (R.ofQ (invSucc 7) * (s * s) * Qv.im)) :=
  RE.eqvQ [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.neg (.var 0)) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 3))))
    (by decide +kernel)

theorem ss_imK2_re (n s : R) (Qv : C) :
    R.Eqv (((⟨R.ofQ 0, n⟩ : C) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (-(n * (R.ofQ (invSucc 7) * (s * s) * Qv.im))) :=
  RE.eqvQ [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.var 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.neg (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 3)))))
    (by decide +kernel)

theorem ss_reK_re (n s : R) (Qv : C) :
    R.Eqv (((⟨n, R.ofQ 0⟩ : C) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (n * (R.ofQ (invSucc 7) * (s * s) * Qv.re)) :=
  RE.eqvQ [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 2))))
    (by decide +kernel)

theorem ss_reK2_re (n s : R) (Qv : C) :
    R.Eqv (((⟨-n, R.ofQ 0⟩ : C) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (-(n * (R.ofQ (invSucc 7) * (s * s) * Qv.re))) :=
  RE.eqvQ [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.neg (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 2)))))
    (by decide +kernel)

theorem ss_w8_re (s : R) :
    R.Eqv ((ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s)).re)
      (R.ofQ (invSucc 7) * (s * s)) :=
  RE.eqvQ [s]
    (e1 := (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))))))
    (e2 := (.mul (.const (invSucc 7)) (.mul (.var 0) (.var 0))))
    (by decide +kernel)

theorem ss_K1I_re (n : R) (I : C) :
    R.Eqv (((⟨R.ofQ 0, -n⟩ : C) * I).re)
      (n * I.im) :=
  RE.eqvQ [n, (I).re, (I).im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.neg (.var 0)) (.var 2)))))
    (e2 := (.mul (.var 0) (.var 2)))
    (by decide +kernel)

theorem ss_K2I_re (n : R) (I : C) :
    R.Eqv (((⟨R.ofQ 0, n⟩ : C) * I).re)
      (-(n * I.im)) :=
  RE.eqvQ [n, (I).re, (I).im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))))
    (e2 := (.neg (.mul (.var 0) (.var 2))))
    (by decide +kernel)

theorem ss_K3I_re (n : R) (I : C) :
    R.Eqv (((⟨n, R.ofQ 0⟩ : C) * I).re)
      (n * I.re) :=
  RE.eqvQ [n, (I).re, (I).im]
    (e1 := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := (.mul (.var 0) (.var 1)))
    (by decide +kernel)

theorem ss_K4I_re (n : R) (I : C) :
    R.Eqv (((⟨-n, R.ofQ 0⟩ : C) * I).re)
      (-(n * I.re)) :=
  RE.eqvQ [n, (I).re, (I).im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := (.neg (.mul (.var 0) (.var 1))))
    (by decide +kernel)


theorem ss_le_add_nn {x y : R} (hy : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)))
    (R.add_le_add (R.le_refl _) hy)

theorem ss_add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (by decide +kernel))) (R.add_le_add ha hb)

section Path

variable {e S : Nat} {z : C}

/-- `Re P(t) ≥ 1/(2e+2)` for every `t`. -/
theorem spth_re (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : R.Le (R.ofQ (invSucc (2 * e + 1))) (spth e z t).re := by
  show R.Le _ (z.re + (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t))
  have h1 : R.Le (-R.ofQ (invSucc (4 * e + 5))) (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc (4 * e + 5))))
      (e2 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-(sbq e))))) fun v => by show Q.Eqv (-(invSucc (4 * e + 5))) ((invSucc 1) + ((invSucc 1) * (-(sbq e)))); pring))
      (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (scl_lo e t)))
  have h2 : R.Le (R.ofQ (invSucc (2 * e + 1))) (R.ofQ (invSucc e) + -R.ofQ (invSucc (4 * e + 5))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * e + 1)))
      (e2 := .add (.add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1)))) (.neg (.const (invSucc (2 * e + 1)))))
      fun v => by show Q.Eqv (invSucc (2 * e + 1)) (((invSucc (2 * e + 1)) + (invSucc (2 * e + 1))) + (-(invSucc (2 * e + 1)))); pring)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (Q.invSucc_anti (Nat.add_le_add (Nat.mul_le_mul_right e (show 2 ≤ 4 by decide)) (show 1 ≤ 5 by decide)))))) ?_
    exact R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1)))) (.neg (.const (invSucc (4 * e + 5)))))
      (e2 := .add (.const (invSucc e)) (.neg (.const (invSucc (4 * e + 5))))) fun v => by show Q.Eqv (((invSucc (2 * e + 1)) + (invSucc (2 * e + 1))) + (-(invSucc (4 * e + 5)))) ((invSucc e) + (-(invSucc (4 * e + 5)))); pring)
  exact R.le_trans h2 (R.add_le_add hz h1)

/-- `‖P(t)‖ ≤ S + 2`. -/
theorem spth_norm (hS : R.Le (n1 z) (R.ofQ (qn S))) (t : R) : R.Le (n1 (spth e z t)) (R.ofQ (qn (S + 2))) := by
  have hx : R.Le (R.abs (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t)) (R.ofQ (qn 2)) := by
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le (c := invSucc 1) (by decide))
      (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (rmul_le2 (R.abs_ofQ_le (c := invSucc 1) (by decide)) (scl_abs2 e t)
        (R.ofQ_le (Q.invSucc_nonneg 1)) (R.abs_nonneg _)))) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (qn 2))))
      (e2 := .const (invSucc 1 + invSucc 1 * qn 2)) fun _ => Q.eqv_refl' _)) (R.ofQ_le (by decide))
  exact R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (n1_ofR _) hx))
    (R.le_of_eqv (mq_addR _ _)))

theorem spth_LD (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) (t : R) : LD (2 * e + 1) (S + 2) (spth e z t) := ⟨spth_re hz t, spth_norm hS t⟩

theorem spth_low (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : R.Le (R.ofQ (invSucc (2 * e + 1))) (n1 (spth e z t)) :=
  R.le_trans (spth_re hz t) (R.le_trans (R.le_abs_self' _) (abs_re_le _))

/-- `P(t)` apart from `0`. -/
abbrev sPa (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : Apart0 (spth e z t) := ⟨2 * e + 1, spth_low hz t⟩

/-- `G(t) = log P(t)`. -/
abbrev sG (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) (t : R) : C := lgD (2 * e + 1) (S + 2) (spth e z t) (spth_LD hz hS t)

/-- `g(t) = ½/P(t)`. -/
abbrev ssg (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : C := ofR (R.ofQ (invSucc 1)) * invA (spth e z t) (sPa hz t)

theorem spth_uci : UCI (spth e z) 1 (fun k => k) := fun k x y _ _ hxy => by
  refine R.le_of_eqv_of_le (n1_respects (ss_sub_alg z _ _)) (R.le_of_eqv_of_le (n1_ofR _) ?_)
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqvQ [scl e x, scl e y]
    (e1 := .add (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0)))
      (.neg (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 1)))))
    (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel))) ?_
  refine R.le_trans (R.abs_mul_le_of (Q.invSucc_nonneg 1) (R.abs_ofQ_le (by decide))) ?_
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.clampQ_lip _ _ x y)) ?_
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hxy) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (invSucc k)))
    (e2 := .const (invSucc 1 * invSucc k)) fun _ => Q.eqv_refl' _)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc 1 * invSucc k) (invSucc k * invSucc 1) by pring))
      (Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg k) (Q.invSucc_le_one 1))
        (Q.le_of_eqv (show Q.Eqv (invSucc k * 1) (invSucc k) by pring)))))

theorem sG_resp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) : ∀ x y, R.Eqv x y → Eqv (sG hz hS x) (sG hz hS y) := fun _ _ h =>
  log_resp _ _ (add_respects (eqv_refl _) (ofR_respects' (R.add_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.clampQ_respects _ _ h)))))

set_option maxHeartbeats 1000000 in
/-- **`G'(t) = g(t)`** on `|t| ≤ 1`, from the derivative of `log`. -/
theorem sG_deriv (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) : HasDerivRM (sG hz hS) (ssg hz) 1 (fun k => lgW (2 * e + 1) (S + 2) k + (2 * e + 2)) := by
  intro k x h hx hh hhk
  have hk1 : R.Le (R.abs h) (R.ofQ (invSucc (lgW (2 * e + 1) (S + 2) k))) :=
    R.le_trans hhk (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have hk2 : R.Le (R.abs h) (R.ofQ (invSucc (2 * e + 2))) :=
    R.le_trans hhk (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have hx1 : R.Le (R.ofQ (-1)) x :=
    R.le_trans (R.le_of_eqv ofQ_neg1) (R.le_trans (R.neg_le_neg hx) (neg_abs_le x))
  have hx2 : R.Le x (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.le_of_le_of_eqv hx (R.eqv_symm ofQ_one_mq))
  have hsx : R.Eqv (scl e x) x := scl_eqv e hx1 hx2
  have hh1 : R.Le (-R.ofQ (invSucc (2 * e + 2))) h := R.le_trans (R.neg_le_neg hk2) (neg_abs_le h)
  have hh2 : R.Le h (R.ofQ (invSucc (2 * e + 2))) := R.le_trans (R.le_abs_self' _) hk2
  have hxh1 : R.Le (R.ofQ (-(sbq e))) (x + h) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(sbq e))) (e2 := .add (.const (-1)) (.neg (.const (invSucc (2 * e + 2)))))
      fun v => by show Q.Eqv (-(sbq e)) ((-1) + (-(invSucc (2 * e + 2)))); pring)) (R.add_le_add hx1 hh1)
  have hxh2 : R.Le (x + h) (R.ofQ (sbq e)) :=
    R.le_trans (R.add_le_add hx2 hh2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (2 * e + 2))))
      (e2 := .const (sbq e)) fun v => by show Q.Eqv ((1) + (invSucc (2 * e + 2))) (sbq e); pring))
  have hsxh : R.Eqv (scl e (x + h)) (x + h) := R.clampQ_eqv hxh1 hxh2
  -- `P(x + h) = P(x) + ½h`
  have eP : Eqv (spth e z (x + h)) (spth e z x + ofR (R.ofQ (invSucc 1) * h)) := by
    refine eqv_trans (add_respects (eqv_refl z) (ofR_respects' (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) hsxh)) (RE.eqvQ [x, h]
        (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
        (e2 := .add (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0))) (.mul (.const (invSucc 1)) (.var 1)))
        (by decide +kernel))))) ?_
    exact eqv_trans (ss_split_alg z _ _) (add_respects (add_respects (eqv_refl z) (ofR_respects'
      (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hsx))))) (eqv_refl _))
  have hLD' : LD (2 * e + 1) (S + 2) (spth e z x + ofR (R.ofQ (invSucc 1) * h)) :=
    ⟨R.le_of_le_of_eqv (spth_LD hz hS (x + h)).1 eP.1, R.le_of_eqv_of_le (n1_respects (eqv_symm eP)) (spth_LD hz hS (x + h)).2⟩
  have hhalf : R.Le (R.abs (R.ofQ (invSucc 1) * h)) (R.abs h) :=
    R.le_trans (R.abs_mul_le_of (Q.invSucc_nonneg 1) (R.abs_ofQ_le (by decide))) (R.le_trans
      (R.mul_le_mul_right_r (R.ofQ_le (by decide : Q.Le (invSucc 1) 1)) (R.abs_nonneg _))
      (R.le_of_eqv (RE.eqvQ [R.abs h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel))))
  have hsmall : R.Le (n1 (ofR (R.ofQ (invSucc 1) * h))) (R.ofQ (invSucc (lgW (2 * e + 1) (S + 2) k))) :=
    R.le_of_eqv_of_le (n1_ofR _) (R.le_trans hhalf hk1)
  have hd := lg_hasDeriv (2 * e + 1) (S + 2) k (spth e z x) (ofR (R.ofQ (invSucc 1) * h)) (spth_LD hz hS x) hLD' hsmall
  have e1 : Eqv (sG hz hS (x + h)) (lgD (2 * e + 1) (S + 2) (spth e z x + ofR (R.ofQ (invSucc 1) * h)) hLD') :=
    log_resp _ _ eP
  have e2 : Eqv (ssg hz x * ofR h) (invA (spth e z x) (apart_of_re (spth_LD hz hS x).1) * ofR (R.ofQ (invSucc 1) * h)) :=
    eqv_trans (ss_gh_alg _ _) (mul_respects (inv_resp (eqv_refl _) _ _) (eqv_refl _))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects e1 (eqv_refl _)) (neg_respects e2))) (R.le_trans hd ?_)
  exact R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg k)) (R.le_of_eqv_of_le (n1_ofR _) hhalf)

theorem ss_addz2 (c : C) : Eqv (c + ofR (R.ofQ 0)) c :=
  ⟨RE.eqvQ [(c).re, (c).im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel),
   RE.eqvQ [(c).re, (c).im] (e1 := .add (.var 1) (.const 0)) (e2 := .var 1) (by decide +kernel)⟩

theorem ss_abs_le {X : R} {c : Q} (h1 : R.Le X (R.ofQ c)) (h2 : R.Le (-X) (R.ofQ c)) : R.Le (R.abs X) (R.ofQ c) :=
  R.abs_le_of_two (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c)) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv (RE.eqvQ [X] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (by decide +kernel))))) h1

theorem ha1 : Q.Le (Q.abs (-1)) (qn 1) := by decide
theorem hb1 : Q.Le (Q.abs 1) (qn 1) := by decide
theorem hab1 : Q.Le (-1) 1 := by decide

/-- **`log(z+1) − log z = ∫_{−1}^{1} ½/P(t) dt`.** -/
theorem ss_re19  :
    Q.Eqv ((invSucc 1) + ((invSucc 1) * (-1))) (0) := by pring

theorem intI_sg (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) {ω : Nat → Nat} (hg : UCI (ssg hz) 1 ω) :
    Eqv (intI (ssg hz) hg ha1 hb1) (lz (z + ofR (R.ofQ 1)) (re_succ1 hz) + -lz z hz) := by
  refine eqv_trans (intI_ftc hg (sG_deriv hz hS) (fun h => sG_resp hz hS _ _ h) (Nat.le_refl 1) ha1 hb1) (add_respects ?_ (neg_respects ?_))
  · refine log_resp _ _ (add_respects (eqv_refl z) (ofR_respects' (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (scl_eqv e (R.ofQ_le hab1) (R.le_refl _)))) ?_)))
    exact RE.eqvQ [] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const 1))) (e2 := .const 1) (by decide +kernel)
  · refine log_resp _ _ (eqv_trans (add_respects (eqv_refl z) (ofR_respects' (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (scl_eqv e (R.le_refl _) (R.ofQ_le hab1)))) ?_))) (ss_addz2 z))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-1)))) (e2 := .const 0) fun v => ss_re19 

end Path


/-! ## Elementary integrals -/

theorem uci_const (c : C) (M : Nat) : UCI (fun _ => c) M (fun k => k) := fun k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero c))) (R.ofQ_le (Q.invSucc_nonneg k))

/-- A `1`-Lipschitz real function gives a uniformly continuous integrand. -/
theorem uci_lip1 {f : R → R} {M : Nat}
    (hf : ∀ x y, R.Le (R.abs (f x + -f y)) (R.ofQ (qn (0 + 1)) * R.abs (x + -y))) :
    UCI (fun t => ofR (f t)) M (fun k => k) := fun k x y _ _ hxy => by
  have e : Eqv (ofR (f x) + -ofR (f y)) (ofR (f x + -f y)) :=
    ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) (by decide +kernel)⟩
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_of_eqv_of_le (n1_ofR _) (R.le_trans (hf x y) ?_))
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hxy) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (qn (0 + 1))) (.const (invSucc k))) (e2 := .const (invSucc k))
    fun _ => show Q.Eqv (qn (0 + 1) * invSucc k) (invSucc k) by pring

theorem uci_id0 : UCI (fun t => ofR (t + -R.ofQ 0)) 1 (fun k => k) :=
  uci_lip1 fun x y => R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [x, y]
    (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.add (.var 1) (.neg (.const 0))))) (e2 := .add (.var 0) (.neg (.var 1)))
    (by decide +kernel))) (RE.eqv [R.abs (x + -y)] (e1 := .var 0) (e2 := .mul (.const (qn (0 + 1))) (.var 0)) fun v => ss_re4 (v 0)))

theorem uci_scl (e : Nat) : UCI (fun t => ofR (scl e t)) 1 (fun k => k) := uci_lip1 (scl_lip e)

/-- `∫_{−1}^{1} ½ dt = 1`. -/
theorem intI_half : Eqv (intI (fun _ => ofR (R.ofQ (invSucc 1))) (uci_const _ 1) ha1 hb1) (ofR (R.ofQ 1)) :=
  eqv_trans (intI_ftc (uci_const _ 1) (lin_hasDerivRM (ofR (R.ofQ (invSucc 1))) 1)
    (fun h => mul_respects (eqv_refl _) (ofR_respects' h)) (Nat.le_refl 1) ha1 hb1) ss_lin_alg

/-- `∫_{−1}^{1} (−½) dt = −1`. -/
theorem intI_mhalf : Eqv (intI (fun _ => -ofR (R.ofQ (invSucc 1))) (uci_const _ 1) ha1 hb1) (-ofR (R.ofQ 1)) :=
  eqv_trans (intI_ftc (uci_const _ 1) (lin_hasDerivRM (-ofR (R.ofQ (invSucc 1))) 1)
    (fun h => mul_respects (eqv_refl _) (ofR_respects' h)) (Nat.le_refl 1) ha1 hb1) ss_linneg_alg

theorem quad_resp (D : C) (m : Q) : ∀ x y, R.Eqv x y → Eqv (quadG D m x) (quadG D m y) := fun _ _ h =>
  mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.mul_respects (R.add_respects h (R.eqv_refl _))
    (R.add_respects h (R.eqv_refl _))) (R.eqv_refl _)))

theorem cub_resp (D : C) (m : Q) : ∀ x y, R.Eqv x y → Eqv (cubG D m x) (cubG D m y) := fun _ _ h =>
  mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.mul_respects (R.mul_respects (R.add_respects h (R.eqv_refl _))
    (R.add_respects h (R.eqv_refl _))) (R.add_respects h (R.eqv_refl _))) (R.eqv_refl _)))

/-- **The odd part integrates to `0`**: `∫_{−1}^{1} (−¼) t dt = 0` (with the clamp). -/
theorem intI_odd (e : Nat) :
    Eqv (intI (fun t => ofR (R.ofQ (-(invSucc 3))) * ofR (scl e t)) (uci_cmul _ (uci_scl e)) ha1 hb1) (ofR (R.ofQ 0)) := by
  refine eqv_trans (intI_congr_on (uci_cmul _ (uci_scl e)) (uci_cmul (ofR (R.ofQ (-(invSucc 3)))) uci_id0) ha1 hb1 ha1 hb1 hab1
    fun q hq1 hq2 => eqv_trans (mul_respects (eqv_refl _) (ofR_respects' (scl_eqv e (R.ofQ_le hq1) (R.ofQ_le hq2)))) (ss_odd_alg _)) ?_
  exact eqv_trans (intI_ftc (uci_cmul _ uci_id0) (quadG_deriv (ofR (R.ofQ (-(invSucc 3)))) 0 1) (fun h => quad_resp _ _ _ _ h) (Nat.le_refl 1) ha1 hb1)
    (ss_quad_alg _)

/-- The weight `t²/8`. -/
abbrev sW (e : Nat) (t : R) : C := ofR (R.ofQ (invSucc 7)) * (ofR (scl e t) * ofR (scl e t))

theorem ss_re20  :
    Q.Eqv ((1) * (qn 1)) (qn 1) := by pring

theorem quadG_dbd (x : R) (hx : R.Le (R.abs x) (R.ofQ (qn 1))) :
    R.Le (n1 (ofR (R.ofQ (invSucc 3)) * ofR (x + -R.ofQ 0))) (R.ofQ (qn 1)) := by
  have h1 : R.Le (n1 (ofR (R.ofQ (invSucc 3)))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (c := 1) (by decide))
  have h2 : R.Le (n1 (ofR (x + -R.ofQ 0))) (R.ofQ (qn 1)) :=
    R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqvQ [x] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) (by decide +kernel))) hx)
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.ofQ_le (by decide)) (n1_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (qn 1))) (e2 := .const (qn 1)) fun v => ss_re20 

theorem uci_quadG : UCI (quadG (ofR (R.ofQ (invSucc 3))) 0) 1
    (fun k => cxM (ofR (R.ofQ (invSucc 3))) * (0 + 1) + (1 + 1) * (k + 1)) :=
  uci_of_derivRM (Nat.le_refl 1) (quadG_deriv (ofR (R.ofQ (invSucc 3))) 0 1) (Bg := 1) quadG_dbd (quad_resp _ _)

/-- **`∫_{−1}^{1} t²/8 dt = 1/12`** (with the clamp), for any modulus of the integrand. -/
theorem intI_sW (e : Nat) {ω : Nat → Nat} (hg : UCI (sW e) 1 ω) : Eqv (intI (sW e) hg ha1 hb1) (ofR (R.ofQ (invSucc 11))) := by
  refine eqv_trans (intI_congr_on hg uci_quadG ha1 hb1 ha1 hb1 hab1 fun q hq1 hq2 => ?_) ?_
  · exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (ofR_respects' (scl_eqv e (R.ofQ_le hq1) (R.ofQ_le hq2)))
      (ofR_respects' (scl_eqv e (R.ofQ_le hq1) (R.ofQ_le hq2))))) (ss_w8_alg _)
  · exact eqv_trans (intI_ftc uci_quadG (cubG_deriv (ofR (R.ofQ (invSucc 3))) (m := 0) (M := 1) (by decide)) (fun h => cub_resp _ _ _ _ h)
      (Nat.le_refl 1) ha1 hb1) ss_cub_alg

/-! ## The integral representation -/

theorem ss_normSq_shift {z : C} (h0 : R.Le (R.ofQ 0) z.re) {s : R} (hs : R.Le (R.ofQ 0) s) :
    R.Le (normSq z) (normSq (z + ofR s)) := by
  show R.Le (z.re * z.re + z.im * z.im) ((z.re + s) * (z.re + s) + (z.im + R.ofQ 0) * (z.im + R.ofQ 0))
  refine R.le_trans (ss_le_add_nn (R.mul_nonneg hs (ss_add_nn (ss_add_nn h0 h0) hs))) (R.le_of_eqv ?_)
  exact RE.eqvQ [z.re, z.im, s] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.add (.add (.var 0) (.var 0)) (.var 2))))
    (e2 := .add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.const 0)) (.add (.var 1) (.const 0)))) (by decide +kernel)
theorem normSq_inv_mul (w : C) (a : Apart0 w) : R.Eqv (normSq w * normSq (invA w a)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (normSq_mul w (invA w a))) (R.eqv_trans (normSq_respects (mul_invA w a)) normSq_one)

section Rep

variable {e S : Nat} {z : C}

theorem zh_re (hz : R.Le (R.ofQ (invSucc e)) z.re) : R.Le (R.ofQ (invSucc e)) (z + ofR (R.ofQ (invSucc 1))).re :=
  R.le_trans hz (ss_le_add_nn (R.ofQ_le (Q.invSucc_nonneg 1)))

/-- `z + ½` apart from `0`. -/
abbrev sPa2 (hz : R.Le (R.ofQ (invSucc e)) z.re) : Apart0 (z + ofR (R.ofQ (invSucc 1))) := apart_of_re (zh_re hz)

/-- `Q(t) = 1/((z+½) P(t))`. -/
abbrev sQ (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : C := invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz) * invA (spth e z t) (sPa hz t)

/-- The integrand `(t²/8) Q(t)`. -/
abbrev sK (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : C := sW e t * sQ hz t

theorem sQ_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : R.Le (n1 (sQ hz t)) (R.ofQ (qn (2 * (e + 1) * (2 * (2 * e + 1 + 1))))) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (n1_invA_le _ _) (n1_invA_le _ _) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (2 * (e + 1)))) (.const (qn (2 * (2 * e + 1 + 1)))))
      (e2 := .const (qn (2 * (e + 1) * (2 * (2 * e + 1 + 1))))) fun v => by show Q.Eqv ((qn (2 * (e + 1))) * (qn (2 * (2 * e + 1 + 1)))) (qn (2 * (e + 1) * (2 * (2 * e + 1 + 1)))); pring)))

theorem sW_bd (e : Nat) (t : R) : R.Le (n1 (sW e t)) (R.ofQ (qn 1)) := by
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 7)) (invSucc 7))))
    (R.le_trans (n1_mul_le _ _) (rmul_le2 (R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t)) (R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.ofQ_le (Q.invSucc_nonneg 7)) (n1_nonneg _)) ?_)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 7)) (.mul (.const (qn 2)) (.const (qn 2))))
    (e2 := .const (invSucc 7 * (qn 2 * qn 2))) fun _ => Q.eqv_refl' _)) (R.ofQ_le (by decide))

/-- The abstract form of the pointwise identity: with `a·ia = 1` and `(a + ½c)·iP = 1`,
  `a·(½ iP) − ½ = (⅛ c²)(ia·iP) + ia·(−¼ c)`. -/
theorem sK_core (a c ia iP : C) (ha : Eqv (a * ia) (ofR (R.ofQ 1)))
    (hP : Eqv ((a + ofR (R.ofQ (invSucc 1)) * c) * iP) (ofR (R.ofQ 1))) :
    Eqv (a * (ofR (R.ofQ (invSucc 1)) * iP) + -ofR (R.ofQ (invSucc 1)))
      (ofR (R.ofQ (invSucc 7)) * (c * c) * (ia * iP) + ia * (ofR (R.ofQ (-(invSucc 3))) * c)) := by
  have one1 : Eqv iP (iP * (a * ia)) := eqv_symm (eqv_trans (mul_respects (eqv_refl _) ha) (mul_one_eqv _))
  have one2 : Eqv (ofR (R.ofQ (invSucc 1))) (ofR (R.ofQ (invSucc 1)) * ((a * ia) * ((a + ofR (R.ofQ (invSucc 1)) * c) * iP))) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects ha hP) (mul_one_eqv _))) (mul_one_eqv _))
  have one3 : Eqv (ofR (R.ofQ (-(invSucc 3))) * c) ((ofR (R.ofQ (-(invSucc 3))) * c) * ((a + ofR (R.ofQ (invSucc 1)) * c) * iP)) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) hP) (mul_one_eqv _))
  refine eqv_trans (add_respects (mul_respects (eqv_refl a) (mul_respects (eqv_refl _) one1)) (neg_respects one2)) ?_
  refine eqv_trans (ss_sk1_alg a c ia iP) (eqv_symm ?_)
  exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl ia) one3)) (ss_sk2_alg a c ia iP)

/-- **The pointwise identity**: `(z+½)·½/P(t) − ½ = (t²/8) Q(t) + (1/(z+½))·(−t/4)`. -/
theorem sK_alg (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) :
    Eqv ((z + ofR (R.ofQ (invSucc 1))) * ssg hz t + -ofR (R.ofQ (invSucc 1)))
      (sK hz t + invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz) * (ofR (R.ofQ (-(invSucc 3))) * ofR (scl e t))) :=
  sK_core (z + ofR (R.ofQ (invSucc 1))) (ofR (scl e t)) (invA _ (sPa2 hz)) (invA _ (sPa hz t)) (mul_invA _ _)
    (eqv_trans (mul_respects (eqv_symm (ss_pth_alg z (scl e t))) (eqv_refl _)) (mul_invA _ _))

set_option maxHeartbeats 1000000 in
/-- **`r(z) = ∫_{−1}^{1} (t²/8) Q(t) dt`**, for any modulus of the integrand. -/
theorem rS_int (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) {ω : Nat → Nat} (hg : UCI (sK hz) 1 ω) :
    Eqv (rS z hz) (intI (sK hz) hg ha1 hb1) := by
  have hq : Eqv (z + ofR (R.ofQ qhalf)) (z + ofR (R.ofQ (invSucc 1))) :=
    add_respects (eqv_refl _) (ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv qhalf invSucc; decide)))
  have u1 := uci_cmul (ofR (R.ofQ (invSucc 1))) (uci_inv (spth_low hz) (spth_uci (e := e) (z := z)))
  have u2 := uci_cmul (z + ofR (R.ofQ (invSucc 1))) u1
  have u3 := uci_const (-ofR (R.ofQ (invSucc 1))) 1
  have u6 := uci_cmul (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (uci_cmul (ofR (R.ofQ (-(invSucc 3)))) (uci_scl e))
  -- `r = (z+½)∫g + ∫(−½)`
  refine eqv_trans (add_respects (mul_respects hq (eqv_symm (intI_sg hz hS u1))) (eqv_symm intI_mhalf)) ?_
  refine eqv_trans (add_respects (eqv_symm (intI_cmul _ u1 u2 ha1 hb1)) (eqv_refl _)) ?_
  refine eqv_trans (eqv_symm (intI_add u2 u3 (uci_add u2 u3) ha1 hb1)) ?_
  -- pointwise rewrite
  refine eqv_trans (intI_congr (uci_add u2 u3) (uci_add hg u6) ha1 hb1 ha1 hb1 fun t => sK_alg hz t) ?_
  refine eqv_trans (intI_add hg u6 (uci_add hg u6) ha1 hb1) ?_
  refine eqv_trans (add_respects (eqv_refl _) (intI_cmul _ (uci_cmul _ (uci_scl e)) u6 ha1 hb1)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (intI_odd e))) ?_
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_zero_r _))) (ss_addz2 _)

/-! ## The bound -/

/-- **`|z|² |Im Q(t)| ≤ 1`** on `[−1, 1]`. -/
theorem ss_re21  :
    Q.Eqv (0) ((invSucc 1) + ((invSucc 1) * (-1))) := by pring

theorem imQ_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) {t : R} (h1 : R.Le (R.ofQ (-1)) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.abs (normSq z * (sQ hz t).im)) (R.ofQ 1) := by
  have hz0 : R.Le (R.ofQ 0) z.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg e)) hz
  have hNa : R.Le (normSq z) (normSq (z + ofR (R.ofQ (invSucc 1)))) := ss_normSq_shift hz0 (R.ofQ_le (Q.invSucc_nonneg 1))
  have hs : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-1))))
      fun v => ss_re21 )) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) ?_))
    exact R.le_of_le_of_eqv h1 (R.eqv_symm (scl_eqv e h1 h2))
  have hNP : R.Le (normSq z) (normSq (spth e z t)) := ss_normSq_shift hz0 hs
  have hia := normSq_inv_mul _ (sPa2 hz)
  have hiP := normSq_inv_mul _ (sPa hz t)
  have hQ := normSq_mul (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (invA (spth e z t) (sPa hz t))
  have hn0 := normSq_nonneg z
  have hXX : R.Le (R.abs (normSq z * (sQ hz t).im) * R.abs (normSq z * (sQ hz t).im)) (R.ofQ 1 * R.ofQ 1) := by
    refine R.le_of_eqv_of_le (st_abs_sq _) (R.le_of_eqv_of_le (RE.eqvQ [normSq z, (sQ hz t).im]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (by decide +kernel)) ?_)
    refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg hn0 hn0) (im_sq_le _)) ?_
    refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg hn0 hn0) (R.le_of_eqv hQ)) ?_
    have hprod : R.Le (normSq z * normSq z) (normSq (z + ofR (R.ofQ (invSucc 1))) * normSq (spth e z t)) :=
      rmul_le2 hNa hNP (normSq_nonneg _) hn0
    refine R.le_trans (R.mul_le_mul_right_r hprod (R.mul_nonneg (normSq_nonneg _) (normSq_nonneg _))) ?_
    refine R.le_of_eqv (R.eqv_trans (RE.eqvQ [normSq (z + ofR (R.ofQ (invSucc 1))), normSq (spth e z t),
      normSq (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)), normSq (invA (spth e z t) (sPa hz t))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      (by decide +kernel)) (R.mul_respects hia hiP))
  exact R.le_of_sq_le_ge1 (R.abs_nonneg _) (R.le_refl _) hXX

/-- **`|z|² |Re Q(t)| ≤ 1`** on `[−1, 1]`. -/
theorem ss_re22  :
    Q.Eqv (0) ((invSucc 1) + ((invSucc 1) * (-1))) := by pring

theorem reQ_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) {t : R} (h1 : R.Le (R.ofQ (-1)) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.abs (normSq z * (sQ hz t).re)) (R.ofQ 1) := by
  have hz0 : R.Le (R.ofQ 0) z.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg e)) hz
  have hNa : R.Le (normSq z) (normSq (z + ofR (R.ofQ (invSucc 1)))) := ss_normSq_shift hz0 (R.ofQ_le (Q.invSucc_nonneg 1))
  have hs : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-1))))
      fun v => ss_re22 )) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) ?_))
    exact R.le_of_le_of_eqv h1 (R.eqv_symm (scl_eqv e h1 h2))
  have hNP : R.Le (normSq z) (normSq (spth e z t)) := ss_normSq_shift hz0 hs
  have hia := normSq_inv_mul _ (sPa2 hz)
  have hiP := normSq_inv_mul _ (sPa hz t)
  have hQ := normSq_mul (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (invA (spth e z t) (sPa hz t))
  have hn0 := normSq_nonneg z
  have hXX : R.Le (R.abs (normSq z * (sQ hz t).re) * R.abs (normSq z * (sQ hz t).re)) (R.ofQ 1 * R.ofQ 1) := by
    refine R.le_of_eqv_of_le (st_abs_sq _) (R.le_of_eqv_of_le (RE.eqvQ [normSq z, (sQ hz t).re]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (by decide +kernel)) ?_)
    refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg hn0 hn0) (re_sq_le _)) ?_
    refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg hn0 hn0) (R.le_of_eqv hQ)) ?_
    have hprod : R.Le (normSq z * normSq z) (normSq (z + ofR (R.ofQ (invSucc 1))) * normSq (spth e z t)) :=
      rmul_le2 hNa hNP (normSq_nonneg _) hn0
    refine R.le_trans (R.mul_le_mul_right_r hprod (R.mul_nonneg (normSq_nonneg _) (normSq_nonneg _))) ?_
    refine R.le_of_eqv (R.eqv_trans (RE.eqvQ [normSq (z + ofR (R.ofQ (invSucc 1))), normSq (spth e z t),
      normSq (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)), normSq (invA (spth e z t) (sPa hz t))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      (by decide +kernel)) (R.mul_respects hia hiP))
  exact R.le_of_sq_le_ge1 (R.abs_nonneg _) (R.le_refl _) hXX

theorem abs1_lo {y : R} (h : R.Le (R.abs y) (R.ofQ (qn 1))) : R.Le (R.ofQ (-1)) y :=
  R.le_trans (R.ofQ_le (show Q.Le (-1) (-(qn 1)) by decide)) (R.neg_le_of_abs_le h)

theorem abs1_hi {y : R} (h : R.Le (R.abs y) (R.ofQ (qn 1))) : R.Le y (R.ofQ 1) :=
  R.le_trans (R.le_abs_self' y) (R.le_trans h (R.ofQ_le (show Q.Le (qn 1) 1 by decide)))

/-- One side of the bound: if `Re(K·sK(t)) ≤ Re sW(t)` on `[−1, 1]` then `Re(K·∫sK) ≤ 1/12`. -/
theorem side_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) {ω : Nat → Nat} (hg : UCI (sK hz) 1 ω) (K : C)
    (hK : ∀ y, R.Le (R.ofQ (-1)) y → R.Le y (R.ofQ 1) → R.Le (K * sK hz y).re (sW e y).re) :
    R.Le (K * intI (sK hz) hg ha1 hb1).re (R.ofQ (invSucc 11)) := by
  have uW := uci_cmul (ofR (R.ofQ (invSucc 7))) (uci_mul (B1 := 2) (B2 := 2) (uci_scl e) (uci_scl e)
    (fun t => R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t)) (fun t => R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t)))
  have e1 := intI_cmul K hg (uci_cmul K hg) ha1 hb1
  refine R.le_of_eqv_of_le (R.eqv_symm e1.1) (R.le_trans (intI_re_monoM (uci_cmul K hg) uW ha1 hb1 hab1 (fun y hy => hK y (abs1_lo hy) (abs1_hi hy))) ?_)
  exact R.le_of_eqv (intI_sW e uW).1

/-- `w·(x·y) ≤ x` when `w ≥ 0`, `x ≥ 0`... packaged: `n·(c·q) ≤ c` from `|n q| ≤ 1`, `0 ≤ c`. -/
theorem side_pt {n c q : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le (R.abs (n * q)) (R.ofQ 1)) : R.Le (n * (c * q)) c :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [n, c, q] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (by decide +kernel))) (R.le_trans (R.mul_le_mul_left hc (R.le_trans (R.le_abs_self' _) h))
      (R.le_of_eqv (RE.eqvQ [c] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))

theorem side_pt' {n c q : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le (R.abs (n * q)) (R.ofQ 1)) : R.Le (-(n * (c * q))) c :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [n, c, q] (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (e2 := .mul (.var 1) (.neg (.mul (.var 0) (.var 2))))
    (by decide +kernel))) (R.le_trans (R.mul_le_mul_left hc (R.le_trans (R.neg_le_abs _) h))
      (R.le_of_eqv (RE.eqvQ [c] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))))

theorem ss_w_nonneg (e : Nat) (t : R) : R.Le (R.ofQ 0) (R.ofQ (invSucc 7) * (scl e t * scl e t)) :=
  R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 7)) (R.mul_self_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **`|z|² |Im r(z)| ≤ 1/12`.** -/
theorem rS_im_sharp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) : R.Le (R.abs (normSq z * (rS z hz).im)) (R.ofQ (invSucc 11)) := by
  have hg := uci_mul (uci_cmul (ofR (R.ofQ (invSucc 7))) (uci_mul (B1 := 2) (B2 := 2) (uci_scl e) (uci_scl e)
    (fun t => R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t)) (fun t => R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t))))
    (uci_cmul (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (uci_inv (spth_low hz) (spth_uci (e := e) (z := z)))) (sW_bd e) (sQ_bd hz)
  have hI := rS_int hz hS hg
  refine R.le_of_eqv_of_le (R.abs_respects (R.mul_respects (R.eqv_refl _) hI.2)) (ss_abs_le ?_ ?_)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K1I_re (normSq z) _)) (side_bd hz hg ⟨R.ofQ 0, -normSq z⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_imK_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt (ss_w_nonneg e y) (imQ_bd hz hy1 hy2)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K2I_re (normSq z) _)) (side_bd hz hg ⟨R.ofQ 0, normSq z⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_imK2_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt' (ss_w_nonneg e y) (imQ_bd hz hy1 hy2)

set_option maxHeartbeats 1000000 in
/-- **`|z|² |Re r(z)| ≤ 1/12`.** -/
theorem rS_re_sharp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) : R.Le (R.abs (normSq z * (rS z hz).re)) (R.ofQ (invSucc 11)) := by
  have hg := uci_mul (uci_cmul (ofR (R.ofQ (invSucc 7))) (uci_mul (B1 := 2) (B2 := 2) (uci_scl e) (uci_scl e)
    (fun t => R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t)) (fun t => R.le_of_eqv_of_le (n1_ofR _) (scl_abs2 e t))))
    (uci_cmul (invA (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (uci_inv (spth_low hz) (spth_uci (e := e) (z := z)))) (sW_bd e) (sQ_bd hz)
  have hI := rS_int hz hS hg
  refine R.le_of_eqv_of_le (R.abs_respects (R.mul_respects (R.eqv_refl _) hI.1)) (ss_abs_le ?_ ?_)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K3I_re (normSq z) _)) (side_bd hz hg ⟨normSq z, R.ofQ 0⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_reK_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt (ss_w_nonneg e y) (reQ_bd hz hy1 hy2)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K4I_re (normSq z) _)) (side_bd hz hg ⟨-normSq z, R.ofQ 0⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_reK2_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt' (ss_w_nonneg e y) (reQ_bd hz hy1 hy2)

/-- **`|z|² ‖r(z)‖ ≤ 1/6`** (`ℓ¹` n1). -/
theorem rS_norm_sharp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (n1 z) (R.ofQ (qn S))) : R.Le (normSq z * n1 (rS z hz)) (R.ofQ (invSucc 5)) := by
  have hn0 := normSq_nonneg z
  have e1 : R.Eqv (normSq z * n1 (rS z hz)) (R.abs (normSq z * (rS z hz).re) + R.abs (normSq z * (rS z hz).im)) := by
    show R.Eqv (normSq z * (R.abs (rS z hz).re + R.abs (rS z hz).im)) _
    refine R.eqv_trans (RE.eqvQ [normSq z, R.abs (rS z hz).re, R.abs (rS z hz).im]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (by decide +kernel)) ?_
    refine R.add_respects ?_ ?_
    · exact R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' hn0) (R.eqv_refl _)))
    · exact R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' hn0) (R.eqv_refl _)))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add (rS_re_sharp hz hS) (rS_im_sharp hz hS)) (R.le_of_eqv ?_))
  exact RE.eqvQ [] (e1 := .add (.const (invSucc 11)) (.const (invSucc 11))) (e2 := .const (invSucc 5)) (by decide +kernel)

end Rep

end C

end TDLean.PureReal
