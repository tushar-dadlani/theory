/-
  TDLean.PureReal.CMidpoint3 -- **H126: the third-order midpoint rule with the weighted remainder, with no axioms at
  all** (the parts of `TDLean.Constructive.CxMidpoint3` the RH chain uses): if `g` is within `K(x − m)⁴` of its cubic
  Taylor polynomial on the piece, `|∫ g − (2δ g(m) + D₂δ³/3)| ≤ (2/5) K δ⁵` (**`C.midpt3`**): the cubic term
  integrates to `0` (`C.intI_cub_zero`, from `D(x − m)⁴/24`), the dominating `K(x − m)⁴` to `2Kδ⁵/5`
  (`C.intI_four`, from `D(x − m)⁵/5`); the comparison is `R.integral_dom2` of `CIntDom`.

  Guards: `TDLean/Audit/PureRealWave166.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMidpoint2
import TDLean.PureReal.CIntDom

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `D(x − m)⁴/24`, `D(x − m)⁴`, `D(x − m)⁵/5`. -/
abbrev quarG (D : C) (m : Q) (x : R) : C :=
  D * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 23))
abbrev fourG (D : C) (m : Q) (x : R) : C :=
  D * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m))
abbrev quintG (D : C) (m : Q) (x : R) : C :=
  D * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 4))

theorem cub_diff_alg (D : C) (m : Q) (x y : R) :
    Eqv (((D * ofR ((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * R.ofQ (invSucc 5))) + (-(D * ofR ((((y + (-R.ofQ (m))) * (y + (-R.ofQ (m)))) * (y + (-R.ofQ (m)))) * R.ofQ (invSucc 5)))))) ((D * ofR (((x + (-y)) * ((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) + ((x + (-R.ofQ (m))) * (y + (-R.ofQ (m))))) + ((y + (-R.ofQ (m))) * (y + (-R.ofQ (m)))))) * R.ofQ (invSucc 5)))) :=
  ⟨RE.eqvQ [(D).re, (D).im, x, y, R.ofQ m]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.mul (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4))))) (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [(D).re, (D).im, x, y, R.ofQ m]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4)))) (.const (invSucc 5))))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4))))) (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))))) (.const (invSucc 5))))))
      (by decide +kernel)⟩
theorem four_diff_alg (D : C) (m : Q) (x y : R) :
    Eqv (((D * ofR ((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m))))) + (-(D * ofR ((((y + (-R.ofQ (m))) * (y + (-R.ofQ (m)))) * (y + (-R.ofQ (m)))) * (y + (-R.ofQ (m)))))))) ((D * ofR ((x + (-y)) * ((((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) + (((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (y + (-R.ofQ (m))))) + (((x + (-R.ofQ (m))) * (y + (-R.ofQ (m)))) * (y + (-R.ofQ (m))))) + (((y + (-R.ofQ (m))) * (y + (-R.ofQ (m)))) * (y + (-R.ofQ (m)))))))) :=
  ⟨RE.eqvQ [(D).re, (D).im, x, y, R.ofQ m]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4))))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4))))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.add (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4))))) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4))))) (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4))))))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [(D).re, (D).im, x, y, R.ofQ m]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4)))))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.add (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4))))) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4))))) (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.add (.var 3) (.neg (.var 4)))))))))
      (by decide +kernel)⟩
theorem quar_alg (D : C) (m : Q) (x h : R) :
    Eqv ((((D * ofR ((((((x + h) + (-R.ofQ (m))) * ((x + h) + (-R.ofQ (m)))) * ((x + h) + (-R.ofQ (m)))) * ((x + h) + (-R.ofQ (m)))) * R.ofQ (invSucc 23))) + (-(D * ofR (((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * R.ofQ (invSucc 23))))) + (-((D * ofR ((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * R.ofQ (invSucc 5))) * ofR (h))))) ((D * ofR (((((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * h) * h) * R.ofQ (invSucc 3)) + (((((x + (-R.ofQ (m))) * h) * h) * h) * R.ofQ (invSucc 5))) + ((((h * h) * h) * h) * R.ofQ (invSucc 23))))) :=
  ⟨RE.eqvQ [(D).re, (D).im, x, h, R.ofQ m]
      (e1 := (.add (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.var 4))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.const (invSucc 23)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 23)))) (.neg (.mul (.var 1) (.const 0)))))) (.neg (.add (.mul (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))) (.var 3)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5))))) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.const (invSucc 3))) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.var 3)) (.var 3)) (.var 3)) (.const (invSucc 5)))) (.mul (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.var 3)) (.const (invSucc 23))))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [(D).re, (D).im, x, h, R.ofQ m]
      (e1 := (.add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.var 4))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.const (invSucc 23))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 23))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5))))) (.var 3))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.add (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.const (invSucc 3))) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.var 3)) (.var 3)) (.var 3)) (.const (invSucc 5)))) (.mul (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.var 3)) (.const (invSucc 23)))))))
      (by decide +kernel)⟩
theorem quint_alg (D : C) (m : Q) (x h : R) :
    Eqv ((((D * ofR (((((((x + h) + (-R.ofQ (m))) * ((x + h) + (-R.ofQ (m)))) * ((x + h) + (-R.ofQ (m)))) * ((x + h) + (-R.ofQ (m)))) * ((x + h) + (-R.ofQ (m)))) * R.ofQ (invSucc 4))) + (-(D * ofR ((((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * R.ofQ (invSucc 4))))) + (-((D * ofR ((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m))))) * ofR (h))))) ((D * ofR (((((((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * h) * h) + (((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * (x + (-R.ofQ (m)))) * h) * h)) + ((((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * h) * h) * h) + (((((x + (-R.ofQ (m))) * (x + (-R.ofQ (m)))) * h) * h) * h))) + (((((x + (-R.ofQ (m))) * h) * h) * h) * h)) + (((((h * h) * h) * h) * h) * R.ofQ (invSucc 4))))) :=
  ⟨RE.eqvQ [(D).re, (D).im, x, h, R.ofQ m]
      (e1 := (.add (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.var 4))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.const (invSucc 4)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 4)))) (.neg (.mul (.var 1) (.const 0)))))) (.neg (.add (.mul (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4))))) (.neg (.mul (.var 1) (.const 0)))) (.var 3)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))))) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3))) (.add (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.var 3)) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.var 3)))) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.var 3)) (.var 3)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.var 3)) (.var 3)) (.const (invSucc 4))))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [(D).re, (D).im, x, h, R.ofQ m]
      (e1 := (.add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.var 4))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.const (invSucc 4))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 4))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4))))) (.neg (.mul (.var 1) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))))) (.var 3))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3))) (.add (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.var 3)) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.var 3)) (.var 3)) (.var 3)))) (.mul (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.var 3)) (.var 3)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.var 3)) (.var 3)) (.const (invSucc 4)))))))
      (by decide +kernel)⟩
theorem m3_re1 (v0 v1 m δ : Q) :
    Q.Eqv ((((v0) * ((((((m + δ) + (-(m))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * (invSucc 23))) + (-((v1) * (0)))) + (-(((v0) * ((((((m + -δ) + (-(m))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * (invSucc 23))) + (-((v1) * (0)))))) (0) := by pring

theorem m3_re2 (v0 v1 m δ : Q) :
    Q.Eqv ((((v0) * (0)) + ((v1) * ((((((m + δ) + (-(m))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * (invSucc 23)))) + (-(((v0) * (0)) + ((v1) * ((((((m + -δ) + (-(m))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * (invSucc 23)))))) (0) := by pring

theorem quar_ends_alg (D : C) (m δ : Q) :
    Eqv (((D * ofR (((((R.ofQ (m + δ) + (-R.ofQ (m))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * R.ofQ (invSucc 23))) + (-(D * ofR (((((R.ofQ (m + -δ) + (-R.ofQ (m))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * R.ofQ (invSucc 23)))))) (ofR (R.ofQ (0))) :=
  ⟨RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.add (.const (m + δ)) (.neg (.const (m)))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.const (invSucc 23)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.add (.const (m + -δ)) (.neg (.const (m)))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.const (invSucc 23)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.const (0)))
      fun v => m3_re1 (v 0) (v 1) m δ,
    RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.add (.const (m + δ)) (.neg (.const (m)))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.const (invSucc 23))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.add (.const (m + -δ)) (.neg (.const (m)))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.const (invSucc 23))))))))
      (e2 := (.const 0))
      fun v => m3_re2 (v 0) (v 1) m δ⟩
theorem m3_re3 (v0 v1 m δ : Q) :
    Q.Eqv ((((v0) * (((((((m + δ) + (-(m))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * (invSucc 4))) + (-((v1) * (0)))) + (-(((v0) * (((((((m + -δ) + (-(m))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * (invSucc 4))) + (-((v1) * (0)))))) (((v0) * (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4))) + (-((v1) * (0)))) := by pring

theorem m3_re4 (v0 v1 m δ : Q) :
    Q.Eqv ((((v0) * (0)) + ((v1) * (((((((m + δ) + (-(m))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * ((m + δ) + (-(m)))) * (invSucc 4)))) + (-(((v0) * (0)) + ((v1) * (((((((m + -δ) + (-(m))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * ((m + -δ) + (-(m)))) * (invSucc 4)))))) (((v0) * (0)) + ((v1) * (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) := by pring

theorem quint_ends_alg (D : C) (m δ : Q) :
    Eqv (((D * ofR ((((((R.ofQ (m + δ) + (-R.ofQ (m))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * (R.ofQ (m + δ) + (-R.ofQ (m)))) * R.ofQ (invSucc 4))) + (-(D * ofR ((((((R.ofQ (m + -δ) + (-R.ofQ (m))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * (R.ofQ (m + -δ) + (-R.ofQ (m)))) * R.ofQ (invSucc 4)))))) ((D * ofR (R.ofQ (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4))))) :=
  ⟨RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.mul (.add (.const (m + δ)) (.neg (.const (m)))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.const (invSucc 4)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.mul (.mul (.add (.const (m + -δ)) (.neg (.const (m)))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.const (invSucc 4)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.const (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) (.neg (.mul (.var 1) (.const 0)))))
      fun v => m3_re3 (v 0) (v 1) m δ,
    RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.mul (.add (.const (m + δ)) (.neg (.const (m)))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.add (.const (m + δ)) (.neg (.const (m))))) (.const (invSucc 4))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.mul (.mul (.add (.const (m + -δ)) (.neg (.const (m)))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.add (.const (m + -δ)) (.neg (.const (m))))) (.const (invSucc 4))))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4))))))
      fun v => m3_re4 (v 0) (v 1) m δ⟩
theorem quarG_respects (D : C) (m : Q) (x y : R) (h : R.Eqv x y) : Eqv (quarG D m x) (quarG D m y) :=
  have e := R.add_respects h (R.eqv_refl (-R.ofQ m))
  mul_respects (eqv_refl D) (ofR_respects' (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects e e) e) e)
    (R.eqv_refl _)))

theorem fourG_respects (D : C) (m : Q) (x y : R) (h : R.Eqv x y) : Eqv (fourG D m x) (fourG D m y) :=
  have e := R.add_respects h (R.eqv_refl (-R.ofQ m))
  mul_respects (eqv_refl D) (ofR_respects' (R.mul_respects (R.mul_respects (R.mul_respects e e) e) e))

theorem quintG_respects (D : C) (m : Q) (x y : R) (h : R.Eqv x y) : Eqv (quintG D m x) (quintG D m y) :=
  have e := R.add_respects h (R.eqv_refl (-R.ofQ m))
  mul_respects (eqv_refl D) (ofR_respects' (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects
    (R.mul_respects e e) e) e) e) (R.eqv_refl _)))

/-! ## Absolute values of monomials -/

theorem abs_mul3 (a b c : R) : R.Eqv (R.abs (a * b * c)) (R.abs a * R.abs b * R.abs c) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_mul_eqv _ _) (R.eqv_refl _))

theorem abs_mul4 (a b c d : R) : R.Eqv (R.abs (a * b * c * d)) (R.abs a * R.abs b * R.abs c * R.abs d) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (abs_mul3 _ _ _) (R.eqv_refl _))

theorem abs_mul5 (a b c d e : R) :
    R.Eqv (R.abs (a * b * c * d * e)) (R.abs a * R.abs b * R.abs c * R.abs d * R.abs e) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (abs_mul4 _ _ _ _) (R.eqv_refl _))

theorem abs_mul6 (a b c d e f : R) :
    R.Eqv (R.abs (a * b * c * d * e * f)) (R.abs a * R.abs b * R.abs c * R.abs d * R.abs e * R.abs f) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (abs_mul5 _ _ _ _ _) (R.eqv_refl _))

/-- The common tail of the derivative and continuity proofs: a bound `B·(stuff)` on the real part,
with `B = cxM D * c`. -/
theorem norm_D_ofR_le (D : C) {t s : R} {c : Nat} (hs : R.Le (R.ofQ 0) s) (hr : R.Le (R.abs t) (R.ofQ (qn c) * s)) :
    R.Le (n1 (D * ofR t)) (R.ofQ (qn (cxM D * c)) * s) := by
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (n1_le_cxM D) (n1_nonneg _))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv_of_le (n1_ofR _) hr)) (R.le_of_eqv ?_)))
  exact RE.eqv [s] (e1 := .mul (.const (qn (cxM D))) (.mul (.const (qn c)) (.var 0)))
    (e2 := .mul (.const (qn (cxM D * c))) (.var 0)) fun v => by show Q.Eqv ((qn (cxM D)) * ((qn c) * (v 0))) ((qn (cxM D * c)) * (v 0)); generalize v 0 = v0; pring

/-- The modulus step: `B/(B(k+1)+1) ≤ 1/(k+1)`. -/
theorem modulus_step (B k : Nat) {s : R} (hs : R.Le (R.ofQ 0) s) (h : R.Le s (R.ofQ (invSucc (B * (k + 1))))) :
    R.Le (R.ofQ (qn B) * s) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h) (R.le_of_eqv_of_le (R.ofQ_mulE _ _)
    (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))

/-! ## `D(x − m)³/6`: continuity and the antiderivative -/

/-- `D(x − m)³/6` is uniformly continuous on `[−M, M]`, `|m| ≤ M`. -/
theorem m3_re5 (v0 : Q) (M : Nat) :
    Q.Eqv (((v0) * ((qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M))) * (invSucc 5)) ((qn (2 * (M * M))) * (v0)) := by pring

theorem uci_cub (D : C) {m : Q} {M : Nat} (hm : Q.Le (Q.abs m) (qn M)) :
    UCI (cubG D m) M (fun k => cxM D * (2 * (M * M)) * (k + 1)) := by
  intro k x y hx hy hxy
  have e := cub_diff_alg D m x y
  have hu := abs_sub_le hx hm
  have hv := abs_sub_le hy hm
  have hu0 := R.abs_nonneg (x + -R.ofQ m)
  have hv0 := R.abs_nonneg (y + -R.ofQ m)
  have hd := R.abs_nonneg (x + -y)
  have hs : R.Le (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) + (x + -R.ofQ m) * (y + -R.ofQ m) + (y + -R.ofQ m) * (y + -R.ofQ m)))
      (R.ofQ ((qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (prod_hi hu hu hu0 hu0))
      (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (prod_hi hu hv hu0 hv0))))
      (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (prod_hi hv hv hv0 hv0))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const ((qn M + qn M) * (qn M + qn M))) (.const ((qn M + qn M) * (qn M + qn M))))
          (.const ((qn M + qn M) * (qn M + qn M))))
        (e2 := .const ((qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M)))
        fun _ => Q.eqv_refl' _)))
  have hr : R.Le (R.abs ((x + -y) * ((x + -R.ofQ m) * (x + -R.ofQ m) + (x + -R.ofQ m) * (y + -R.ofQ m) +
      (y + -R.ofQ m) * (y + -R.ofQ m)) * R.ofQ (invSucc 5))) (R.ofQ (qn (2 * (M * M))) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (abs_mul3 _ _ _) (R.mul_respects (R.eqv_refl _)
      (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 5))))) ?_
    exact R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left hd hs) (R.ofQ_le (Q.invSucc_nonneg 5)))
      (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
        (e1 := .mul (.mul (.var 0) (.const ((qn M + qn M) * (qn M + qn M) + (qn M + qn M) * (qn M + qn M) +
          (qn M + qn M) * (qn M + qn M)))) (.const (invSucc 5)))
        (e2 := .mul (.const (qn (2 * (M * M)))) (.var 0)) fun v => m3_re5 (v 0) M))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (norm_D_ofR_le D hd hr) (modulus_step _ k hd hxy))

/-- `D(x − m)⁴/24` has derivative `D(x − m)³/6` on `[−M, M]`, `|m| ≤ M`. -/
theorem m3_re6 (v0 : Q) (M : Nat) :
    Q.Eqv (((((qn M + qn M) * (qn M + qn M) * invSucc 3) * (v0)) + (((qn M + qn M) * qn M * invSucc 5) * (v0))) + ((qn M * qn M * invSucc 23) * (v0))) (((invSucc 23 * qn 33) * ((qn M) * (qn M))) * (v0)) := by pring

theorem m3_re7 (v0 : Q) (M : Nat) :
    Q.Eqv (((qn 2) * ((qn M) * (qn M))) * (v0)) ((qn (2 * (M * M))) * (v0)) := by pring

theorem quarG_deriv (D : C) {m : Q} {M : Nat} (hm : Q.Le (Q.abs m) (qn M)) :
    HasDerivRM (quarG D m) (cubG D m) M (fun k => cxM D * (2 * (M * M)) * (k + 1)) := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hu := abs_sub_le hx hm
  have hu0 := R.abs_nonneg (x + -R.ofQ m)
  have hhh := R.mul_nonneg ha ha
  -- `|u²h²/4 + uh³/6 + h⁴/24| ≤ (4M²/4 + 2M²/6 + M²/24)|h|² ≤ 2M²|h|²`
  have e1 : R.Eqv (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * h * h * R.ofQ (invSucc 3)))
      (R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * R.ofQ (invSucc 3) * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul5 _ _ _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 3))))
      (RE.eqvQ [R.abs (x + -R.ofQ m), R.abs h] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1)) (.const (invSucc 3)))
        (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (invSucc 3))) (.mul (.var 1) (.var 1))) (by decide +kernel)))
  have e2 : R.Eqv (R.abs ((x + -R.ofQ m) * h * h * h * R.ofQ (invSucc 5)))
      (R.abs (x + -R.ofQ m) * R.abs h * R.ofQ (invSucc 5) * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul5 _ _ _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 5))))
      (RE.eqvQ [R.abs (x + -R.ofQ m), R.abs h] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 1)) (.const (invSucc 5)))
        (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (invSucc 5))) (.mul (.var 1) (.var 1))) (by decide +kernel)))
  have e3 : R.Eqv (R.abs (h * h * h * h * R.ofQ (invSucc 23)))
      (R.abs h * R.abs h * R.ofQ (invSucc 23) * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul5 _ _ _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 23))))
      (RE.eqvQ [R.abs h] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.const (invSucc 23)))
        (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (invSucc 23))) (.mul (.var 0) (.var 0))) (by decide +kernel)))
  have b1 : R.Le (R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * R.ofQ (invSucc 3))
      (R.ofQ ((qn M + qn M) * (qn M + qn M) * invSucc 3)) :=
    prod_hi (prod_hi hu hu hu0 hu0) (R.le_refl _) (R.mul_nonneg hu0 hu0) (R.ofQ_le (Q.invSucc_nonneg 3))
  have b2 : R.Le (R.abs (x + -R.ofQ m) * R.abs h * R.ofQ (invSucc 5)) (R.ofQ ((qn M + qn M) * qn M * invSucc 5)) :=
    prod_hi (prod_hi hu hh hu0 ha) (R.le_refl _) (R.mul_nonneg hu0 ha) (R.ofQ_le (Q.invSucc_nonneg 5))
  have b3 : R.Le (R.abs h * R.abs h * R.ofQ (invSucc 23)) (R.ofQ (qn M * qn M * invSucc 23)) :=
    prod_hi (prod_hi hh hh ha ha) (R.le_refl _) hhh (R.ofQ_le (Q.invSucc_nonneg 23))
  have hr : R.Le (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * h * h * R.ofQ (invSucc 3) +
      (x + -R.ofQ m) * h * h * h * R.ofQ (invSucc 5) + h * h * h * h * R.ofQ (invSucc 23)))
      (R.ofQ (qn (2 * (M * M))) * (R.abs h * R.abs h)) := by
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (R.le_of_eqv e1) (R.le_of_eqv e2))) (R.le_of_eqv e3)) ?_)
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_right_r b1 hhh) (R.mul_le_mul_right_r b2 hhh))
      (R.mul_le_mul_right_r b3 hhh)) ?_
    generalize R.abs h * R.abs h = s at hhh
    have hY : R.Le (R.ofQ 0) (R.ofQ (qn M) * R.ofQ (qn M)) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [s]
      (e1 := .add (.add (.mul (.const ((qn M + qn M) * (qn M + qn M) * invSucc 3)) (.var 0))
        (.mul (.const ((qn M + qn M) * qn M * invSucc 5)) (.var 0))) (.mul (.const (qn M * qn M * invSucc 23)) (.var 0)))
      (e2 := .mul (.mul (.const (invSucc 23 * qn 33)) (.mul (.const (qn M)) (.const (qn M)))) (.var 0)) fun v => m3_re6 (v 0) M)) ?_
    refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r (R.ofQ_le (by decide : Q.Le (invSucc 23 * qn 33) (qn 2))) hY) hhh) ?_
    exact R.le_of_eqv (RE.eqv [s] (e1 := .mul (.mul (.const (qn 2)) (.mul (.const (qn M)) (.const (qn M)))) (.var 0))
      (e2 := .mul (.const (qn (2 * (M * M)))) (.var 0)) fun v => m3_re7 (v 0) M)
  refine R.le_of_eqv_of_le (n1_respects (quar_alg D m x h)) (R.le_trans (norm_D_ofR_le D hhh hr) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .mul (.const (qn (cxM D * (2 * (M * M))))) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.const (qn (cxM D * (2 * (M * M))))) (.var 0)) (.var 0)) fun v => by show Q.Eqv ((qn (cxM D * (2 * (M * M)))) * ((v 0) * (v 0))) (((qn (cxM D * (2 * (M * M)))) * (v 0)) * (v 0)); generalize v 0 = v0; pring)) ?_
  exact R.mul_le_mul_right_r (modulus_step _ k ha hs) ha

/-- **`∫_{m−δ}^{m+δ} D(x − m)³/6 dx = 0`.** -/
theorem intI_cub_zero (D : C) {M : Nat} (hM : 1 ≤ M) {m δ : Q} (hm : Q.Le (Q.abs m) (qn M))
    (ha : Q.Le (Q.abs (m + -δ)) (qn M)) (hb : Q.Le (Q.abs (m + δ)) (qn M)) :
    Eqv (intI (cubG D m) (uci_cub D hm) ha hb) (ofR (R.ofQ 0)) :=
  eqv_trans (intI_ftc (uci_cub D hm) (quarG_deriv D hm) (fun h => quarG_respects D m _ _ h) hM ha hb) (quar_ends_alg D m δ)

/-! ## `D(x − m)⁴`: continuity and the antiderivative -/

/-- `D(x − m)⁴` is uniformly continuous on `[−M, M]`, `|m| ≤ M`. -/
theorem m3_re8 (v0 : Q) (M : Nat) :
    Q.Eqv ((v0) * (((((qn M + qn M) * (qn M + qn M) * (qn M + qn M)) + ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) + ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) + ((qn M + qn M) * (qn M + qn M) * (qn M + qn M)))) ((qn (32 * (M * M * M))) * (v0)) := by pring

theorem uci_four (D : C) {m : Q} {M : Nat} (hm : Q.Le (Q.abs m) (qn M)) :
    UCI (fourG D m) M (fun k => cxM D * (32 * (M * M * M)) * (k + 1)) := by
  intro k x y hx hy hxy
  have e := four_diff_alg D m x y
  have hu := abs_sub_le hx hm
  have hv := abs_sub_le hy hm
  have hu0 := R.abs_nonneg (x + -R.ofQ m)
  have hv0 := R.abs_nonneg (y + -R.ofQ m)
  have hd := R.abs_nonneg (x + -y)
  have c1 : R.Le (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m))) (R.ofQ ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) :=
    R.le_of_eqv_of_le (abs_mul3 _ _ _) (prod_hi (prod_hi hu hu hu0 hu0) hu (R.mul_nonneg hu0 hu0) hu0)
  have c2 : R.Le (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * (y + -R.ofQ m))) (R.ofQ ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) :=
    R.le_of_eqv_of_le (abs_mul3 _ _ _) (prod_hi (prod_hi hu hu hu0 hu0) hv (R.mul_nonneg hu0 hu0) hv0)
  have c3 : R.Le (R.abs ((x + -R.ofQ m) * (y + -R.ofQ m) * (y + -R.ofQ m))) (R.ofQ ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) :=
    R.le_of_eqv_of_le (abs_mul3 _ _ _) (prod_hi (prod_hi hu hv hu0 hv0) hv (R.mul_nonneg hu0 hv0) hv0)
  have c4 : R.Le (R.abs ((y + -R.ofQ m) * (y + -R.ofQ m) * (y + -R.ofQ m))) (R.ofQ ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) :=
    R.le_of_eqv_of_le (abs_mul3 _ _ _) (prod_hi (prod_hi hv hv hv0 hv0) hv (R.mul_nonneg hv0 hv0) hv0)
  have hs := R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add c1 c2)) c3)) c4)
  have hr : R.Le (R.abs ((x + -y) * ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) + (x + -R.ofQ m) * (x + -R.ofQ m) * (y + -R.ofQ m) +
      (x + -R.ofQ m) * (y + -R.ofQ m) * (y + -R.ofQ m) + (y + -R.ofQ m) * (y + -R.ofQ m) * (y + -R.ofQ m))))
      (R.ofQ (qn (32 * (M * M * M))) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_left hd hs) (R.le_of_eqv
      (RE.eqv [R.abs (x + -y)] (e1 := .mul (.var 0) (.add (.add (.add (.const ((qn M + qn M) * (qn M + qn M) * (qn M + qn M)))
        (.const ((qn M + qn M) * (qn M + qn M) * (qn M + qn M)))) (.const ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))))
        (.const ((qn M + qn M) * (qn M + qn M) * (qn M + qn M)))))
        (e2 := .mul (.const (qn (32 * (M * M * M)))) (.var 0)) fun v => m3_re8 (v 0) M)))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (norm_D_ofR_le D hd hr) (modulus_step _ k hd hxy))

/-- `D(x − m)⁵/5` has derivative `D(x − m)⁴` on `[−M, M]`, `|m| ≤ M`. -/
theorem m3_re9 (v0 : Q) (M : Nat) :
    Q.Eqv (((((((qn M + qn M) * (qn M + qn M) * (qn M + qn M)) * (v0)) + (((qn M + qn M) * (qn M + qn M) * (qn M + qn M)) * (v0))) + ((((qn M + qn M) * (qn M + qn M) * qn M) * (v0)) + (((qn M + qn M) * (qn M + qn M) * qn M) * (v0)))) + (((qn M + qn M) * qn M * qn M) * (v0))) + ((qn M * qn M * qn M * invSucc 4) * (v0))) (((invSucc 4 * qn 131) * (((qn M) * (qn M)) * (qn M))) * (v0)) := by pring

theorem m3_re10 (v0 : Q) (M : Nat) :
    Q.Eqv (((qn 27) * (((qn M) * (qn M)) * (qn M))) * (v0)) ((qn (27 * (M * M * M))) * (v0)) := by pring

theorem quintG_deriv (D : C) {m : Q} {M : Nat} (hm : Q.Le (Q.abs m) (qn M)) :
    HasDerivRM (quintG D m) (fourG D m) M (fun k => cxM D * (27 * (M * M * M)) * (k + 1)) := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hu := abs_sub_le hx hm
  have hu0 := R.abs_nonneg (x + -R.ofQ m)
  have hhh := R.mul_nonneg ha ha
  -- the monomials `u³h²`, `u²h³`, `uh⁴`, `h⁵/5`, each as `(…)·|h|²`
  have e1 : R.Eqv (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * h * h))
      (R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul5 _ _ _ _ _) (RE.eqvQ [R.abs (x + -R.ofQ m), R.abs h]
      (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)) (.var 1))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 1) (.var 1))) (by decide +kernel))
  have e2 : R.Eqv (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * h * h * h))
      (R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * R.abs h * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul5 _ _ _ _ _) (RE.eqvQ [R.abs (x + -R.ofQ m), R.abs h]
      (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1)) (.var 1))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.var 1) (.var 1))) (by decide +kernel))
  have e3 : R.Eqv (R.abs ((x + -R.ofQ m) * h * h * h * h))
      (R.abs (x + -R.ofQ m) * R.abs h * R.abs h * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul5 _ _ _ _ _) (RE.eqvQ [R.abs (x + -R.ofQ m), R.abs h]
      (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 1))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.mul (.var 1) (.var 1))) (by decide +kernel))
  have e4 : R.Eqv (R.abs (h * h * h * h * h * R.ofQ (invSucc 4)))
      (R.abs h * R.abs h * R.abs h * R.ofQ (invSucc 4) * (R.abs h * R.abs h)) :=
    R.eqv_trans (abs_mul6 _ _ _ _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 4))))
      (RE.eqvQ [R.abs h] (e1 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.const (invSucc 4)))
        (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.const (invSucc 4))) (.mul (.var 0) (.var 0))) (by decide +kernel)))
  have b1 : R.Le (R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m))
      (R.ofQ ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) :=
    prod_hi (prod_hi hu hu hu0 hu0) hu (R.mul_nonneg hu0 hu0) hu0
  have b2 : R.Le (R.abs (x + -R.ofQ m) * R.abs (x + -R.ofQ m) * R.abs h) (R.ofQ ((qn M + qn M) * (qn M + qn M) * qn M)) :=
    prod_hi (prod_hi hu hu hu0 hu0) hh (R.mul_nonneg hu0 hu0) ha
  have b3 : R.Le (R.abs (x + -R.ofQ m) * R.abs h * R.abs h) (R.ofQ ((qn M + qn M) * qn M * qn M)) :=
    prod_hi (prod_hi hu hh hu0 ha) hh (R.mul_nonneg hu0 ha) ha
  have b4 : R.Le (R.abs h * R.abs h * R.abs h * R.ofQ (invSucc 4)) (R.ofQ (qn M * qn M * qn M * invSucc 4)) :=
    prod_hi (prod_hi (prod_hi hh hh ha ha) hh hhh ha) (R.le_refl _) (R.mul_nonneg hhh ha) (R.ofQ_le (Q.invSucc_nonneg 4))
  have hr : R.Le (R.abs ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * h * h + (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * h * h +
      ((x + -R.ofQ m) * (x + -R.ofQ m) * h * h * h + (x + -R.ofQ m) * (x + -R.ofQ m) * h * h * h) +
      (x + -R.ofQ m) * h * h * h * h + h * h * h * h * h * R.ofQ (invSucc 4)))
      (R.ofQ (qn (27 * (M * M * M))) * (R.abs h * R.abs h)) := by
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_of_eqv e1) (R.le_of_eqv e1)))
        (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_of_eqv e2) (R.le_of_eqv e2))))) (R.le_of_eqv e3))) (R.le_of_eqv e4)) ?_)
    have m1 := R.mul_le_mul_right_r b1 hhh
    have m2 := R.mul_le_mul_right_r b2 hhh
    have m3 := R.mul_le_mul_right_r b3 hhh
    have m4 := R.mul_le_mul_right_r b4 hhh
    refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add m1 m1) (R.add_le_add m2 m2)) m3) m4) ?_
    generalize R.abs h * R.abs h = s at hhh
    have hY : R.Le (R.ofQ 0) (R.ofQ (qn M) * R.ofQ (qn M) * R.ofQ (qn M)) :=
      R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (R.ofQ_le (Q.ofNat_nonneg _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [s]
      (e1 := .add (.add (.add (.add (.mul (.const ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) (.var 0))
        (.mul (.const ((qn M + qn M) * (qn M + qn M) * (qn M + qn M))) (.var 0)))
        (.add (.mul (.const ((qn M + qn M) * (qn M + qn M) * qn M)) (.var 0)) (.mul (.const ((qn M + qn M) * (qn M + qn M) * qn M)) (.var 0))))
        (.mul (.const ((qn M + qn M) * qn M * qn M)) (.var 0))) (.mul (.const (qn M * qn M * qn M * invSucc 4)) (.var 0)))
      (e2 := .mul (.mul (.const (invSucc 4 * qn 131)) (.mul (.mul (.const (qn M)) (.const (qn M))) (.const (qn M)))) (.var 0))
      fun v => m3_re9 (v 0) M)) ?_
    refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r (R.ofQ_le (by decide : Q.Le (invSucc 4 * qn 131) (qn 27))) hY) hhh) ?_
    exact R.le_of_eqv (RE.eqv [s] (e1 := .mul (.mul (.const (qn 27)) (.mul (.mul (.const (qn M)) (.const (qn M))) (.const (qn M)))) (.var 0))
      (e2 := .mul (.const (qn (27 * (M * M * M)))) (.var 0)) fun v => m3_re10 (v 0) M)
  refine R.le_of_eqv_of_le (n1_respects (quint_alg D m x h)) (R.le_trans (norm_D_ofR_le D hhh hr) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .mul (.const (qn (cxM D * (27 * (M * M * M))))) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.const (qn (cxM D * (27 * (M * M * M))))) (.var 0)) (.var 0)) fun v => by show Q.Eqv ((qn (cxM D * (27 * (M * M * M)))) * ((v 0) * (v 0))) (((qn (cxM D * (27 * (M * M * M)))) * (v 0)) * (v 0)); generalize v 0 = v0; pring)) ?_
  exact R.mul_le_mul_right_r (modulus_step _ k ha hs) ha

/-- **`∫_{m−δ}^{m+δ} D(x − m)⁴ dx = 2Dδ⁵/5`.** -/
theorem intI_four (D : C) {M : Nat} (hM : 1 ≤ M) {m δ : Q} (hm : Q.Le (Q.abs m) (qn M))
    (ha : Q.Le (Q.abs (m + -δ)) (qn M)) (hb : Q.Le (Q.abs (m + δ)) (qn M)) :
    Eqv (intI (fourG D m) (uci_four D hm) ha hb) (D * ofR (R.ofQ (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) :=
  eqv_trans (intI_ftc (uci_four D hm) (quintG_deriv D hm) (fun h => quintG_respects D m _ _ h) hM ha hb) (quint_ends_alg D m δ)

/-! ## The rule -/

theorem dec3_alg (G c L S Cu : C) :
    Eqv (G) ((c + (L + (S + (Cu + ((((G + (-c)) + (-L)) + (-S)) + (-Cu))))))) :=
  ⟨RE.eqvQ [(G).re, (G).im, (c).re, (c).im, (L).re, (L).im, (S).re, (S).im, (Cu).re, (Cu).im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 4) (.add (.var 6) (.add (.var 8) (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))) (.neg (.var 6))) (.neg (.var 8))))))))
      (by decide +kernel),
    RE.eqvQ [(G).re, (G).im, (c).re, (c).im, (L).re, (L).im, (S).re, (S).im, (Cu).re, (Cu).im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 5) (.add (.var 7) (.add (.var 9) (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))) (.neg (.var 7))) (.neg (.var 9))))))))
      (by decide +kernel)⟩
theorem end3_alg (c W S Rr : C) :
    Eqv ((((c * W) + (ofR (R.ofQ (0)) + (S + (ofR (R.ofQ (0)) + Rr)))) + (-((c * W) + S)))) (Rr) :=
  ⟨RE.eqvQ [(c).re, (c).im, (W).re, (W).im, (S).re, (S).im, (Rr).re, (Rr).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.const (0)) (.add (.var 4) (.add (.const (0)) (.var 6))))) (.neg (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)))))
      (e2 := (.var 6))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (W).re, (W).im, (S).re, (S).im, (Rr).re, (Rr).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.const 0) (.add (.var 5) (.add (.const 0) (.var 7))))) (.neg (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.var 7))
      (by decide +kernel)⟩
/-- **The third-order midpoint rule with the weighted remainder**: if `g` is within `K(x − m)⁴` of its
cubic Taylor polynomial on the piece, `|∫ g − (2δ g(m) + D₂δ³/3)| ≤ (2/5) K δ⁵`. -/
theorem m3_re11 (m δ : Q) :
    Q.Eqv ((m + δ) + (-(m + -δ))) (δ + δ) := by pring

theorem m3_re12 (K δ : Q) :
    Q.Eqv (((K) * (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4))) + (-((0) * (0)))) (K * (δ * δ * δ * δ * δ) * (invSucc 4 + invSucc 4)) := by pring

theorem midpt3 {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) {m δ : Q} (hδ : Q.Le 0 δ)
    (hm : Q.Le (Q.abs m) (qn M)) (ha : Q.Le (Q.abs (m + -δ)) (qn M)) (hb : Q.Le (Q.abs (m + δ)) (qn M))
    (D D2 D3 : C) {K : Q}
    (hrem : ∀ x : R, R.Le (R.ofQ (m + -δ)) x → R.Le x (R.ofQ (m + δ)) →
      R.Le (n1 (g x + -g (R.ofQ m) + -(D * ofR (x + -R.ofQ m)) + -sqG D2 m x + -cubG D3 m x))
        (R.ofQ K * ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m)))) :
    R.Le (n1 (intI g hg ha hb + -(g (R.ofQ m) * ofR (R.ofQ (δ + δ)) + D2 * ofR (R.ofQ (δ * δ * δ * invSucc 2)))))
      (R.ofQ (K * (δ * δ * δ * δ * δ) * (invSucc 4 + invSucc 4))) := by
  have hab : Q.Le (m + -δ) (m + δ) := Q.add_le_add (Q.le_refl m) (Q.le_trans (Q.neg_le_neg' hδ)
    (Q.le_trans (Q.le_of_eqv neg0_eqv) hδ))
  -- the clamped pieces
  have hg1 := uci_clamp hg ha hb hab
  have hL0 := uci_cmul D (uci_xm m M)
  have hL := uci_clamp hL0 ha hb hab
  have hS := uci_clamp (uci_sq D2 hm) ha hb hab
  have hCu := uci_clamp (uci_cub D3 hm) ha hb hab
  have hR0 : UCI (fun x => g x + -g (R.ofQ m) + -(D * ofR (x + -R.ofQ m)) + -sqG D2 m x + -cubG D3 m x) M _ :=
    uci_add (uci_add (uci_add (uci_add hg (uci_neg (uciC (g (R.ofQ m)) M))) (uci_neg hL0)) (uci_neg (uci_sq D2 hm)))
      (uci_neg (uci_cub D3 hm))
  have hRc := uci_clamp hR0 ha hb hab
  have hRest3 := uci_add hCu hRc
  have hRest2 := uci_add hS hRest3
  have hRest1 := uci_add hL hRest2
  have hall := uci_add (uciC (g (R.ofQ m)) M) hRest1
  -- `∫ g = ∫ g∘cl = ∫ (c + (L + (S + (Cu + R))))`
  have e1 : Eqv (intI g hg ha hb) (intI _ hg1 ha hb) :=
    intI_congr_on hg hg1 ha hb ha hb hab fun q h1 h2 => hge _ _ (R.eqv_symm (clamp_self h1 h2))
  have e2 : Eqv (intI _ hg1 ha hb) (intI _ hall ha hb) :=
    intI_congr _ _ _ _ _ _ fun x => dec3_alg _ _ _ _ _
  have e3 := intI_add (uciC (g (R.ofQ m)) M) hRest1 hall ha hb
  have e4 := intI_add hL hRest2 hRest1 ha hb
  have e5 := intI_add hS hRest3 hRest2 ha hb
  have e6 := intI_add hCu hRc hRest3 ha hb
  -- the four exact integrals
  have hXY : R.Eqv (R.ofQ (m + δ) + -R.ofQ (m + -δ)) (R.ofQ (δ + δ)) :=
    RE.eqv [] (e1 := .add (.const (m + δ)) (.neg (.const (m + -δ)))) (e2 := .const (δ + δ)) fun v => m3_re11 m δ
  have ec : Eqv (intI _ (uciC (g (R.ofQ m)) M) ha hb) (g (R.ofQ m) * ofR (R.ofQ (δ + δ))) :=
    eqv_trans (intI_const (g (R.ofQ m)) hM ha hb) (mul_respects (eqv_refl _) (ofR_respects' hXY))
  have eL : Eqv (intI _ hL ha hb) (ofR (R.ofQ 0)) :=
    eqv_trans (intI_congr_on hL hL0 ha hb ha hb hab fun q h1 h2 =>
      mul_respects (eqv_refl D) (ofR_respects' (R.add_respects (clamp_self h1 h2) (R.eqv_refl _))))
      (intI_lin_zero D hM ha hb)
  have eS : Eqv (intI _ hS ha hb) (D2 * ofR (R.ofQ (δ * δ * δ * invSucc 2))) :=
    eqv_trans (intI_congr_on hS (uci_sq D2 hm) ha hb ha hb hab fun q h1 h2 => sqG_respects D2 m _ _ (clamp_self h1 h2))
      (intI_sq D2 hM hm ha hb)
  have eCu : Eqv (intI _ hCu ha hb) (ofR (R.ofQ 0)) :=
    eqv_trans (intI_congr_on hCu (uci_cub D3 hm) ha hb ha hb hab fun q h1 h2 => cubG_respects D3 m _ _ (clamp_self h1 h2))
      (intI_cub_zero D3 hM hm ha hb)
  have E : Eqv (intI g hg ha hb + -(g (R.ofQ m) * ofR (R.ofQ (δ + δ)) + D2 * ofR (R.ofQ (δ * δ * δ * invSucc 2))))
      (intI _ hRc ha hb) := by
    refine eqv_trans (add_respects (eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (add_respects ec (eqv_trans e4
      (add_respects eL (eqv_trans e5 (add_respects eS (eqv_trans e6 (add_respects eCu (eqv_refl _))))))))))) (eqv_refl _)) ?_
    exact end3_alg _ _ _ _
  -- the dominating function `K (cl x − m)⁴` and its integral
  have hG := uci_clamp (uci_four (ofR (R.ofQ K)) hm) ha hb hab
  have eG : Eqv (intI _ hG ha hb) (ofR (R.ofQ K) * ofR (R.ofQ (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) :=
    eqv_trans (intI_congr_on hG (uci_four (ofR (R.ofQ K)) hm) ha hb ha hb hab fun q h1 h2 =>
      fourG_respects _ m _ _ (clamp_self h1 h2)) (intI_four (ofR (R.ofQ K)) hM hm ha hb)
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) →
      R.Le (R.abs ((fun x => g (R.clampQ (m + -δ) (m + δ) x) + -g (R.ofQ m) +
          -(D * ofR (R.clampQ (m + -δ) (m + δ) x + -R.ofQ m)) + -sqG D2 m (R.clampQ (m + -δ) (m + δ) x) +
          -cubG D3 m (R.clampQ (m + -δ) (m + δ) x)) y).re +
        R.abs ((fun x => g (R.clampQ (m + -δ) (m + δ) x) + -g (R.ofQ m) +
          -(D * ofR (R.clampQ (m + -δ) (m + δ) x + -R.ofQ m)) + -sqG D2 m (R.clampQ (m + -δ) (m + δ) x) +
          -cubG D3 m (R.clampQ (m + -δ) (m + δ) x)) y).im)
        ((fun x => fourG (ofR (R.ofQ K)) m (R.clampQ (m + -δ) (m + δ) x)) y).re := fun y _ => by
    have h := hrem (R.clampQ (m + -δ) (m + δ) y) (R.clampQ_lo _ _ y) (R.clampQ_hi hab y)
    show R.Le (n1 (g (R.clampQ (m + -δ) (m + δ) y) + -g (R.ofQ m) + -(D * ofR (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m)) +
      -sqG D2 m (R.clampQ (m + -δ) (m + δ) y) + -cubG D3 m (R.clampQ (m + -δ) (m + δ) y)))
      (R.ofQ K * ((R.clampQ (m + -δ) (m + δ) y + -R.ofQ m) * (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m) *
        (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m) * (R.clampQ (m + -δ) (m + δ) y + -R.ofQ m)) + -(R.ofQ 0 * R.ofQ 0))
    refine R.le_of_le_of_eqv h ?_
    generalize R.clampQ (m + -δ) (m + δ) y + -R.ofQ m = u
    exact RE.eqvQ [u, R.ofQ K]
      (e1 := .mul (.var 1) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
      (e2 := .add (.mul (.var 1) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))) (.neg (.mul (.const 0) (.const 0))))
      (by decide +kernel)
  have dom := R.integral_dom2 (reUCI hRc) (imUCI hRc) (reUCI hG) ha hb hab hB
  refine R.le_of_eqv_of_le (n1_respects E) (R.le_trans dom (R.le_of_eqv ?_))
  refine R.eqv_trans eG.1 ?_
  exact RE.eqv [] (e1 := .add (.mul (.const K) (.const (δ * δ * δ * δ * δ * (invSucc 4 + invSucc 4)))) (.neg (.mul (.const 0) (.const 0))))
    (e2 := .const (K * (δ * δ * δ * δ * δ) * (invSucc 4 + invSucc 4))) fun v => m3_re12 K δ

end C

end TDLean.PureReal
