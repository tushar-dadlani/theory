/-
  TDLean.Constructive.CxStirSharp -- **the Stirling remainder, sharply**: `|r(z)| ≤ 1/(12|z|²)`.

  `r(z) = (z + ½)(log(z+1) − log z) − 1` (`Cx.rS`). Along the segment `P(t) = z + ½ + t/2`, `−1 ≤ t ≤ 1`,
  the logarithm has derivative `½/P(t)` (`Cx.lg_hasDeriv` on the path, `Cx.sG_deriv`), so by the fundamental
  theorem of calculus `log(z+1) − log z = ∫_{−1}^{1} ½/P(t) dt` (`Cx.intI_sg`), and since `(z+½)·½/P − ½ =
  −(t/4)/P = (t²/8)/((z+½)P) − (t/4)/(z+½)` with the odd part integrating to `0`:
  **`r(z) = ∫_{−1}^{1} (t²/8) · 1/((z+½)P(t)) dt`** (`Cx.rS_int`). As `|z+½|, |P(t)| ≥ |z|` for `Re z ≥ 0`,
  **`|z|² |Im r(z)| ≤ 1/12`** and **`|z|² |Re r(z)| ≤ 1/12`** (`Cx.rS_im_sharp`, `Cx.rS_re_sharp`), i.e.
  `|z|²‖r(z)‖ ≤ 1/6` in the `ℓ¹` norm (`Cx.rS_norm_sharp`) -- against `Cx.rS_bound`, whose constant is
  astronomical and which needs `‖1/z‖ ≤ 1/(4·lgK)`. This is what makes Stirling's series numerically useful at
  moderate heights (the phase of `Γ(¼ + it/2)` for `Z(t)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirTel
import TDLean.Constructive.CxIntChain
import TDLean.Constructive.CxRectInt
import TDLean.Constructive.CxMidpoint2
import TDLean.Constructive.CxExpLog
import TDLean.Constructive.CxBacklund
import TDLean.Constructive.CxGammaRec
import TDLean.Constructive.CxXiTaylor
import TDLean.Constructive.CxPolyLine
import TDLean.Constructive.CxPolyLowAsm
import TDLean.Constructive.CxGaussReal
import TDLean.Constructive.CxHoloCalc
import TDLean.Constructive.CxZeta341
import TDLean.Constructive.CxZetaHolo
import TDLean.Constructive.CxDirPoly
import TDLean.Constructive.CxWindVal
import TDLean.Constructive.PiFacts
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The path -/

/-- The clamp bound `1 + 1/(2e+3)`. -/
abbrev sbq (e : Nat) : Q := 1 + invSucc (2 * e + 2)

macro "qsb" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv sbq; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try (push_cast; iring))))

theorem sb_nonneg (e : Nat) : Q.Le 0 (sbq e) := by
  unfold sbq Q.Le invSucc; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem sb_one (e : Nat) : Q.Le 1 (sbq e) := by
  unfold sbq Q.Le invSucc; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem sb_le_two (e : Nat) : Q.Le (sbq e) (mq 2) := by
  unfold sbq Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem sb_symm (e : Nat) : Q.Le (-(sbq e)) (sbq e) :=
  Q.le_trans (Q.neg_le_neg' (sb_nonneg e)) (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-(0 : Q)) 0 by decide)) (sb_nonneg e))

/-- `t` clamped to `[−(1 + 1/(2e+3)), 1 + 1/(2e+3)]`. -/
abbrev scl (e : Nat) (t : R) : R := R.clampQ (-(sbq e)) (sbq e) t

/-- The path `P(t) = z + ½ + t/2` (with `t` clamped). -/
abbrev spth (e : Nat) (z : Cx) (t : R) : Cx := z + ofR (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t)

theorem scl_lo (e : Nat) (t : R) : R.Le (R.ofQ (-(sbq e))) (scl e t) := R.clampQ_lo _ _ _
theorem scl_hi (e : Nat) (t : R) : R.Le (scl e t) (R.ofQ (sbq e)) := R.clampQ_hi (sb_symm e) _

theorem scl_abs (e : Nat) (t : R) : R.Le (R.abs (scl e t)) (R.ofQ (sbq e)) :=
  R.abs_le_of_both (scl_hi e t) (R.le_trans (R.neg_le_neg (scl_lo e t)) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const (-(sbq e)))) (e2 := .const (sbq e)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

theorem scl_abs2 (e : Nat) (t : R) : R.Le (R.abs (scl e t)) (R.ofQ (mq 2)) :=
  R.le_trans (scl_abs e t) (R.ofQ_le (sb_le_two e))

theorem ofQ_neg1 : R.Eqv (R.ofQ (-1)) (-R.ofQ (mq 1)) :=
  RE.eqv [] (e1 := .const (-1)) (e2 := .neg (.const (mq 1))) fun _ => by qrh2

theorem ofQ_one_mq : R.Eqv (R.ofQ 1) (R.ofQ (mq 1)) :=
  RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun _ => by qrh2

/-- On `[−1, 1]` the clamp is the identity. -/
theorem scl_eqv (e : Nat) {t : R} (h1 : R.Le (R.ofQ (-1)) t) (h2 : R.Le t (R.ofQ 1)) : R.Eqv (scl e t) t :=
  R.clampQ_eqv (R.le_trans (R.ofQ_le (Q.neg_le_neg' (sb_one e))) h1) (R.le_trans h2 (R.ofQ_le (sb_one e)))

theorem scl_lip (e : Nat) (x y : R) : R.Le (R.abs (scl e x + -scl e y)) (R.ofQ (mq (0 + 1)) * R.abs (x + -y)) :=
  R.le_trans (R.abs_clampQ_sub _ _ x y) (R.le_of_eqv (RE.eqv [R.abs (x + -y)] (e1 := .var 0)
    (e2 := .mul (.const (mq (0 + 1))) (.var 0)) fun v => by qrh2))

theorem ss_sub_alg (z : Cx) (a b : R) :
    Eqv ((z + ofR a) + -(z + ofR b))
      (ofR (a + -b)) :=
  ⟨RE.eqv [(z).re, (z).im, a, b]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 0) (.var 3)))))
      (e2 := (.add (.var 2) (.neg (.var 3))))
      fun v => by qrh2,
    RE.eqv [(z).re, (z).im, a, b]
      (e1 := (.add (.add (.var 1) (.const 0)) (.neg (.add (.var 1) (.const 0)))))
      (e2 := (.const 0))
      fun v => by qrh2⟩

theorem ss_split_alg (z : Cx) (u v : R) :
    Eqv (z + ofR (u + v))
      ((z + ofR u) + ofR v) :=
  ⟨RE.eqv [(z).re, (z).im, u, v]
      (e1 := (.add (.var 0) (.add (.var 2) (.var 3))))
      (e2 := (.add (.add (.var 0) (.var 2)) (.var 3)))
      fun v => by qrh2,
    RE.eqv [(z).re, (z).im, u, v]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.add (.add (.var 1) (.const 0)) (.const 0)))
      fun v => by qrh2⟩

theorem ss_gh_alg (iP : Cx) (h : R) :
    Eqv ((ofR (R.ofQ (invSucc 1)) * iP) * ofR h)
      (iP * ofR (R.ofQ (invSucc 1) * h)) :=
  ⟨RE.eqv [(iP).re, (iP).im, h]
      (e1 := (.add (.mul (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0)))))
      (e2 := (.add (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 2))) (.neg (.mul (.var 1) (.const 0)))))
      fun v => by qrh2,
    RE.eqv [(iP).re, (iP).im, h]
      (e1 := (.add (.mul (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const 0)) (.mul (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.var 2))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.const (invSucc 1)) (.var 2)))))
      fun v => by qrh2⟩

theorem ss_pth_alg (z : Cx) (s : R) :
    Eqv (z + ofR (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * s))
      ((z + ofR (R.ofQ (invSucc 1))) + ofR (R.ofQ (invSucc 1)) * ofR s) :=
  ⟨RE.eqv [(z).re, (z).im, s]
      (e1 := (.add (.var 0) (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 2)))))
      (e2 := (.add (.add (.var 0) (.const (invSucc 1))) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
      fun v => by qrh2,
    RE.eqv [(z).re, (z).im, s]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.add (.add (.var 1) (.const 0)) (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 2)))))
      fun v => by qrh2⟩

theorem ss_sk1_alg (a c ia iP : Cx) :
    Eqv (a * (ofR (R.ofQ (invSucc 1)) * (iP * (a * ia))) + -(ofR (R.ofQ (invSucc 1)) * ((a * ia) * ((a + ofR (R.ofQ (invSucc 1)) * c) * iP))))
      ((ofR (R.ofQ (-(invSucc 3))) * c) * (a * (ia * iP))) :=
  ⟨RE.eqv [(a).re, (a).im, (c).re, (c).im, (ia).re, (ia).im, (iP).re, (iP).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 7) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) (.neg (.mul (.const 0) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 7) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))))) (.neg (.mul (.var 1) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 7) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (.mul (.const 0) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 7) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))))))) (.neg (.add (.mul (.const (invSucc 1)) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6))))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))))))))))
      (e2 := (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
      fun v => by qrh2,
    RE.eqv [(a).re, (a).im, (c).re, (c).im, (ia).re, (ia).im, (iP).re, (iP).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 7) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (.mul (.const 0) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 7) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))))) (.mul (.var 1) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 7) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) (.neg (.mul (.const 0) (.add (.mul (.var 6) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 7) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))))))) (.neg (.add (.mul (.const (invSucc 1)) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))))) (.mul (.const 0) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6)))))))))))
      (e2 := (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))))
      fun v => by qrh2⟩

theorem ss_sk2_alg (a c ia iP : Cx) :
    Eqv (ofR (R.ofQ (invSucc 7)) * (c * c) * (ia * iP) + ia * ((ofR (R.ofQ (-(invSucc 3))) * c) * ((a + ofR (R.ofQ (invSucc 1)) * c) * iP)))
      ((ofR (R.ofQ (-(invSucc 3))) * c) * (a * (ia * iP))) :=
  ⟨RE.eqv [(a).re, (a).im, (c).re, (c).im, (ia).re, (ia).im, (iP).re, (iP).im]
      (e1 := (.add (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))) (.neg (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6))))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6)))) (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7)))))))))))
      (e2 := (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
      fun v => by qrh2,
    RE.eqv [(a).re, (a).im, (c).re, (c).im, (ia).re, (ia).im, (iP).re, (iP).im]
      (e1 := (.add (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6)))) (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))))) (.mul (.var 5) (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 7))))) (.neg (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.var 6))))))))))
      (e2 := (.add (.mul (.add (.mul (.const (-(invSucc 3))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.add (.mul (.const (-(invSucc 3))) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))))
      fun v => by qrh2⟩

theorem ss_w8_alg (s : R) :
    Eqv (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s))
      (ofR (R.ofQ (invSucc 3)) * ofR ((s + -R.ofQ 0) * (s + -R.ofQ 0) * R.ofQ (invSucc 1))) :=
  ⟨RE.eqv [s]
      (e1 := (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))))))
      (e2 := (.add (.mul (.const (invSucc 3)) (.mul (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0)))) (.const (invSucc 1)))) (.neg (.mul (.const 0) (.const 0)))))
      fun v => by qrh2,
    RE.eqv [s]
      (e1 := (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.mul (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0)))) (.const (invSucc 1))))))
      fun v => by qrh2⟩

theorem ss_odd_alg (s : R) :
    Eqv (ofR (R.ofQ (-(invSucc 3))) * ofR s)
      (ofR (R.ofQ (-(invSucc 3))) * ofR (s + -R.ofQ 0)) :=
  ⟨RE.eqv [s]
      (e1 := (.add (.mul (.const (-(invSucc 3))) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := (.add (.mul (.const (-(invSucc 3))) (.add (.var 0) (.neg (.const 0)))) (.neg (.mul (.const 0) (.const 0)))))
      fun v => by qrh2,
    RE.eqv [s]
      (e1 := (.add (.mul (.const (-(invSucc 3))) (.const 0)) (.mul (.const 0) (.var 0))))
      (e2 := (.add (.mul (.const (-(invSucc 3))) (.const 0)) (.mul (.const 0) (.add (.var 0) (.neg (.const 0))))))
      fun v => by qrh2⟩

theorem ss_cub_alg :
    Eqv (ofR (R.ofQ (invSucc 3)) * ofR ((R.ofQ 1 + -R.ofQ 0) * (R.ofQ 1 + -R.ofQ 0) * (R.ofQ 1 + -R.ofQ 0) * R.ofQ (invSucc 5)) + -(ofR (R.ofQ (invSucc 3)) * ofR ((R.ofQ (-1) + -R.ofQ 0) * (R.ofQ (-1) + -R.ofQ 0) * (R.ofQ (-1) + -R.ofQ 0) * R.ofQ (invSucc 5))))
      (ofR (R.ofQ (invSucc 11))) :=
  ⟨RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 3)) (.mul (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 5)))) (.neg (.mul (.const 0) (.const 0)))) (.neg (.add (.mul (.const (invSucc 3)) (.mul (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 5)))) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.const (invSucc 11)))
      fun v => by qrh2,
    RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.mul (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 5))))) (.neg (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.mul (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 5))))))))
      (e2 := (.const 0))
      fun v => by qrh2⟩

theorem ss_quad_alg (D : Cx) :
    Eqv (D * ofR ((R.ofQ 1 + -R.ofQ 0) * (R.ofQ 1 + -R.ofQ 0) * R.ofQ (invSucc 1)) + -(D * ofR ((R.ofQ (-1) + -R.ofQ 0) * (R.ofQ (-1) + -R.ofQ 0) * R.ofQ (invSucc 1))))
      (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.const 0))
      fun v => by qrh2,
    RE.eqv [(D).re, (D).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.const 1) (.neg (.const 0))) (.add (.const 1) (.neg (.const 0)))) (.const (invSucc 1))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.const (-1)) (.neg (.const 0))) (.add (.const (-1)) (.neg (.const 0)))) (.const (invSucc 1))))))))
      (e2 := (.const 0))
      fun v => by qrh2⟩

theorem ss_lin_alg :
    Eqv (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 1) + -(ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ (-1))))
      (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.add (.mul (.const (invSucc 1)) (.const (-1))) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.const 1))
      fun v => by qrh2,
    RE.eqv []
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const 1))) (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const (-1)))))))
      (e2 := (.const 0))
      fun v => by qrh2⟩

theorem ss_linneg_alg :
    Eqv ((-ofR (R.ofQ (invSucc 1))) * ofR (R.ofQ 1) + -((-ofR (R.ofQ (invSucc 1))) * ofR (R.ofQ (-1))))
      (-ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
      (e1 := (.add (.add (.mul (.neg (.const (invSucc 1))) (.const 1)) (.neg (.mul (.neg (.const 0)) (.const 0)))) (.neg (.add (.mul (.neg (.const (invSucc 1))) (.const (-1))) (.neg (.mul (.neg (.const 0)) (.const 0)))))))
      (e2 := (.neg (.const 1)))
      fun v => by qrh2,
    RE.eqv []
      (e1 := (.add (.add (.mul (.neg (.const (invSucc 1))) (.const 0)) (.mul (.neg (.const 0)) (.const 1))) (.neg (.add (.mul (.neg (.const (invSucc 1))) (.const 0)) (.mul (.neg (.const 0)) (.const (-1)))))))
      (e2 := (.neg (.const 0)))
      fun v => by qrh2⟩

theorem ss_imK_re (n s : R) (Qv : Cx) :
    R.Eqv (((⟨R.ofQ 0, -n⟩ : Cx) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (n * (R.ofQ (invSucc 7) * (s * s) * Qv.im)) :=
  RE.eqv [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.neg (.var 0)) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 3))))
    fun v => by qrh2

theorem ss_imK2_re (n s : R) (Qv : Cx) :
    R.Eqv (((⟨R.ofQ 0, n⟩ : Cx) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (-(n * (R.ofQ (invSucc 7) * (s * s) * Qv.im))) :=
  RE.eqv [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.var 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.neg (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 3)))))
    fun v => by qrh2

theorem ss_reK_re (n s : R) (Qv : Cx) :
    R.Eqv (((⟨n, R.ofQ 0⟩ : Cx) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (n * (R.ofQ (invSucc 7) * (s * s) * Qv.re)) :=
  RE.eqv [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 2))))
    fun v => by qrh2

theorem ss_reK2_re (n s : R) (Qv : Cx) :
    R.Eqv (((⟨-n, R.ofQ 0⟩ : Cx) * (ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s) * Qv)).re)
      (-(n * (R.ofQ (invSucc 7) * (s * s) * Qv.re))) :=
  RE.eqv [n, s, (Qv).re, (Qv).im]
    (e1 := (.add (.mul (.neg (.var 0)) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))) (.var 2)))))))
    (e2 := (.neg (.mul (.var 0) (.mul (.mul (.const (invSucc 7)) (.mul (.var 1) (.var 1))) (.var 2)))))
    fun v => by qrh2

theorem ss_w8_re (s : R) :
    R.Eqv ((ofR (R.ofQ (invSucc 7)) * (ofR s * ofR s)).re)
      (R.ofQ (invSucc 7) * (s * s)) :=
  RE.eqv [s]
    (e1 := (.add (.mul (.const (invSucc 7)) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0)))))))
    (e2 := (.mul (.const (invSucc 7)) (.mul (.var 0) (.var 0))))
    fun v => by qrh2

theorem ss_K1I_re (n : R) (I : Cx) :
    R.Eqv (((⟨R.ofQ 0, -n⟩ : Cx) * I).re)
      (n * I.im) :=
  RE.eqv [n, (I).re, (I).im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.neg (.var 0)) (.var 2)))))
    (e2 := (.mul (.var 0) (.var 2)))
    fun v => by qrh2

theorem ss_K2I_re (n : R) (I : Cx) :
    R.Eqv (((⟨R.ofQ 0, n⟩ : Cx) * I).re)
      (-(n * I.im)) :=
  RE.eqv [n, (I).re, (I).im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))))
    (e2 := (.neg (.mul (.var 0) (.var 2))))
    fun v => by qrh2

theorem ss_K3I_re (n : R) (I : Cx) :
    R.Eqv (((⟨n, R.ofQ 0⟩ : Cx) * I).re)
      (n * I.re) :=
  RE.eqv [n, (I).re, (I).im]
    (e1 := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := (.mul (.var 0) (.var 1)))
    fun v => by qrh2

theorem ss_K4I_re (n : R) (I : Cx) :
    R.Eqv (((⟨-n, R.ofQ 0⟩ : Cx) * I).re)
      (-(n * I.re)) :=
  RE.eqv [n, (I).re, (I).im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := (.neg (.mul (.var 0) (.var 1))))
    fun v => by qrh2


theorem ss_le_add_nn {x y : R} (hy : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrh2))
    (R.add_le_add (R.le_refl _) hy)

theorem ss_add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by qrh2)) (R.add_le_add ha hb)

section Path

variable {e S : Nat} {z : Cx}

/-- `Re P(t) ≥ 1/(2e+2)` for every `t`. -/
theorem spth_re (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : R.Le (R.ofQ (invSucc (2 * e + 1))) (spth e z t).re := by
  show R.Le _ (z.re + (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t))
  have h1 : R.Le (-R.ofQ (invSucc (4 * e + 5))) (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc (4 * e + 5))))
      (e2 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-(sbq e))))) fun _ => by qsb))
      (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (scl_lo e t)))
  have h2 : R.Le (R.ofQ (invSucc (2 * e + 1))) (R.ofQ (invSucc e) + -R.ofQ (invSucc (4 * e + 5))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * e + 1)))
      (e2 := .add (.add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1)))) (.neg (.const (invSucc (2 * e + 1)))))
      fun _ => by qrh2)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti (show 2 * e + 1 ≤ 4 * e + 5 by omega))))) ?_
    exact R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1)))) (.neg (.const (invSucc (4 * e + 5)))))
      (e2 := .add (.const (invSucc e)) (.neg (.const (invSucc (4 * e + 5))))) fun _ => by qrh2)
  exact R.le_trans h2 (R.add_le_add hz h1)

/-- `‖P(t)‖ ≤ S + 2`. -/
theorem spth_norm (hS : R.Le (norm z) (R.ofQ (mq S))) (t : R) : R.Le (norm (spth e z t)) (R.ofQ (mq (S + 2))) := by
  have hx : R.Le (R.abs (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t)) (R.ofQ (mq 2)) := by
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le (c := invSucc 1) (by decide))
      (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (rmul_le2 (R.abs_ofQ_le (c := invSucc 1) (by decide)) (scl_abs2 e t)
        (R.ofQ_le (invSucc_nonneg 1)) (R.abs_nonneg _)))) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (mq 2))))
      (e2 := .const (invSucc 1 + invSucc 1 * mq 2)) fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_ofR _) hx))
    (R.le_of_eqv (mq_addR _ _)))

theorem spth_LD (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) (t : R) : LD (2 * e + 1) (S + 2) (spth e z t) := ⟨spth_re hz t, spth_norm hS t⟩

theorem spth_low (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : R.Le (R.ofQ (invSucc (2 * e + 1))) (norm (spth e z t)) :=
  R.le_trans (spth_re hz t) (R.le_trans (R.le_abs_self' _) (abs_re_le _))

/-- `P(t)` apart from `0`. -/
abbrev sPa (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : Apart0 (spth e z t) := ⟨2 * e + 1, spth_low hz t⟩

/-- `G(t) = log P(t)`. -/
abbrev sG (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) (t : R) : Cx := lgD (2 * e + 1) (S + 2) (spth e z t) (spth_LD hz hS t)

/-- `g(t) = ½/P(t)`. -/
abbrev ssg (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : Cx := ofR (R.ofQ (invSucc 1)) * inv (spth e z t) (sPa hz t)

theorem spth_uci : UCI (spth e z) 1 (fun k => k) := fun k x y _ _ hxy => by
  refine R.le_of_eqv_of_le (norm_respects (ss_sub_alg z _ _)) (R.le_of_eqv_of_le (norm_ofR _) ?_)
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [scl e x, scl e y]
    (e1 := .add (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0)))
      (.neg (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 1)))))
    (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrh2)) ?_
  refine R.le_trans (R.abs_mul_le_of (invSucc_nonneg 1) (R.abs_ofQ_le (by decide))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.abs_clampQ_sub _ _ x y)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hxy) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (invSucc k)))
    (e2 := .const (invSucc 1 * invSucc k)) fun _ => Q.eqv_refl _)) (R.ofQ_le (by
      unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega))

theorem sG_resp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) : ∀ x y, R.Eqv x y → Eqv (sG hz hS x) (sG hz hS y) := fun _ _ h =>
  log_resp _ _ (add_respects (eqv_refl _) (ofR_respects' (R.add_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.clampQ_respects _ _ h)))))

set_option maxHeartbeats 1000000 in
/-- **`G'(t) = g(t)`** on `|t| ≤ 1`, from the derivative of `log`. -/
theorem sG_deriv (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) : HasDerivRM (sG hz hS) (ssg hz) 1 (fun k => lgW (2 * e + 1) (S + 2) k + (2 * e + 2)) := by
  intro k x h hx hh hhk
  have hk1 : R.Le (R.abs h) (R.ofQ (invSucc (lgW (2 * e + 1) (S + 2) k))) :=
    R.le_trans hhk (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hk2 : R.Le (R.abs h) (R.ofQ (invSucc (2 * e + 2))) :=
    R.le_trans hhk (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hx1 : R.Le (R.ofQ (-1)) x :=
    R.le_trans (R.le_of_eqv ofQ_neg1) (R.le_trans (R.neg_le_neg hx) (neg_abs_le x))
  have hx2 : R.Le x (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.le_of_le_of_eqv hx (R.eqv_symm ofQ_one_mq))
  have hsx : R.Eqv (scl e x) x := scl_eqv e hx1 hx2
  have hh1 : R.Le (-R.ofQ (invSucc (2 * e + 2))) h := R.le_trans (R.neg_le_neg hk2) (neg_abs_le h)
  have hh2 : R.Le h (R.ofQ (invSucc (2 * e + 2))) := R.le_trans (R.le_abs_self' _) hk2
  have hxh1 : R.Le (R.ofQ (-(sbq e))) (x + h) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(sbq e))) (e2 := .add (.const (-1)) (.neg (.const (invSucc (2 * e + 2)))))
      fun _ => by qsb)) (R.add_le_add hx1 hh1)
  have hxh2 : R.Le (x + h) (R.ofQ (sbq e)) :=
    R.le_trans (R.add_le_add hx2 hh2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (2 * e + 2))))
      (e2 := .const (sbq e)) fun _ => by qsb))
  have hsxh : R.Eqv (scl e (x + h)) (x + h) := R.clampQ_eqv hxh1 hxh2
  -- `P(x + h) = P(x) + ½h`
  have eP : Eqv (spth e z (x + h)) (spth e z x + ofR (R.ofQ (invSucc 1) * h)) := by
    refine eqv_trans (add_respects (eqv_refl z) (ofR_respects' (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) hsxh)) (RE.eqv [x, h]
        (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
        (e2 := .add (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0))) (.mul (.const (invSucc 1)) (.var 1)))
        fun v => by qrh2)))) ?_
    exact eqv_trans (ss_split_alg z _ _) (add_respects (add_respects (eqv_refl z) (ofR_respects'
      (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hsx))))) (eqv_refl _))
  have hLD' : LD (2 * e + 1) (S + 2) (spth e z x + ofR (R.ofQ (invSucc 1) * h)) :=
    ⟨R.le_of_le_of_eqv (spth_LD hz hS (x + h)).1 eP.1, R.le_of_eqv_of_le (norm_respects (eqv_symm eP)) (spth_LD hz hS (x + h)).2⟩
  have hhalf : R.Le (R.abs (R.ofQ (invSucc 1) * h)) (R.abs h) :=
    R.le_trans (R.abs_mul_le_of (invSucc_nonneg 1) (R.abs_ofQ_le (by decide))) (R.le_trans
      (R.mul_le_mul_nonneg (R.ofQ_le (by decide : Q.Le (invSucc 1) 1)) (R.abs_nonneg _))
      (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrh2)))
  have hsmall : R.Le (norm (ofR (R.ofQ (invSucc 1) * h))) (R.ofQ (invSucc (lgW (2 * e + 1) (S + 2) k))) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_trans hhalf hk1)
  have hd := lg_hasDeriv (2 * e + 1) (S + 2) k (spth e z x) (ofR (R.ofQ (invSucc 1) * h)) (spth_LD hz hS x) hLD' hsmall
  have e1 : Eqv (sG hz hS (x + h)) (lgD (2 * e + 1) (S + 2) (spth e z x + ofR (R.ofQ (invSucc 1) * h)) hLD') :=
    log_resp _ _ eP
  have e2 : Eqv (ssg hz x * ofR h) (inv (spth e z x) (apart_of_re (spth_LD hz hS x).1) * ofR (R.ofQ (invSucc 1) * h)) :=
    eqv_trans (ss_gh_alg _ _) (mul_respects (inv_resp (eqv_refl _) _ _) (eqv_refl _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (eqv_refl _)) (neg_respects e2))) (R.le_trans hd ?_)
  exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg k)) (R.le_of_eqv_of_le (norm_ofR _) hhalf)

theorem ha1 : Q.Le (Q.abs (-1)) (mq 1) := by decide
theorem hb1 : Q.Le (Q.abs 1) (mq 1) := by decide
theorem hab1 : Q.Le (-1) 1 := by decide

/-- **`log(z+1) − log z = ∫_{−1}^{1} ½/P(t) dt`.** -/
theorem intI_sg (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) {ω : Nat → Nat} (hg : UCI (ssg hz) 1 ω) :
    Eqv (intI (ssg hz) hg ha1 hb1) (lz (z + ofR (R.ofQ 1)) (re_succ1 hz) + -lz z hz) := by
  refine eqv_trans (intI_ftc hg (sG_deriv hz hS) (sG_resp hz hS) (Nat.le_refl 1) ha1 hb1) (add_respects ?_ (neg_respects ?_))
  · refine log_resp _ _ (add_respects (eqv_refl z) (ofR_respects' (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (scl_eqv e (R.ofQ_le hab1) (R.le_refl _)))) ?_)))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const 1))) (e2 := .const 1) fun _ => by qrh2
  · refine log_resp _ _ (eqv_trans (add_respects (eqv_refl z) (ofR_respects' (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) (scl_eqv e (R.le_refl _) (R.ofQ_le hab1)))) ?_))) (addz2_alg z))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-1)))) (e2 := .const 0) fun _ => by qrh2

end Path


/-! ## Elementary integrals -/

theorem uci_const (c : Cx) (M : Nat) : UCI (fun _ => c) M (fun k => k) := fun k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero c))) (R.ofQ_le (invSucc_nonneg k))

/-- A Lipschitz real function gives a uniformly continuous integrand. -/
theorem uci_lipP {f : R → R} {M P : Nat}
    (hf : ∀ x y, R.Le (R.abs (f x + -f y)) (R.ofQ (mq (P + 1)) * R.abs (x + -y))) :
    UCI (fun t => ofR (f t)) M (fun k => k * (P + 1) + P) := fun k x y _ _ hxy => by
  have e : Eqv (ofR (f x) + -ofR (f y)) (ofR (f x + -f y)) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by qrh2⟩
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (hf x y) ?_))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hxy) (R.le_of_eqv ?_)
  exact R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq (P + 1))) (.const (invSucc (k * (P + 1) + P))))
    (e2 := .const (invSucc (k * (P + 1) + P) * mq (P + 1))) fun _ => by qrh2) (R.ofQ_eqv (by unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))

theorem uci_id0 : UCI (fun t => ofR (t + -R.ofQ 0)) 1 (fun k => k * (0 + 1) + 0) :=
  uci_lipP fun x y => R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
    (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.add (.var 1) (.neg (.const 0))))) (e2 := .add (.var 0) (.neg (.var 1)))
    fun v => by qrh2)) (RE.eqv [R.abs (x + -y)] (e1 := .var 0) (e2 := .mul (.const (mq (0 + 1))) (.var 0)) fun v => by qrh2))

theorem uci_scl (e : Nat) : UCI (fun t => ofR (scl e t)) 1 (fun k => k * (0 + 1) + 0) := uci_lipP (scl_lip e)

/-- `∫_{−1}^{1} ½ dt = 1`. -/
theorem intI_half : Eqv (intI (fun _ => ofR (R.ofQ (invSucc 1))) (uci_const _ 1) ha1 hb1) (ofR (R.ofQ 1)) :=
  eqv_trans (intI_ftc (uci_const _ 1) (lin_hasDerivRM (ofR (R.ofQ (invSucc 1))) 1)
    (fun _ _ h => mul_respects (eqv_refl _) (ofR_respects' h)) (Nat.le_refl 1) ha1 hb1) ss_lin_alg

/-- `∫_{−1}^{1} (−½) dt = −1`. -/
theorem intI_mhalf : Eqv (intI (fun _ => -ofR (R.ofQ (invSucc 1))) (uci_const _ 1) ha1 hb1) (-ofR (R.ofQ 1)) :=
  eqv_trans (intI_ftc (uci_const _ 1) (lin_hasDerivRM (-ofR (R.ofQ (invSucc 1))) 1)
    (fun _ _ h => mul_respects (eqv_refl _) (ofR_respects' h)) (Nat.le_refl 1) ha1 hb1) ss_linneg_alg

theorem quad_resp (D : Cx) (m : Q) : ∀ x y, R.Eqv x y → Eqv (quadG D m x) (quadG D m y) := fun _ _ h =>
  mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.mul_respects (R.add_respects h (R.eqv_refl _))
    (R.add_respects h (R.eqv_refl _))) (R.eqv_refl _)))

theorem cub_resp (D : Cx) (m : Q) : ∀ x y, R.Eqv x y → Eqv (cubG D m x) (cubG D m y) := fun _ _ h =>
  mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.mul_respects (R.mul_respects (R.add_respects h (R.eqv_refl _))
    (R.add_respects h (R.eqv_refl _))) (R.add_respects h (R.eqv_refl _))) (R.eqv_refl _)))

/-- **The odd part integrates to `0`**: `∫_{−1}^{1} (−¼) t dt = 0` (with the clamp). -/
theorem intI_odd (e : Nat) :
    Eqv (intI (fun t => ofR (R.ofQ (-(invSucc 3))) * ofR (scl e t)) (uci_cmul _ (uci_scl e)) ha1 hb1) (ofR (R.ofQ 0)) := by
  refine eqv_trans (intI_congr_on (uci_cmul _ (uci_scl e)) (uci_cmul (ofR (R.ofQ (-(invSucc 3)))) uci_id0) ha1 hb1 ha1 hb1 hab1
    fun q hq1 hq2 => eqv_trans (mul_respects (eqv_refl _) (ofR_respects' (scl_eqv e (R.ofQ_le hq1) (R.ofQ_le hq2)))) (ss_odd_alg _)) ?_
  exact eqv_trans (intI_ftc (uci_cmul _ uci_id0) (quadG_deriv (ofR (R.ofQ (-(invSucc 3)))) 0 1) (quad_resp _ _) (Nat.le_refl 1) ha1 hb1)
    (ss_quad_alg _)

/-- The weight `t²/8`. -/
abbrev sW (e : Nat) (t : R) : Cx := ofR (R.ofQ (invSucc 7)) * (ofR (scl e t) * ofR (scl e t))

theorem quadG_dbd (x : R) (hx : R.Le (R.abs x) (R.ofQ (mq 1))) :
    R.Le (norm (ofR (R.ofQ (invSucc 3)) * ofR (x + -R.ofQ 0))) (R.ofQ (mq 1)) := by
  have h1 : R.Le (norm (ofR (R.ofQ (invSucc 3)))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (c := 1) (by decide))
  have h2 : R.Le (norm (ofR (x + -R.ofQ 0))) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun v => by qrh2)) hx)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.ofQ_le (by decide)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (mq 1))) (e2 := .const (mq 1)) fun _ => by qrh2

theorem uci_quadG : UCI (quadG (ofR (R.ofQ (invSucc 3))) 0) 1
    (fun k => cxM (ofR (R.ofQ (invSucc 3))) * (0 + 1) + (1 + 1) * (k + 1)) :=
  uci_of_derivRM (Nat.le_refl 1) (quadG_deriv (ofR (R.ofQ (invSucc 3))) 0 1) (Bg := 1) quadG_dbd (quad_resp _ _)

/-- **`∫_{−1}^{1} t²/8 dt = 1/12`** (with the clamp), for any modulus of the integrand. -/
theorem intI_sW (e : Nat) {ω : Nat → Nat} (hg : UCI (sW e) 1 ω) : Eqv (intI (sW e) hg ha1 hb1) (ofR (R.ofQ (invSucc 11))) := by
  refine eqv_trans (intI_congr_on hg uci_quadG ha1 hb1 ha1 hb1 hab1 fun q hq1 hq2 => ?_) ?_
  · exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (ofR_respects' (scl_eqv e (R.ofQ_le hq1) (R.ofQ_le hq2)))
      (ofR_respects' (scl_eqv e (R.ofQ_le hq1) (R.ofQ_le hq2))))) (ss_w8_alg _)
  · exact eqv_trans (intI_ftc uci_quadG (cubG_deriv (ofR (R.ofQ (invSucc 3))) (m := 0) (M := 1) (by decide)) (cub_resp _ _)
      (Nat.le_refl 1) ha1 hb1) ss_cub_alg

/-! ## The integral representation -/

theorem ss_normSq_shift {z : Cx} (h0 : R.Le (R.ofQ 0) z.re) {s : R} (hs : R.Le (R.ofQ 0) s) :
    R.Le (normSq z) (normSq (z + ofR s)) := by
  show R.Le (z.re * z.re + z.im * z.im) ((z.re + s) * (z.re + s) + (z.im + R.ofQ 0) * (z.im + R.ofQ 0))
  refine R.le_trans (ss_le_add_nn (R.mul_nonneg hs (ss_add_nn (ss_add_nn h0 h0) hs))) (R.le_of_eqv ?_)
  exact RE.eqv [z.re, z.im, s] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.add (.add (.var 0) (.var 0)) (.var 2))))
    (e2 := .add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.const 0)) (.add (.var 1) (.const 0)))) fun v => by qrh2
theorem normSq_inv_mul (w : Cx) (a : Apart0 w) : R.Eqv (normSq w * normSq (inv w a)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (normSq_mul w (inv w a))) (R.eqv_trans (normSq_respects (mul_inv w a)) normSq_one)

section Rep

variable {e S : Nat} {z : Cx}

theorem zh_re (hz : R.Le (R.ofQ (invSucc e)) z.re) : R.Le (R.ofQ (invSucc e)) (z + ofR (R.ofQ (invSucc 1))).re :=
  R.le_trans hz (ss_le_add_nn (R.ofQ_le (invSucc_nonneg 1)))

/-- `z + ½` apart from `0`. -/
abbrev sPa2 (hz : R.Le (R.ofQ (invSucc e)) z.re) : Apart0 (z + ofR (R.ofQ (invSucc 1))) := apart_of_re (zh_re hz)

/-- `Q(t) = 1/((z+½) P(t))`. -/
abbrev sQ (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : Cx := inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz) * inv (spth e z t) (sPa hz t)

/-- The integrand `(t²/8) Q(t)`. -/
abbrev sK (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : Cx := sW e t * sQ hz t

theorem sQ_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) (t : R) : R.Le (norm (sQ hz t)) (R.ofQ (mq (2 * (e + 1) * (2 * (2 * e + 1 + 1))))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_inv_le _ _) (norm_inv_le _ _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * (e + 1)))) (.const (mq (2 * (2 * e + 1 + 1)))))
      (e2 := .const (mq (2 * (e + 1) * (2 * (2 * e + 1 + 1))))) fun _ => by qrh2)))

theorem sW_bd (e : Nat) (t : R) : R.Le (norm (sW e t)) (R.ofQ (mq 1)) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 7)) (invSucc 7))))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t)) (R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.ofQ_le (invSucc_nonneg 7)) (norm_nonneg _)) ?_)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 7)) (.mul (.const (mq 2)) (.const (mq 2))))
    (e2 := .const (invSucc 7 * (mq 2 * mq 2))) fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide))

/-- The abstract form of the pointwise identity: with `a·ia = 1` and `(a + ½c)·iP = 1`,
  `a·(½ iP) − ½ = (⅛ c²)(ia·iP) + ia·(−¼ c)`. -/
theorem sK_core (a c ia iP : Cx) (ha : Eqv (a * ia) (ofR (R.ofQ 1)))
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
      (sK hz t + inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz) * (ofR (R.ofQ (-(invSucc 3))) * ofR (scl e t))) :=
  sK_core (z + ofR (R.ofQ (invSucc 1))) (ofR (scl e t)) (inv _ (sPa2 hz)) (inv _ (sPa hz t)) (mul_inv _ _)
    (eqv_trans (mul_respects (eqv_symm (ss_pth_alg z (scl e t))) (eqv_refl _)) (mul_inv _ _))

set_option maxHeartbeats 1000000 in
/-- **`r(z) = ∫_{−1}^{1} (t²/8) Q(t) dt`**, for any modulus of the integrand. -/
theorem rS_int (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) {ω : Nat → Nat} (hg : UCI (sK hz) 1 ω) :
    Eqv (rS z hz) (intI (sK hz) hg ha1 hb1) := by
  have hq : Eqv (z + ofR (R.ofQ qhalf)) (z + ofR (R.ofQ (invSucc 1))) :=
    add_respects (eqv_refl _) (ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv qhalf invSucc; decide)))
  have u1 := uci_cmul (ofR (R.ofQ (invSucc 1))) (uci_inv (spth_low hz) (spth_uci (e := e) (z := z)))
  have u2 := uci_cmul (z + ofR (R.ofQ (invSucc 1))) u1
  have u3 := uci_const (-ofR (R.ofQ (invSucc 1))) 1
  have u6 := uci_cmul (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (uci_cmul (ofR (R.ofQ (-(invSucc 3)))) (uci_scl e))
  -- `r = (z+½)∫g + ∫(−½)`
  refine eqv_trans (add_respects (mul_respects hq (eqv_symm (intI_sg hz hS u1))) (eqv_symm intI_mhalf)) ?_
  refine eqv_trans (add_respects (eqv_symm (intI_cmul _ u1 u2 ha1 hb1)) (eqv_refl _)) ?_
  refine eqv_trans (eqv_symm (intI_add u2 u3 (uci_add u2 u3) ha1 hb1)) ?_
  -- pointwise rewrite
  refine eqv_trans (intI_congr (uci_add u2 u3) (uci_add hg u6) ha1 hb1 ha1 hb1 fun t => sK_alg hz t) ?_
  refine eqv_trans (intI_add hg u6 (uci_add hg u6) ha1 hb1) ?_
  refine eqv_trans (add_respects (eqv_refl _) (intI_cmul _ (uci_cmul _ (uci_scl e)) u6 ha1 hb1)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (intI_odd e))) ?_
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_zero_r _))) (addz2_alg _)

/-! ## The bound -/

/-- **`|z|² |Im Q(t)| ≤ 1`** on `[−1, 1]`. -/
theorem imQ_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) {t : R} (h1 : R.Le (R.ofQ (-1)) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.abs (normSq z * (sQ hz t).im)) (R.ofQ 1) := by
  have hz0 : R.Le (R.ofQ 0) z.re := R.le_trans (R.ofQ_le (invSucc_nonneg e)) hz
  have hNa : R.Le (normSq z) (normSq (z + ofR (R.ofQ (invSucc 1)))) := ss_normSq_shift hz0 (R.ofQ_le (invSucc_nonneg 1))
  have hs : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-1))))
      fun _ => by qrh2)) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) ?_))
    exact R.le_of_le_of_eqv h1 (R.eqv_symm (scl_eqv e h1 h2))
  have hNP : R.Le (normSq z) (normSq (spth e z t)) := ss_normSq_shift hz0 hs
  have hia := normSq_inv_mul _ (sPa2 hz)
  have hiP := normSq_inv_mul _ (sPa hz t)
  have hQ := normSq_mul (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (inv (spth e z t) (sPa hz t))
  have hn0 := normSq_nonneg z
  have hXX : R.Le (R.abs (normSq z * (sQ hz t).im) * R.abs (normSq z * (sQ hz t).im)) (R.ofQ 1 * R.ofQ 1) := by
    refine R.le_of_eqv_of_le (st_abs_sq _) (R.le_of_eqv_of_le (RE.eqv [normSq z, (sQ hz t).im]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      fun v => by qrh2) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hn0 hn0) (im_sq_le _)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hn0 hn0) (R.le_of_eqv hQ)) ?_
    have hprod : R.Le (normSq z * normSq z) (normSq (z + ofR (R.ofQ (invSucc 1))) * normSq (spth e z t)) :=
      rmul_le2 hNa hNP (normSq_nonneg _) hn0
    refine R.le_trans (R.mul_le_mul_nonneg hprod (R.mul_nonneg (normSq_nonneg _) (normSq_nonneg _))) ?_
    refine R.le_of_eqv (R.eqv_trans (RE.eqv [normSq (z + ofR (R.ofQ (invSucc 1))), normSq (spth e z t),
      normSq (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)), normSq (inv (spth e z t) (sPa hz t))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      fun v => by qrh2) (R.mul_respects hia hiP))
  exact R.le_of_sq_le_ge1 (R.abs_nonneg _) (R.le_refl _) hXX

/-- **`|z|² |Re Q(t)| ≤ 1`** on `[−1, 1]`. -/
theorem reQ_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) {t : R} (h1 : R.Le (R.ofQ (-1)) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.abs (normSq z * (sQ hz t).re)) (R.ofQ 1) := by
  have hz0 : R.Le (R.ofQ 0) z.re := R.le_trans (R.ofQ_le (invSucc_nonneg e)) hz
  have hNa : R.Le (normSq z) (normSq (z + ofR (R.ofQ (invSucc 1)))) := ss_normSq_shift hz0 (R.ofQ_le (invSucc_nonneg 1))
  have hs : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) + R.ofQ (invSucc 1) * scl e t) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (-1))))
      fun _ => by qrh2)) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) ?_))
    exact R.le_of_le_of_eqv h1 (R.eqv_symm (scl_eqv e h1 h2))
  have hNP : R.Le (normSq z) (normSq (spth e z t)) := ss_normSq_shift hz0 hs
  have hia := normSq_inv_mul _ (sPa2 hz)
  have hiP := normSq_inv_mul _ (sPa hz t)
  have hQ := normSq_mul (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (inv (spth e z t) (sPa hz t))
  have hn0 := normSq_nonneg z
  have hXX : R.Le (R.abs (normSq z * (sQ hz t).re) * R.abs (normSq z * (sQ hz t).re)) (R.ofQ 1 * R.ofQ 1) := by
    refine R.le_of_eqv_of_le (st_abs_sq _) (R.le_of_eqv_of_le (RE.eqv [normSq z, (sQ hz t).re]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      fun v => by qrh2) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hn0 hn0) (re_sq_le _)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hn0 hn0) (R.le_of_eqv hQ)) ?_
    have hprod : R.Le (normSq z * normSq z) (normSq (z + ofR (R.ofQ (invSucc 1))) * normSq (spth e z t)) :=
      rmul_le2 hNa hNP (normSq_nonneg _) hn0
    refine R.le_trans (R.mul_le_mul_nonneg hprod (R.mul_nonneg (normSq_nonneg _) (normSq_nonneg _))) ?_
    refine R.le_of_eqv (R.eqv_trans (RE.eqv [normSq (z + ofR (R.ofQ (invSucc 1))), normSq (spth e z t),
      normSq (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)), normSq (inv (spth e z t) (sPa hz t))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      fun v => by qrh2) (R.mul_respects hia hiP))
  exact R.le_of_sq_le_ge1 (R.abs_nonneg _) (R.le_refl _) hXX

/-- One side of the bound: if `Re(K·sK(t)) ≤ Re sW(t)` on `[−1, 1]` then `Re(K·∫sK) ≤ 1/12`. -/
theorem side_bd (hz : R.Le (R.ofQ (invSucc e)) z.re) {ω : Nat → Nat} (hg : UCI (sK hz) 1 ω) (K : Cx)
    (hK : ∀ y, R.Le (R.ofQ (-1)) y → R.Le y (R.ofQ 1) → R.Le (K * sK hz y).re (sW e y).re) :
    R.Le (K * intI (sK hz) hg ha1 hb1).re (R.ofQ (invSucc 11)) := by
  have uW := uci_cmul (ofR (R.ofQ (invSucc 7))) (uci_mul (B1 := 2) (B2 := 2) (uci_scl e) (uci_scl e)
    (fun t => R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t)) (fun t => R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t)))
  have e1 := intI_cmul K hg (uci_cmul K hg) ha1 hb1
  refine R.le_of_eqv_of_le (R.eqv_symm e1.1) (R.le_trans (intI_re_mono' (uci_cmul K hg) uW (Nat.le_refl 1) ha1 hb1 hab1 hK) ?_)
  exact R.le_of_eqv (intI_sW e uW).1

/-- `w·(x·y) ≤ x` when `w ≥ 0`, `x ≥ 0`... packaged: `n·(c·q) ≤ c` from `|n q| ≤ 1`, `0 ≤ c`. -/
theorem side_pt {n c q : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le (R.abs (n * q)) (R.ofQ 1)) : R.Le (n * (c * q)) c :=
  R.le_trans (R.le_of_eqv (RE.eqv [n, c, q] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    fun v => by qrh2)) (R.le_trans (R.mul_le_mul_left' hc (R.le_trans (R.le_abs_self' _) h))
      (R.le_of_eqv (RE.eqv [c] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrh2)))

theorem side_pt' {n c q : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le (R.abs (n * q)) (R.ofQ 1)) : R.Le (-(n * (c * q))) c :=
  R.le_trans (R.le_of_eqv (RE.eqv [n, c, q] (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (e2 := .mul (.var 1) (.neg (.mul (.var 0) (.var 2))))
    fun v => by qrh2)) (R.le_trans (R.mul_le_mul_left' hc (R.le_trans (R.neg_le_abs _) h))
      (R.le_of_eqv (RE.eqv [c] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrh2)))

theorem ss_w_nonneg (e : Nat) (t : R) : R.Le (R.ofQ 0) (R.ofQ (invSucc 7) * (scl e t * scl e t)) :=
  R.mul_nonneg (R.ofQ_le (invSucc_nonneg 7)) (R.mul_self_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **`|z|² |Im r(z)| ≤ 1/12`.** -/
theorem rS_im_sharp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) : R.Le (R.abs (normSq z * (rS z hz).im)) (R.ofQ (invSucc 11)) := by
  have hg := uci_mul (uci_cmul (ofR (R.ofQ (invSucc 7))) (uci_mul (B1 := 2) (B2 := 2) (uci_scl e) (uci_scl e)
    (fun t => R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t)) (fun t => R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t))))
    (uci_cmul (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (uci_inv (spth_low hz) (spth_uci (e := e) (z := z)))) (sW_bd e) (sQ_bd hz)
  have hI := rS_int hz hS hg
  refine R.le_of_eqv_of_le (R.abs_respects (R.mul_respects (R.eqv_refl _) hI.2)) (R.abs_le_of_both ?_ ?_)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K1I_re (normSq z) _)) (side_bd hz hg ⟨R.ofQ 0, -normSq z⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_imK_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt (ss_w_nonneg e y) (imQ_bd hz hy1 hy2)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K2I_re (normSq z) _)) (side_bd hz hg ⟨R.ofQ 0, normSq z⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_imK2_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt' (ss_w_nonneg e y) (imQ_bd hz hy1 hy2)

set_option maxHeartbeats 1000000 in
/-- **`|z|² |Re r(z)| ≤ 1/12`.** -/
theorem rS_re_sharp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) : R.Le (R.abs (normSq z * (rS z hz).re)) (R.ofQ (invSucc 11)) := by
  have hg := uci_mul (uci_cmul (ofR (R.ofQ (invSucc 7))) (uci_mul (B1 := 2) (B2 := 2) (uci_scl e) (uci_scl e)
    (fun t => R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t)) (fun t => R.le_of_eqv_of_le (norm_ofR _) (scl_abs2 e t))))
    (uci_cmul (inv (z + ofR (R.ofQ (invSucc 1))) (sPa2 hz)) (uci_inv (spth_low hz) (spth_uci (e := e) (z := z)))) (sW_bd e) (sQ_bd hz)
  have hI := rS_int hz hS hg
  refine R.le_of_eqv_of_le (R.abs_respects (R.mul_respects (R.eqv_refl _) hI.1)) (R.abs_le_of_both ?_ ?_)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K3I_re (normSq z) _)) (side_bd hz hg ⟨normSq z, R.ofQ 0⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_reK_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt (ss_w_nonneg e y) (reQ_bd hz hy1 hy2)
  · refine R.le_of_eqv_of_le (R.eqv_symm (ss_K4I_re (normSq z) _)) (side_bd hz hg ⟨-normSq z, R.ofQ 0⟩ fun y hy1 hy2 => ?_)
    refine R.le_of_eqv_of_le (ss_reK2_re _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (ss_w8_re _)))
    exact side_pt' (ss_w_nonneg e y) (reQ_bd hz hy1 hy2)

/-- **`|z|² ‖r(z)‖ ≤ 1/6`** (`ℓ¹` norm). -/
theorem rS_norm_sharp (hz : R.Le (R.ofQ (invSucc e)) z.re) (hS : R.Le (norm z) (R.ofQ (mq S))) : R.Le (normSq z * norm (rS z hz)) (R.ofQ (invSucc 5)) := by
  have hn0 := normSq_nonneg z
  have e1 : R.Eqv (normSq z * norm (rS z hz)) (R.abs (normSq z * (rS z hz).re) + R.abs (normSq z * (rS z hz).im)) := by
    show R.Eqv (normSq z * (R.abs (rS z hz).re + R.abs (rS z hz).im)) _
    refine R.eqv_trans (RE.eqv [normSq z, R.abs (rS z hz).re, R.abs (rS z hz).im]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qrh2) ?_
    refine R.add_respects ?_ ?_
    · exact R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hn0) (R.eqv_refl _)))
    · exact R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hn0) (R.eqv_refl _)))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add (rS_re_sharp hz hS) (rS_im_sharp hz hS)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc 11)) (.const (invSucc 11))) (e2 := .const (invSucc 5)) fun _ => by qrh2

end Rep

end Cx

end TDLean.Constructive
