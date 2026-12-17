/-
  TDLean.Constructive.CxDivZero -- **dividing a holomorphic function by a linear factor at a zero**
  (W578, the second half of the constructive argument principle).

  Setting as in `CxWindNonneg`: `F` has a derivative on a rectangle `rB` containing the disc
  `‖z − z₀‖ ≤ 4L`, and `F(z*) = 0` at a point `z*` of the quarter disc `‖z − z₀‖ ≤ L/4`. The quotient
  `G = F/(z − z*)` is **defined as a Cauchy-type integral** of the rescaled function `Φ(u) = F(z₀ + Lu)`
  on the unit circle: `K(u) = ∫₀¹ Φ(γ) γ' /((γ − u)(γ − u*)) dt` (`Cx.qKq`), with the derivative integral
  `K'(u) = ∫₀¹ Φ(γ) γ' /((γ − u)²(γ − u*)) dt` (`Cx.qKq'`); no second derivative of `F` is needed.
  * `(u − u*) K(u) = ∮ Φ/(γ − u) − ∮ Φ/(γ − u*)` (`Cx.qK_split`), so by the Cauchy integral formula
    `(u − u*) K(u) = 2πi (Φ(u) − Φ(u*))`;
  * `K(u+h) − K(u) − K'(u) h = h² ∫ Φ γ' /((γ−u)²(γ−u*)(γ−u−h))` (`Cx.qK_der`), and `K`, `K'` are
    Lipschitz (`Cx.qK_lip`, `Cx.qKq'_lip`) and bounded, with explicit constants;
  * back in the original variable, `G(z) = (1/2πi)(1/L) K(u(z))`, `u(z) = (z − z₀)/L` clamped to the
    quarter square (`Cx.csq`, so that `G` is a total function): **`G` is `HoloR` on every rectangle inside
    the quarter disc** (`Cx.Gq_holo`), **`F(z) = (z − z*) G(z)`** there (`Cx.Gq_eq`),
    **`F'(z) = G(z) + (z − z*) G'(z)`** (`Cx.Gq_eq'`, by the product rule `Cx.derivD_linmul` and
    **uniqueness of derivatives on a rectangle**, `Cx.deriv_unique_rect`), and `|G| ≥ 1/((4M)(c+1))` on the
    boundary where `|F| ≥ 1/(c+1)` (`Cx.Gq_low`).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindNonneg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## Algebra -/

theorem qd_split_alg (P A D As g u s : Cx) :
    Eqv ((u + -s) * (((P * A) * D) * As)) (((P * A) * D) * ((g + -s) * As) + -(((P * As) * D) * ((g + -u) * A))) :=
  ⟨RE.eqv [(P).re, (P).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (g).re, (g).im, (u).re, (u).im, (s).re, (s).im]
      (e1 := (.add (.mul (.add (.var 10) (.neg (.var 12))) (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 7))))) (.neg (.mul (.add (.var 11) (.neg (.var 13))) (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 6)))))))
      (e2 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.var 8) (.neg (.var 12))) (.var 6)) (.neg (.mul (.add (.var 9) (.neg (.var 13))) (.var 7))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.var 8) (.neg (.var 12))) (.var 7)) (.mul (.add (.var 9) (.neg (.var 13))) (.var 6)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 5)))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 2)) (.neg (.mul (.add (.var 9) (.neg (.var 11))) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 4))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 3)) (.mul (.add (.var 9) (.neg (.var 11))) (.var 2))))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (g).re, (g).im, (u).re, (u).im, (s).re, (s).im]
      (e1 := (.add (.mul (.add (.var 10) (.neg (.var 12))) (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 6)))) (.mul (.add (.var 11) (.neg (.var 13))) (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 7)))))))
      (e2 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.var 8) (.neg (.var 12))) (.var 7)) (.mul (.add (.var 9) (.neg (.var 13))) (.var 6)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.var 8) (.neg (.var 12))) (.var 6)) (.neg (.mul (.add (.var 9) (.neg (.var 13))) (.var 7)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 5)))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 3)) (.mul (.add (.var 9) (.neg (.var 11))) (.var 2)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 4))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 2)) (.neg (.mul (.add (.var 9) (.neg (.var 11))) (.var 3))))))))) fun v => by qringc⟩

theorem invd_alg (Bh A a b : Cx) :
    Eqv (Bh * (a * A) + -((b * Bh) * A)) (((a + -b) * A) * Bh) :=
  ⟨RE.eqv [(Bh).re, (Bh).im, (A).re, (A).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))) (.neg (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))) (.var 2)) (.neg (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.var 3)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 2)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 3)))) (.var 0)) (.neg (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 3)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 2))) (.var 1))))) fun v => by qringc,
    RE.eqv [(Bh).re, (Bh).im, (A).re, (A).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.neg (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))) (.var 3)) (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.var 2))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 2)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 3)))) (.var 1)) (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 3)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 2))) (.var 0)))) fun v => by qringc⟩

theorem gsubw_alg (g u h : Cx) :
    Eqv ((g + -u) + -(g + -(u + h))) h :=
  ⟨RE.eqv [(g).re, (g).im, (u).re, (u).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))))
      (e2 := (.var 4)) fun v => by qringc,
    RE.eqv [(g).re, (g).im, (u).re, (u).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))))
      (e2 := (.var 5)) fun v => by qringc⟩

theorem gsub2_alg (g u s : Cx) :
    Eqv ((g + -u) + -(g + -s)) (s + -u) :=
  ⟨RE.eqv [(g).re, (g).im, (u).re, (u).im, (s).re, (s).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 4))))))
      (e2 := (.add (.var 4) (.neg (.var 2)))) fun v => by qringc,
    RE.eqv [(g).re, (g).im, (u).re, (u).im, (s).re, (s).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 5))))))
      (e2 := (.add (.var 5) (.neg (.var 3)))) fun v => by qringc⟩

theorem qd1_alg (P Bh A D As h : Cx) :
    Eqv (((P * Bh) * D) * As + -(((P * A) * D) * As) + -(((((P * A) * D) * As) * A) * h)) (((P * (Bh + -A)) * D) * As + -(((((P * A) * D) * As) * A) * h)) :=
  ⟨RE.eqv [(P).re, (P).im, (Bh).re, (Bh).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 9)))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 11)))))))
      (e2 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 6))) (.var 9)))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 11))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Bh).re, (Bh).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 8))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 10))))))
      (e2 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 6))) (.var 8))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 10)))))) fun v => by qringc⟩

theorem qd2_alg (P Bh A D As h : Cx) :
    Eqv (((P * ((h * A) * Bh)) * D) * As + -(((((P * A) * D) * As) * A) * h)) (((((P * A) * D) * As) * h) * (Bh + -A)) :=
  ⟨RE.eqv [(P).re, (P).im, (Bh).re, (Bh).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (h).re, (h).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 6))) (.var 9)))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 11)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 11)))) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 10))) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Bh).re, (Bh).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (h).re, (h).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 6))) (.var 8))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 10))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 11)))) (.add (.var 3) (.neg (.var 5)))) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 10))) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem qd3_alg (P Bh A D As h : Cx) :
    Eqv (((((P * A) * D) * As) * h) * ((h * A) * Bh)) ((h * h) * (((((P * A) * D) * As) * A) * Bh)) :=
  ⟨RE.eqv [(P).re, (P).im, (Bh).re, (Bh).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (h).re, (h).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 11)))) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 10))) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))))
      (e2 := (.add (.mul (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 3))))) (.neg (.mul (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 3)) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 2))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Bh).re, (Bh).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (h).re, (h).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 11)))) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 10))) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))))
      (e2 := (.add (.mul (.add (.mul (.var 10) (.var 10)) (.neg (.mul (.var 11) (.var 11)))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 3)) (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 2)))) (.mul (.add (.mul (.var 10) (.var 11)) (.mul (.var 11) (.var 10))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))) (.var 3))))))) fun v => by qringc⟩

theorem ql1_alg (P Ap A D As : Cx) :
    Eqv (((P * Ap) * D) * As + -(((P * A) * D) * As)) (((P * (Ap + -A)) * D) * As) :=
  ⟨RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 9)))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 6))) (.var 9))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 8))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.var 6))) (.var 8)))) fun v => by qringc⟩

theorem ql2_alg (P Ap A D As d : Cx) :
    Eqv (((P * ((d * A) * Ap)) * D) * As) (d * ((((P * A) * Ap) * D) * As)) :=
  ⟨RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (d).re, (d).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 6))) (.var 9)))))
      (e2 := (.add (.mul (.var 10) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 6))) (.var 9))))) (.neg (.mul (.var 11) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 6))) (.var 8))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (d).re, (d).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2)))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))))) (.var 6))) (.var 8))))
      (e2 := (.add (.mul (.var 10) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 6))) (.var 8)))) (.mul (.var 11) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2))) (.var 6))) (.var 9))))))) fun v => by qringc⟩

theorem qm1_alg (P Ap A D As : Cx) :
    Eqv ((((P * Ap) * D) * As) * Ap + -(((((P * A) * D) * As) * A))) (((P * D) * As) * ((Ap + -A) * (Ap + A))) :=
  ⟨RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 9)))) (.var 2)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 8))) (.var 3)))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 4)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.var 4))) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.add (.var 3) (.var 5)))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.var 5))) (.mul (.add (.var 3) (.neg (.var 5))) (.add (.var 2) (.var 4)))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 9)))) (.var 3)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.var 8))) (.var 2))) (.neg (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 9)))) (.var 5)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 8))) (.var 4))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.var 5))) (.mul (.add (.var 3) (.neg (.var 5))) (.add (.var 2) (.var 4))))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.var 4))) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.add (.var 3) (.var 5)))))))) fun v => by qringc⟩

theorem qm2_alg (P Ap A D As d : Cx) :
    Eqv (((P * D) * As) * (((d * A) * Ap) * (Ap + A))) (d * ((((P * D) * As) * (A * Ap)) * (Ap + A))) :=
  ⟨RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (d).re, (d).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))) (.add (.var 2) (.var 4))) (.neg (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2))) (.add (.var 3) (.var 5)))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))) (.add (.var 3) (.var 5))) (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2))) (.add (.var 2) (.var 4))))))))
      (e2 := (.add (.mul (.var 10) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))) (.add (.var 2) (.var 4))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.add (.var 3) (.var 5)))))) (.neg (.mul (.var 11) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))) (.add (.var 3) (.var 5))) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.add (.var 2) (.var 4)))))))) fun v => by qringc,
    RE.eqv [(P).re, (P).im, (Ap).re, (Ap).im, (A).re, (A).im, (D).re, (D).im, (As).re, (As).im, (d).re, (d).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))) (.add (.var 3) (.var 5))) (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2))) (.add (.var 2) (.var 4))))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 3)))) (.add (.var 2) (.var 4))) (.neg (.mul (.add (.mul (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.var 2))) (.add (.var 3) (.var 5))))))))
      (e2 := (.add (.mul (.var 10) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))) (.add (.var 3) (.var 5))) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.add (.var 2) (.var 4))))) (.mul (.var 11) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))) (.add (.var 2) (.var 4))) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.add (.var 3) (.var 5)))))))) fun v => by qringc⟩

theorem dhw_alg (u s z0 : Cx) :
    Eqv (u + -s) ((u + -z0) + -(s + -z0)) :=
  ⟨RE.eqv [(u).re, (u).im, (s).re, (s).im, (z0).re, (z0).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc,
    RE.eqv [(u).re, (u).im, (s).re, (s).im, (z0).re, (z0).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5)))))) fun v => by qringc⟩

theorem uh_alg (u h : Cx) :
    Eqv ((u + h) + -u) h :=
  ⟨RE.eqv [(u).re, (u).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2)) fun v => by qringc,
    RE.eqv [(u).re, (u).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3)) fun v => by qringc⟩

theorem one_mq : Q.Eqv 1 (mq 1) := by unfold Q.Eqv mq ofInt; decide

theorem invSucc_double_mq (m : Nat) : Q.Le (invSucc (2 * m + 1) + invSucc (2 * m + 1)) (mq 1) :=
  Q.le_trans (Q.le_of_eqv (invSucc_double m)) (Q.le_trans (invSucc_le_one m) (Q.le_of_eqv one_mq))

theorem mq_addQ (a b : Nat) : Q.Eqv (mq a + mq b) (mq (a + b)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem nmul_mq {u v : Cx} {a b : Nat} (hu : R.Le (norm u) (R.ofQ (mq a))) (hv : R.Le (norm v) (R.ofQ (mq b))) :
    R.Le (norm (u * v)) (R.ofQ (mq (a * b))) :=
  R.le_trans (norm_mul_le_of hu) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hv) (R.le_of_eqv (mq_mul a b)))

theorem nadd_mq {u v : Cx} {a b : Nat} (hu : R.Le (norm u) (R.ofQ (mq a))) (hv : R.Le (norm v) (R.ofQ (mq b))) :
    R.Le (norm (u + v)) (R.ofQ (mq (a + b))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hu hv) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (mq_addQ a b)))))

/-! ## The circle integrals -/

/-- The circle `γ(t) = z₀ + ρ e(t)`, its derivative, and the bound `2(2m+2)` for `1/(γ − u)`. -/
abbrev γp (z0 : Cx) (m : Nat) (t : R) : Cx := cpath z0 (R.ofQ (rho m)) t
abbrev dp (m : Nat) (t : R) : Cx := dpath (R.ofQ (rho m)) t
abbrev cvB (m : Nat) : Nat := 2 * (2 * m + 1 + 1)

/-- The half disc `‖u − z₀‖ ≤ ρ/2` and the quarter disc `‖u − z₀‖ ≤ ρ/4`. -/
abbrev DH (z0 : Cx) (m : Nat) (u : Cx) : Prop := R.Le (norm (u + -z0)) (R.ofQ (invSucc (2 * m + 1)))
abbrev DQ (z0 : Cx) (m : Nat) (u : Cx) : Prop := R.Le (norm (u + -z0)) (R.ofQ (invSucc (4 * m + 3)))

theorem DH_diff {z0 : Cx} {m : Nat} {u s : Cx} (hu : DH z0 m u) (hs : DH z0 m s) :
    R.Le (norm (u + -s)) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (norm_respects (dhw_alg u s z0))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hu (R.le_of_eqv_of_le (norm_neg _) hs)) (R.le_of_eqv_of_le R.ofQ_add
      (R.ofQ_le (invSucc_double_mq m)))))

theorem civ_resp {z0 : Cx} {m : Nat} {u u' : Cx} (e : Eqv u u') (hu : DH z0 m u) (hu' : DH z0 m u') (t : R) :
    Eqv (civ z0 m u hu t) (civ z0 m u' hu' t) :=
  inv_resp (add_respects (eqv_refl _) (neg_respects e)) _ _

/-- `(γ − u) · (1/(γ − u)) = 1`. -/
theorem civ_mul {z0 : Cx} {m : Nat} {u : Cx} (hu : DH z0 m u) (t : R) :
    Eqv ((γp z0 m t + -u) * civ z0 m u hu t) (ofR (R.ofQ 1)) :=
  mul_inv (γp z0 m t + -u) ⟨2 * m + 1, circ_apart hu t⟩

def uc_civ (z0 : Cx) (m : Nat) {u : Cx} (hu : DH z0 m u) : {ω : Nat → Nat // UC01 (civ z0 m u hu) ω} :=
  ⟨_, uc_inv (lip_W z0 u m) (circ_apart hu)⟩

/-- **`1/(γ−u') − 1/(γ−u) = ((u' − u)/(γ−u)) /(γ−u')`.** -/
theorem civ_diff {z0 : Cx} {m : Nat} {u u' : Cx} (hu : DH z0 m u) (hu' : DH z0 m u') (t : R) :
    Eqv (civ z0 m u' hu' t + -civ z0 m u hu t) (((u' + -u) * civ z0 m u hu t) * civ z0 m u' hu' t) :=
  eqv_trans (eqv_symm (add_respects (eqv_trans (mul_respects (eqv_refl _) (civ_mul hu t)) (mul_one_eqv' _))
    (neg_respects (eqv_trans (mul_respects (civ_mul hu' t) (eqv_refl _)) (one_mul_eqv' _)))))
    (eqv_trans (invd_alg _ _ _ _) (mul_respects (mul_respects (gsub2_alg _ u u') (eqv_refl _)) (eqv_refl _)))

section Quot
variable {m : Nat} {z0 : Cx} {Φ : Cx → Cx} {ωΦ : Nat → Nat} {BΦ : Nat}
  (hΦ : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωΦ k))) →
      R.Le (norm (Φ z + -Φ w)) (R.ofQ (invSucc k)))
  (hB : ∀ w, DS z0 m w → R.Le (norm (Φ w)) (R.ofQ (mq BΦ)))

/-- The Cauchy integrand `Φ(γ)/(γ − u) · γ'`, the quotient integrand with the extra `1/(γ − s)`, and
  the derivative integrand with a second `1/(γ − u)`. -/
abbrev I0 (Φ : Cx → Cx) (z0 : Cx) (m : Nat) {u : Cx} (hu : DH z0 m u) (t : R) : Cx :=
  (Φ (γp z0 m t) * civ z0 m u hu t) * dp m t
abbrev IQ (Φ : Cx → Cx) (z0 : Cx) (m : Nat) {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) (t : R) : Cx :=
  I0 Φ z0 m hu t * civ z0 m s hs t
abbrev ID (Φ : Cx → Cx) (z0 : Cx) (m : Nat) {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) (t : R) : Cx :=
  IQ Φ z0 m hu hs t * civ z0 m u hu t

/-- The bounds `B·2(2m+2)·16`, times `2(2m+2)` for each further kernel. -/
abbrev Bq0 (BΦ m : Nat) : Nat := BΦ * cvB m * (16 * 1)
abbrev BqQ (BΦ m : Nat) : Nat := Bq0 BΦ m * cvB m
abbrev BqD (BΦ m : Nat) : Nat := BqQ BΦ m * cvB m

include hB in
theorem I0_bd {u : Cx} (hu : DH z0 m u) (t : R) : R.Le (norm (I0 Φ z0 m hu t)) (R.ofQ (mq (Bq0 BΦ m))) :=
  nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (norm_dpath_le (abs_rho_le m) t)

include hB in
theorem IQ_bd {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) (t : R) :
    R.Le (norm (IQ Φ z0 m hu hs t)) (R.ofQ (mq (BqQ BΦ m))) :=
  nmul_mq (I0_bd hB hu t) (civ_norm hs t)

include hB in
theorem ID_bd {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) (t : R) :
    R.Le (norm (ID Φ z0 m hu hs t)) (R.ofQ (mq (BqD BΦ m))) :=
  nmul_mq (IQ_bd hB hu hs t) (civ_norm hu t)

def uc_I0 {u : Cx} (hu : DH z0 m u) : {ω : Nat → Nat // UC01 (I0 Φ z0 m hu) ω} :=
  ⟨_, uc_mul (uc_mul (uc_comp hΦ (lip_cpath z0 m) (circ_mem z0 m)) (uc_civ z0 m hu).2
    (fun t _ => hB _ (circ_mem z0 m t)) (fun t _ => civ_norm hu t)) (uc_of_lip (lip_dpath m))
    (fun t _ => nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

def uc_IQ {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) : {ω : Nat → Nat // UC01 (IQ Φ z0 m hu hs) ω} :=
  ⟨_, uc_mul (uc_I0 hΦ hB hu).2 (uc_civ z0 m hs).2 (fun t _ => I0_bd hB hu t) (fun t _ => civ_norm hs t)⟩

def uc_ID {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) : {ω : Nat → Nat // UC01 (ID Φ z0 m hu hs) ω} :=
  ⟨_, uc_mul (uc_IQ hΦ hB hu hs).2 (uc_civ z0 m hu).2 (fun t _ => IQ_bd hB hu hs t) (fun t _ => civ_norm hu t)⟩

/-- **The quotient integral** `K(u) = ∫₀¹ Φ(γ) γ' /((γ − u)(γ − s)) dt` and its derivative integral. -/
def qKq {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) : Cx := int01 _ (uc_IQ hΦ hB hu hs).2
def qKq' {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) : Cx := int01 _ (uc_ID hΦ hB hu hs).2

theorem qK_bd {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) :
    R.Le (norm (qKq hΦ hB hu hs)) (R.ofQ (mq (2 * BqQ BΦ m))) :=
  int01_bound _ (fun t _ => IQ_bd hB hu hs t)

theorem qKq'_bd {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) :
    R.Le (norm (qKq' hΦ hB hu hs)) (R.ofQ (mq (2 * BqD BΦ m))) :=
  int01_bound _ (fun t _ => ID_bd hB hu hs t)

theorem qK_resp {u u' : Cx} (e : Eqv u u') (hu : DH z0 m u) (hu' : DH z0 m u') {s : Cx} (hs : DH z0 m s) :
    Eqv (qKq hΦ hB hu hs) (qKq hΦ hB hu' hs) :=
  int01_congr _ _ fun t => mul_respects (mul_respects (mul_respects (eqv_refl _) (civ_resp e hu hu' t)) (eqv_refl _))
    (eqv_refl _)

theorem qKq'_resp {u u' : Cx} (e : Eqv u u') (hu : DH z0 m u) (hu' : DH z0 m u') {s : Cx} (hs : DH z0 m s) :
    Eqv (qKq' hΦ hB hu hs) (qKq' hΦ hB hu' hs) :=
  int01_congr _ _ fun t => mul_respects (mul_respects (mul_respects (mul_respects (eqv_refl _) (civ_resp e hu hu' t))
    (eqv_refl _)) (eqv_refl _)) (civ_resp e hu hu' t)

/-- **`(u − s) K(u) = ∮ Φ/(γ−u) − ∮ Φ/(γ−s)`.** -/
theorem qK_split {u : Cx} (hu : DH z0 m u) {s : Cx} (hs : DH z0 m s) :
    Eqv ((u + -s) * qKq hΦ hB hu hs) (int01 _ (uc_I0 hΦ hB hu).2 + -int01 _ (uc_I0 hΦ hB hs).2) := by
  have u1 := uc_mul (uc_const (u + -s)) (uc_IQ hΦ hB hu hs).2 (fun _ _ => DH_diff hu hs) (fun t _ => IQ_bd hB hu hs t)
  have u2 := uc_add (uc_I0 hΦ hB hu).2 (uc_neg (uc_I0 hΦ hB hs).2)
  refine eqv_trans (eqv_symm (int01_cmul _ _ u1)) (eqv_trans (int01_congr u1 u2 fun t => ?_)
    (eqv_trans (int01_add (uc_I0 hΦ hB hu).2 (uc_neg (uc_I0 hΦ hB hs).2) u2)
      (add_respects (eqv_refl _) (int01_neg (uc_I0 hΦ hB hs).2 (uc_neg (uc_I0 hΦ hB hs).2)))))
  exact eqv_trans (qd_split_alg _ _ _ _ (γp z0 m t) u s) (add_respects
    (eqv_trans (mul_respects (eqv_refl _) (civ_mul hs t)) (mul_one_eqv' _))
    (neg_respects (eqv_trans (mul_respects (eqv_refl _) (civ_mul hu t)) (mul_one_eqv' _))))

/-- **`K` is Lipschitz**: `‖K(u') − K(u)‖ ≤ 2 B_D ‖u' − u‖`. -/
theorem qK_lip {u u' : Cx} (hu : DH z0 m u) (hu' : DH z0 m u') {s : Cx} (hs : DH z0 m s) :
    R.Le (norm (qKq hΦ hB hu' hs + -qKq hΦ hB hu hs)) (R.ofQ (mq (2 * BqD BΦ m)) * norm (u' + -u)) := by
  have uS := uc_mul (uc_mul (uc_mul (uc_mul (uc_comp hΦ (lip_cpath z0 m) (circ_mem z0 m)) (uc_civ z0 m hu).2
    (fun t _ => hB _ (circ_mem z0 m t)) (fun t _ => civ_norm hu t)) (uc_civ z0 m hu').2
    (fun t _ => nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (fun t _ => civ_norm hu' t))
    (uc_of_lip (lip_dpath m)) (fun t _ => nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t))
    (fun t _ => norm_dpath_le (abs_rho_le m) t)) (uc_civ z0 m hs).2
    (fun t _ => nmul_mq (nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t))
      (norm_dpath_le (abs_rho_le m) t)) (fun t _ => civ_norm hs t)
  have uC := uc_mul (uc_const (u' + -u)) uS (fun _ _ => DH_diff hu' hu) (fun t _ => nmul_mq (nmul_mq (nmul_mq
    (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t)) (norm_dpath_le (abs_rho_le m) t)) (civ_norm hs t))
  have uA := uc_add (uc_IQ hΦ hB hu' hs).2 (uc_neg (uc_IQ hΦ hB hu hs).2)
  have e : Eqv (qKq hΦ hB hu' hs + -qKq hΦ hB hu hs) ((u' + -u) * int01 _ uS) := by
    refine eqv_trans (eqv_symm (eqv_trans (int01_add (uc_IQ hΦ hB hu' hs).2 (uc_neg (uc_IQ hΦ hB hu hs).2) uA)
      (add_respects (eqv_refl _) (int01_neg (uc_IQ hΦ hB hu hs).2 (uc_neg (uc_IQ hΦ hB hu hs).2)))))
      (eqv_trans (int01_congr uA uC fun t => ?_) (int01_cmul _ _ uC))
    exact eqv_trans (ql1_alg _ _ _ _ _) (eqv_trans (mul_respects (mul_respects (mul_respects (eqv_refl _)
      (civ_diff hu hu' t)) (eqv_refl _)) (eqv_refl _)) (ql2_alg _ _ _ _ _ _))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_of_le_of_eqv (R.mul_le_mul_left' (norm_nonneg _) (int01_bound uS fun t _ => ?_)) (R.mul_comm _ _)
  have h1 := nmul_mq (nmul_mq (nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t))
    (norm_dpath_le (abs_rho_le m) t)) (civ_norm hs t)
  exact R.le_trans h1 (R.ofQ_le (Q.le_of_eqv (by unfold BqD BqQ Bq0 cvB mq ofInt; simp only [Q.Eqv, mul_num, mul_den]; push_cast; iring)))

/-- **`K'` is Lipschitz**: `‖K'(u') − K'(u)‖ ≤ 2·2 B_D (2m+2)·2 ‖u' − u‖`. -/
theorem qKq'_lip {u u' : Cx} (hu : DH z0 m u) (hu' : DH z0 m u') {s : Cx} (hs : DH z0 m s) :
    R.Le (norm (qKq' hΦ hB hu' hs + -qKq' hΦ hB hu hs)) (R.ofQ (mq (2 * (BqD BΦ m * (cvB m + cvB m)))) * norm (u' + -u)) := by
  have uPD := uc_mul (uc_comp hΦ (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_dpath m))
    (fun t _ => hB _ (circ_mem z0 m t)) (fun t _ => norm_dpath_le (abs_rho_le m) t)
  have bPD : ∀ t, R.Le (norm (Φ (γp z0 m t) * dp m t)) (R.ofQ (mq (BΦ * (16 * 1)))) :=
    fun t => nmul_mq (hB _ (circ_mem z0 m t)) (norm_dpath_le (abs_rho_le m) t)
  have uPDs := uc_mul uPD (uc_civ z0 m hs).2 (fun t _ => bPD t) (fun t _ => civ_norm hs t)
  have bPDs : ∀ t, R.Le (norm ((Φ (γp z0 m t) * dp m t) * civ z0 m s hs t)) (R.ofQ (mq (BΦ * (16 * 1) * cvB m))) :=
    fun t => nmul_mq (bPD t) (civ_norm hs t)
  have uAA := uc_mul (uc_civ z0 m hu).2 (uc_civ z0 m hu').2 (fun t _ => civ_norm hu t) (fun t _ => civ_norm hu' t)
  have bAA : ∀ t, R.Le (norm (civ z0 m u hu t * civ z0 m u' hu' t)) (R.ofQ (mq (cvB m * cvB m))) :=
    fun t => nmul_mq (civ_norm hu t) (civ_norm hu' t)
  have uSum := uc_add (uc_civ z0 m hu').2 (uc_civ z0 m hu).2
  have bSum : ∀ t, R.Le (norm (civ z0 m u' hu' t + civ z0 m u hu t)) (R.ofQ (mq (cvB m + cvB m))) :=
    fun t => nadd_mq (civ_norm hu' t) (civ_norm hu t)
  have uS := uc_mul (uc_mul uPDs uAA (fun t _ => bPDs t) (fun t _ => bAA t)) uSum
    (fun t _ => nmul_mq (bPDs t) (bAA t)) (fun t _ => bSum t)
  have bS : ∀ t, R.Le (norm ((((Φ (γp z0 m t) * dp m t) * civ z0 m s hs t) * (civ z0 m u hu t * civ z0 m u' hu' t)) *
      (civ z0 m u' hu' t + civ z0 m u hu t))) (R.ofQ (mq (BΦ * (16 * 1) * cvB m * (cvB m * cvB m) * (cvB m + cvB m)))) :=
    fun t => nmul_mq (nmul_mq (bPDs t) (bAA t)) (bSum t)
  have uC := uc_mul (uc_const (u' + -u)) uS (fun _ _ => DH_diff hu' hu) (fun t _ => bS t)
  have uA := uc_add (uc_ID hΦ hB hu' hs).2 (uc_neg (uc_ID hΦ hB hu hs).2)
  have e : Eqv (qKq' hΦ hB hu' hs + -qKq' hΦ hB hu hs) ((u' + -u) * int01 _ uS) := by
    refine eqv_trans (eqv_symm (eqv_trans (int01_add (uc_ID hΦ hB hu' hs).2 (uc_neg (uc_ID hΦ hB hu hs).2) uA)
      (add_respects (eqv_refl _) (int01_neg (uc_ID hΦ hB hu hs).2 (uc_neg (uc_ID hΦ hB hu hs).2)))))
      (eqv_trans (int01_congr uA uC fun t => ?_) (int01_cmul _ _ uC))
    exact eqv_trans (qm1_alg _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (civ_diff hu hu' t)
      (eqv_refl _))) (qm2_alg _ _ _ _ _ _))
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_of_le_of_eqv (R.mul_le_mul_left' (norm_nonneg _) (int01_bound uS fun t _ => ?_)) (R.mul_comm _ _)
  exact R.le_trans (bS t) (R.ofQ_le (Q.le_of_eqv (by unfold BqD BqQ Bq0 cvB mq ofInt; simp only [Q.Eqv, mul_num, mul_den, add_num, add_den]; push_cast; iring)))

/-- **`K` has the derivative `K'`** on the quarter disc, with the modulus `k ↦ 2 B_D (2m+2)(k+1)`. -/
theorem qK_der {s : Cx} (hs : DH z0 m s) :
    HasDerivOnD (DQ z0 m) (fun u hu => qKq hΦ hB (hz_half hu) hs) (fun u hu => qKq' hΦ hB (hz_half hu) hs)
      (fun k => 2 * (BqD BΦ m * cvB m) * (k + 1)) := by
  intro k u h hu huh hle
  have hh1 : R.Le (norm h) (R.ofQ (mq 1)) := R.le_trans hle (R.ofQ_le (invSucc_le_one _))
  have hhh : R.Le (norm (h * h)) (R.ofQ (mq 1)) := R.le_trans (nmul_mq hh1 hh1) (R.le_refl _)
  have uR := uc_mul (uc_ID hΦ hB (hz_half hu) hs).2 (uc_civ z0 m (hz_half huh)).2
    (fun t _ => ID_bd hB (hz_half hu) hs t) (fun t _ => civ_norm (hz_half huh) t)
  have bR : ∀ t, R.Le (norm (ID Φ z0 m (hz_half hu) hs t * civ z0 m (u + h) (hz_half huh) t)) (R.ofQ (mq (BqD BΦ m * cvB m))) :=
    fun t => nmul_mq (ID_bd hB (hz_half hu) hs t) (civ_norm (hz_half huh) t)
  have uhR := uc_mul (uc_const (h * h)) uR (fun _ _ => hhh) (fun t _ => bR t)
  have u1 := uc_add (uc_IQ hΦ hB (hz_half huh) hs).2 (uc_neg (uc_IQ hΦ hB (hz_half hu) hs).2)
  have u2 := uc_mul (uc_const h) (uc_ID hΦ hB (hz_half hu) hs).2 (fun _ _ => hh1) (fun t _ => ID_bd hB (hz_half hu) hs t)
  have u3 := uc_add u1 (uc_neg u2)
  have e1 : Eqv (qKq hΦ hB (hz_half huh) hs + -qKq hΦ hB (hz_half hu) hs + -(qKq' hΦ hB (hz_half hu) hs * h))
      (int01 _ u3) := by
    refine eqv_symm (eqv_trans (int01_add u1 (uc_neg u2) u3) (add_respects (eqv_trans
      (int01_add (uc_IQ hΦ hB (hz_half huh) hs).2 (uc_neg (uc_IQ hΦ hB (hz_half hu) hs).2) u1)
      (add_respects (eqv_refl _) (int01_neg (uc_IQ hΦ hB (hz_half hu) hs).2 (uc_neg (uc_IQ hΦ hB (hz_half hu) hs).2))))
      (eqv_trans (int01_neg u2 (uc_neg u2)) (neg_respects
        (eqv_trans (int01_cmul _ (uc_ID hΦ hB (hz_half hu) hs).2 u2) (mul_comm' _ _))))))
  have e2 : Eqv (int01 _ u3) ((h * h) * int01 _ uR) := by
    refine eqv_trans (int01_congr u3 uhR fun t => ?_) (int01_cmul _ _ uhR)
    have hd : Eqv (civ z0 m (u + h) (hz_half huh) t + -civ z0 m u (hz_half hu) t)
        ((h * civ z0 m u (hz_half hu) t) * civ z0 m (u + h) (hz_half huh) t) :=
      eqv_trans (civ_diff (hz_half hu) (hz_half huh) t) (mul_respects (mul_respects (uh_alg u h) (eqv_refl _)) (eqv_refl _))
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_comm' _ _))) ?_
    refine eqv_trans (qd1_alg _ _ _ _ _ _) ?_
    refine eqv_trans (add_respects (mul_respects (mul_respects (mul_respects (eqv_refl _) hd) (eqv_refl _)) (eqv_refl _))
      (eqv_refl _)) ?_
    refine eqv_trans (qd2_alg _ _ _ _ _ _) ?_
    exact eqv_trans (mul_respects (eqv_refl _) hd) (qd3_alg _ _ _ _ _ _)
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans e1 e2))) ?_
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_mul_le h h) (int01_bound uR fun t _ => bR t)
    (R.mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) ?_)
  refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (R.mul_assoc _ _ _)) (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_of_eqv_of_le (R.mul_comm _ _) (small_mul hle)))) (R.mul_comm _ _)

end Quot

theorem lm_alg (z h zs G1 G0 Gp : Cx) :
    Eqv (((z + h) + -zs) * G1 + -((z + -zs) * G0) + -((ofR (R.ofQ 1) * G0 + (z + -zs) * Gp) * h)) ((z + -zs) * (G1 + -G0 + -(Gp * h)) + h * (G1 + -G0)) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im, (zs).re, (zs).im, (G1).re, (G1).im, (G0).re, (G0).im, (Gp).re, (Gp).im]
      (e1 := (.add (.add (.add (.mul (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.var 7)))) (.neg (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 8)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 9)))))) (.neg (.add (.mul (.add (.add (.mul (.const 1) (.var 8)) (.neg (.mul (.const 0) (.var 9)))) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 10)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 11))))) (.var 2)) (.neg (.mul (.add (.add (.mul (.const 1) (.var 9)) (.mul (.const 0) (.var 8))) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 11)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 10)))) (.var 3)))))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var 10) (.var 2)) (.neg (.mul (.var 11) (.var 3))))))) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.add (.add (.var 7) (.neg (.var 9))) (.neg (.add (.mul (.var 10) (.var 3)) (.mul (.var 11) (.var 2)))))))) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 9)))))))) fun v => by qringc,
    RE.eqv [(z).re, (z).im, (h).re, (h).im, (zs).re, (zs).im, (G1).re, (G1).im, (G0).re, (G0).im, (Gp).re, (Gp).im]
      (e1 := (.add (.add (.add (.mul (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.var 7)) (.mul (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.var 6))) (.neg (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 9)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 8))))) (.neg (.add (.mul (.add (.add (.mul (.const 1) (.var 8)) (.neg (.mul (.const 0) (.var 9)))) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 10)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 11))))) (.var 3)) (.mul (.add (.add (.mul (.const 1) (.var 9)) (.mul (.const 0) (.var 8))) (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 11)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 10)))) (.var 2))))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.add (.add (.var 7) (.neg (.var 9))) (.neg (.add (.mul (.var 10) (.var 3)) (.mul (.var 11) (.var 2)))))) (.mul (.add (.var 1) (.neg (.var 5))) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var 10) (.var 2)) (.neg (.mul (.var 11) (.var 3)))))))) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 8))))))) fun v => by qringc⟩

theorem dq_alg (A1 A0 F1 F2 h : Cx) :
    Eqv ((A1 + -A0 + -(F2 * h)) + -(A1 + -A0 + -(F1 * h))) ((F1 + -F2) * h) :=
  ⟨RE.eqv [(A1).re, (A1).im, (A0).re, (A0).im, (F1).re, (F1).im, (F2).re, (F2).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.neg (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))))))))
      (e2 := (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 9))))) fun v => by qringc,
    RE.eqv [(A1).re, (A1).im, (A0).re, (A0).im, (F1).re, (F1).im, (F2).re, (F2).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.neg (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))))))))
      (e2 := (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 8)))) fun v => by qringc⟩

theorem dh12_alg (s : R) (c1 c2 z : Cx) :
    Eqv (ofR s * (c1 + -z) + -(ofR s * (c2 + -z))) (ofR s * (c1 + -c2)) :=
  ⟨RE.eqv [s, (c1).re, (c1).im, (c2).re, (c2).im, (z).re, (z).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 5)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 6)))))) (.neg (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.neg (.mul (.const 0) (.add (.var 4) (.neg (.var 6)))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 4))))))) fun v => by qringc,
    RE.eqv [s, (c1).re, (c1).im, (c2).re, (c2).im, (z).re, (z).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 6)))) (.mul (.const 0) (.add (.var 1) (.neg (.var 5))))) (.neg (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.mul (.const 0) (.add (.var 3) (.neg (.var 5))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.mul (.const 0) (.add (.var 1) (.neg (.var 3)))))) fun v => by qringc⟩

theorem gqw_alg (ic Li K1 K0 Kp h : Cx) :
    Eqv (ic * (Li * K1) + -(ic * (Li * K0)) + -((ic * (Li * (Li * Kp))) * h)) ((ic * Li) * (K1 + -K0 + -(Kp * (Li * h)))) :=
  ⟨RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K1).re, (K1).im, (K0).re, (K0).im, (Kp).re, (Kp).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))) (.var 10)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))))) (.var 11)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))))))))) fun v => by qringc,
    RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K1).re, (K1).im, (K0).re, (K0).im, (Kp).re, (Kp).im, (h).re, (h).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))) (.var 11)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))))) (.var 10))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10))))))))))) fun v => by qringc⟩

theorem gl_alg (ic Li K1 K0 : Cx) :
    Eqv (ic * (Li * K1) + -(ic * (Li * K0))) ((ic * Li) * (K1 + -K0)) :=
  ⟨RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K1).re, (K1).im, (K0).re, (K0).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.var 5) (.neg (.var 7))))))) fun v => by qringc,
    RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K1).re, (K1).im, (K0).re, (K0).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.var 5) (.neg (.var 7)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.var 4) (.neg (.var 6)))))) fun v => by qringc⟩

theorem gl2_alg (ic Li K1 K0 : Cx) :
    Eqv (ic * (Li * (Li * K1)) + -(ic * (Li * (Li * K0)))) ((ic * (Li * Li)) * (K1 + -K0)) :=
  ⟨RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K1).re, (K1).im, (K0).re, (K0).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.add (.var 5) (.neg (.var 7))))))) fun v => by qringc,
    RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K1).re, (K1).im, (K0).re, (K0).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.add (.var 5) (.neg (.var 7)))) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.add (.var 4) (.neg (.var 6)))))) fun v => by qringc⟩

theorem gew_alg (z zs ic Li K z0 : Cx) :
    Eqv ((z + -zs) * (ic * (Li * K))) (ic * ((Li * (z + -z0) + -(Li * (zs + -z0))) * K)) :=
  ⟨RE.eqv [(z).re, (z).im, (zs).re, (zs).im, (ic).re, (ic).im, (Li).re, (Li).im, (K).re, (K).im, (z0).re, (z0).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))))
      (e2 := (.add (.mul (.var 4) (.add (.mul (.add (.add (.mul (.var 6) (.add (.var 0) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 1) (.neg (.var 11)))))) (.neg (.add (.mul (.var 6) (.add (.var 2) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 3) (.neg (.var 11)))))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.var 6) (.add (.var 1) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 0) (.neg (.var 10))))) (.neg (.add (.mul (.var 6) (.add (.var 3) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 2) (.neg (.var 10))))))) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.add (.add (.mul (.var 6) (.add (.var 0) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 1) (.neg (.var 11)))))) (.neg (.add (.mul (.var 6) (.add (.var 2) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 3) (.neg (.var 11)))))))) (.var 9)) (.mul (.add (.add (.mul (.var 6) (.add (.var 1) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 0) (.neg (.var 10))))) (.neg (.add (.mul (.var 6) (.add (.var 3) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 2) (.neg (.var 10))))))) (.var 8))))))) fun v => by qringc,
    RE.eqv [(z).re, (z).im, (zs).re, (zs).im, (ic).re, (ic).im, (Li).re, (Li).im, (K).re, (K).im, (z0).re, (z0).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))))
      (e2 := (.add (.mul (.var 4) (.add (.mul (.add (.add (.mul (.var 6) (.add (.var 0) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 1) (.neg (.var 11)))))) (.neg (.add (.mul (.var 6) (.add (.var 2) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 3) (.neg (.var 11)))))))) (.var 9)) (.mul (.add (.add (.mul (.var 6) (.add (.var 1) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 0) (.neg (.var 10))))) (.neg (.add (.mul (.var 6) (.add (.var 3) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 2) (.neg (.var 10))))))) (.var 8)))) (.mul (.var 5) (.add (.mul (.add (.add (.mul (.var 6) (.add (.var 0) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 1) (.neg (.var 11)))))) (.neg (.add (.mul (.var 6) (.add (.var 2) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 3) (.neg (.var 11)))))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.var 6) (.add (.var 1) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 0) (.neg (.var 10))))) (.neg (.add (.mul (.var 6) (.add (.var 3) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 2) (.neg (.var 10))))))) (.var 9))))))) fun v => by qringc⟩

theorem um_alg (Li z h z0 : Cx) :
    Eqv (Li * ((z + h) + -z0)) (Li * (z + -z0) + Li * h) :=
  ⟨RE.eqv [(Li).re, (Li).im, (z).re, (z).im, (h).re, (h).im, (z0).re, (z0).im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.var 2) (.var 4)) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.add (.var 3) (.var 5)) (.neg (.var 7)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 7)))))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) fun v => by qringc,
    RE.eqv [(Li).re, (Li).im, (z).re, (z).im, (h).re, (h).im, (z0).re, (z0).im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.var 3) (.var 5)) (.neg (.var 7)))) (.mul (.var 1) (.add (.add (.var 2) (.var 4)) (.neg (.var 6))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 6))))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) fun v => by qringc⟩

theorem umsub_alg (Li z w z0 : Cx) :
    Eqv (Li * (z + -z0) + -(Li * (w + -z0))) (Li * (z + -w)) :=
  ⟨RE.eqv [(Li).re, (Li).im, (z).re, (z).im, (w).re, (w).im, (z0).re, (z0).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 7)))))) (.neg (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var 5) (.neg (.var 7)))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
    RE.eqv [(Li).re, (Li).im, (z).re, (z).im, (w).re, (w).im, (z0).re, (z0).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 6))))) (.neg (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 4) (.neg (.var 6))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem icc_alg (ic C F : Cx) :
    Eqv (ic * (C * F)) ((C * ic) * F) :=
  ⟨RE.eqv [(ic).re, (ic).im, (C).re, (C).im, (F).re, (F).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 5))))) fun v => by qringc,
    RE.eqv [(ic).re, (ic).im, (C).re, (C).im, (F).re, (F).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 4)))) fun v => by qringc⟩

theorem czero_alg (C F : Cx) :
    Eqv (C * F + -(C * ofR (R.ofQ 0))) (C * F) :=
  ⟨RE.eqv [(C).re, (C).im, (F).re, (F).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) fun v => by qringc,
    RE.eqv [(C).re, (C).im, (F).re, (F).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))))
      (e2 := (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) fun v => by qringc⟩

theorem c12_alg (q : R) (c1 : Cx) :
    Eqv (c1 + -(c1 + ofR q)) (-ofR q) :=
  ⟨RE.eqv [q, (c1).re, (c1).im]
      (e1 := (.add (.var 1) (.neg (.add (.var 1) (.var 0)))))
      (e2 := (.neg (.var 0))) fun v => by qringc,
    RE.eqv [q, (c1).re, (c1).im]
      (e1 := (.add (.var 2) (.neg (.add (.var 2) (.const 0)))))
      (e2 := (.neg (.const 0))) fun v => by qringc⟩

theorem sq_alg (s q : R) :
    Eqv (ofR s * -ofR q) (-ofR (s * q)) :=
  ⟨RE.eqv [s, q]
      (e1 := (.add (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.const 0) (.neg (.const 0))))))
      (e2 := (.neg (.mul (.var 0) (.var 1)))) fun v => by qringc,
    RE.eqv [s, q]
      (e1 := (.add (.mul (.var 0) (.neg (.const 0))) (.mul (.const 0) (.neg (.var 1)))))
      (e2 := (.neg (.const 0))) fun v => by qringc⟩


theorem dsubw_alg (D h1 h2 : Cx) :
    Eqv (D * h1 + -(D * h2)) (D * (h1 + -h2)) :=
  ⟨RE.eqv [(D).re, (D).im, (h1).re, (h1).im, (h2).re, (h2).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
    RE.eqv [(D).re, (D).im, (h1).re, (h1).im, (h2).re, (h2).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem dnegw_alg (x : R) (D : Cx) :
    Eqv (D * -ofR x) (-(ofR x * D)) :=
  ⟨RE.eqv [x, (D).re, (D).im]
      (e1 := (.add (.mul (.var 1) (.neg (.var 0))) (.neg (.mul (.var 2) (.neg (.const 0))))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))) fun v => by qringc,
    RE.eqv [x, (D).re, (D).im]
      (e1 := (.add (.mul (.var 1) (.neg (.const 0))) (.mul (.var 2) (.neg (.var 0)))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))))) fun v => by qringc⟩

theorem gqb_alg (ic Li K : Cx) :
    Eqv (ic * (Li * K)) ((ic * Li) * K) :=
  ⟨RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K).re, (K).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))) fun v => by qringc,
    RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K).re, (K).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))) fun v => by qringc⟩

theorem gqb2_alg (ic Li K : Cx) :
    Eqv (ic * (Li * (Li * K))) ((ic * (Li * Li)) * K) :=
  ⟨RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K).re, (K).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.var 5))))) fun v => by qringc,
    RE.eqv [(ic).re, (ic).im, (Li).re, (Li).im, (K).re, (K).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.var 5)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.var 4)))) fun v => by qringc⟩

theorem R.add_mulW (a b c : R) : R.Eqv ((a + b) * c) (a * c + b * c) :=
  RE.eqv [a, b, c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    fun v => by qringc

/-! ## The clamp to the quarter square -/

abbrev q4 : Q := invSucc 3

theorem neg_q4_le : Q.Le (-q4) q4 := by unfold Q.Le q4 invSucc; decide

theorem negneg_q4 : R.Eqv (-R.ofQ (-q4)) (R.ofQ q4) :=
  RE.eqv [] (e1 := .neg (.const (-q4))) (e2 := .const q4) fun v => by simp only [RE.ev]; unfold Q.Eqv q4 invSucc; decide


/-- Componentwise clamp of `v` to `[−1/4, 1/4]²`, which lies in the half disc `‖·‖ ≤ 1/2`. -/
def csq (v : Cx) : Cx := ⟨R.clampQ (-q4) q4 v.re, R.clampQ (-q4) q4 v.im⟩

theorem abs_clampq4 (x : R) : R.Le (R.abs (R.clampQ (-q4) q4 x)) (R.ofQ q4) :=
  R.abs_le_of_both (R.clampQ_hi neg_q4_le x) (R.le_of_le_of_eqv (R.neg_le_neg (R.clampQ_lo (-q4) q4 x)) negneg_q4)

theorem norm_sub_zero (v : Cx) : R.Eqv (norm (v + -ofR (R.ofQ 0))) (norm v) := norm_respects (subzero_alg v)

theorem csq_DH (v : Cx) : DH (ofR (R.ofQ 0)) 0 (csq v) :=
  R.le_of_eqv_of_le (norm_sub_zero _) (R.le_trans (R.add_le_add (abs_clampq4 v.re) (abs_clampq4 v.im))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double 1)))))

theorem csq_eqv {v : Cx} (hv : DQ (ofR (R.ofQ 0)) 0 v) : Eqv (csq v) v :=
  have hr : R.Le (R.abs v.re) (R.ofQ q4) := R.le_trans (abs_re_le v) (R.le_of_eqv_of_le (R.eqv_symm (norm_sub_zero v)) hv)
  have hi : R.Le (R.abs v.im) (R.ofQ q4) := R.le_trans (abs_im_le v) (R.le_of_eqv_of_le (R.eqv_symm (norm_sub_zero v)) hv)
  ⟨R.clampQ_eqv (R.neg_le_of_abs_le hr) (R.le_trans (R.le_abs_self' _) hr),
   R.clampQ_eqv (R.neg_le_of_abs_le hi) (R.le_trans (R.le_abs_self' _) hi)⟩

theorem csq_lip (v v' : Cx) : R.Le (norm (csq v + -csq v')) (norm (v + -v')) :=
  R.add_le_add (R.abs_clampQ_sub _ _ _ _) (R.abs_clampQ_sub _ _ _ _)

theorem csq_resp {v v' : Cx} (e : Eqv v v') : Eqv (csq v) (csq v') :=
  ⟨R.clampQ_respects _ _ e.1, R.clampQ_respects _ _ e.2⟩

/-! ## `1/(2πi)` -/

theorem c2pi_low : R.Le (R.ofQ (invSucc 0)) (norm c2pi) :=
  R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) norm_ofR_one) (RE.eqv [] (e1 := .mul (.const 4) (.const 1)) (e2 := .const 4)
      fun v => by qringc))) (R.le_of_le_of_eqv (norm_c2pi (ofR (R.ofQ 1))) (norm_respects (mul_one_eqv' _))))

/-- `1/(2πi)`, with `‖1/(2πi)‖ ≤ 2`. -/
def ic2pi : Cx := inv c2pi ⟨0, c2pi_low⟩

theorem ic2pi_norm : R.Le (norm ic2pi) (R.ofQ (mq 2)) := norm_inv_le _ _

theorem ic2pi_mul : Eqv (c2pi * ic2pi) (ofR (R.ofQ 1)) := mul_inv _ _

/-! ## The rescaling `u = (z − z₀)/L` -/

/-- `u(z) = (z − z₀)/L`. -/
abbrev um (z0 : Cx) (L' : Nat) (z : Cx) : Cx := LiW L' * (z + -z0)

theorem norm_LiW_mul_le (L' : Nat) (w : Cx) : R.Le (norm (LiW L' * w)) (norm w) :=
  R.le_of_eqv_of_le (norm_LiW L' w) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one L')) (norm_nonneg w))
    (R.le_of_eqv (one_mul_norm w)))

theorem um_lip (z0 : Cx) (L' : Nat) (z w : Cx) : R.Le (norm (um z0 L' z + -um z0 L' w)) (norm (z + -w)) :=
  R.le_of_eqv_of_le (norm_respects (umsub_alg _ z w z0)) (norm_LiW_mul_le L' _)

theorem um_resp (z0 : Cx) (L' : Nat) {z w : Cx} (e : Eqv z w) : Eqv (um z0 L' z) (um z0 L' w) :=
  mul_respects (eqv_refl _) (add_respects e (eqv_refl _))

/-- `‖z − z₀‖ ≤ L/4` puts `u(z)` in the quarter disc. -/
theorem um_DQ {z0 : Cx} {L' : Nat} {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) :
    DQ (ofR (R.ofQ 0)) 0 (um z0 L' z) :=
  R.le_of_eqv_of_le (norm_sub_zero _) (R.le_of_eqv_of_le (norm_LiW L' _)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hz)
      (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_L3 L'))))))

theorem sclF_um {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat) (z : Cx) :
    Eqv (sclF F z0 L' (um z0 L' z)) (F z) :=
  hB.eF (eqv_trans (sclback_alg z0 _ _ z) (eqv_trans (add_respects (eqv_refl _)
    (mul_respects (LcW_LiW L') (eqv_refl _))) (one_sub_alg z0 z)))

/-! ## The quotient `G = F/(z − z*)` -/

section Div
variable {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
  {zs : Cx} (hzq : R.Le (norm (zs + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))

/-- **The quotient** `G(z) = (1/2πi)(1/L) K(u(z))` and its derivative `G'(z) = (1/2πi)(1/L²) K'(u(z))`. -/
def Gq (z : Cx) : Cx :=
  ic2pi * (LiW L' * qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (csq_DH (um z0 L' z)) (hz_half (um_DQ hzq)))
def Gq' (z : Cx) : Cx :=
  ic2pi * (LiW L' * (LiW L' * qKq' (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (csq_DH (um z0 L' z)) (hz_half (um_DQ hzq))))

/-- The constants of `G`: `2 · 2 B_Q`, `2 · 2 B_D`, and the Lipschitz/derivative moduli. -/
abbrev GqB (B : Nat) : Nat := 2 * (2 * BqQ B 0)
abbrev GqB' (B : Nat) : Nat := 2 * (2 * BqD B 0)
abbrev GqL' (B : Nat) : Nat := 2 * (2 * (BqD B 0 * (cvB 0 + cvB 0)))

theorem icLi_norm : R.Le (norm (ic2pi * LiW L')) (R.ofQ (mq 2)) :=
  R.le_trans (nmul_mq ic2pi_norm (R.le_trans (norm_LiW_le L') (R.ofQ_le (Q.le_of_eqv one_mq)))) (R.le_refl _)

theorem icLi2_norm : R.Le (norm (ic2pi * (LiW L' * LiW L'))) (R.ofQ (mq 2)) :=
  R.le_trans (nmul_mq ic2pi_norm (nmul_mq (R.le_trans (norm_LiW_le L') (R.ofQ_le (Q.le_of_eqv one_mq)))
    (R.le_trans (norm_LiW_le L') (R.ofQ_le (Q.le_of_eqv one_mq))))) (R.le_refl _)

theorem two_invSucc (k : Nat) : Q.Eqv (mq 2 * invSucc (2 * k + 1)) (invSucc k) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- `2 · (ε X) ≤ invSucc k · X` for `ε = 1/(2k+2)`, `X ≥ 0`. -/
theorem two_halfW_le {X : R} (hX : R.Le (R.ofQ 0) X) (k : Nat) :
    R.Le (R.ofQ (mq 2) * (R.ofQ (invSucc (2 * k + 1)) * X)) (R.ofQ (invSucc k) * X) :=
  R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_trans (ofQ_mulW _ _)
    (R.ofQ_eqv (two_invSucc k))) (R.eqv_refl _)))

theorem Gq_resp {z w : Cx} (e : Eqv z w) : Eqv (Gq hB z0 L' hsub hzq z) (Gq hB z0 L' hsub hzq w) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qK_resp _ _ (csq_resp (um_resp z0 L' e)) _ _ _))

theorem Gq'_resp {z w : Cx} (e : Eqv z w) : Eqv (Gq' hB z0 L' hsub hzq z) (Gq' hB z0 L' hsub hzq w) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (qKq'_resp _ _ (csq_resp (um_resp z0 L' e)) _ _ _)))

theorem Gq_bd (z : Cx) : R.Le (norm (Gq hB z0 L' hsub hzq z)) (R.ofQ (mq (GqB hB.B))) :=
  R.le_of_eqv_of_le (norm_respects (gqb_alg _ _ _)) (nmul_mq (icLi_norm L') (qK_bd _ _ _ _))

theorem Gq'_bd (z : Cx) : R.Le (norm (Gq' hB z0 L' hsub hzq z)) (R.ofQ (mq (GqB' hB.B))) :=
  R.le_of_eqv_of_le (norm_respects (gqb2_alg _ _ _)) (nmul_mq (icLi2_norm L') (qKq'_bd _ _ _ _))

theorem Gq_lip (z w : Cx) :
    R.Le (norm (Gq hB z0 L' hsub hzq z + -Gq hB z0 L' hsub hzq w)) (R.ofQ (mq (GqB' hB.B)) * norm (z + -w)) :=
  R.le_of_eqv_of_le (norm_respects (gl_alg _ _ _ _)) (R.le_trans (norm_mul_le_of (icLi_norm L'))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (qK_lip _ _ _ _ _) (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.le_trans (csq_lip _ _) (um_lip z0 L' z w))))) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
        (R.mul_respects (mq_mul _ _) (R.eqv_refl _))))))

theorem Gq'_lip (z w : Cx) :
    R.Le (norm (Gq' hB z0 L' hsub hzq z + -Gq' hB z0 L' hsub hzq w)) (R.ofQ (mq (GqL' hB.B)) * norm (z + -w)) :=
  R.le_of_eqv_of_le (norm_respects (gl2_alg _ _ _ _)) (R.le_trans (norm_mul_le_of (icLi2_norm L'))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (qKq'_lip _ _ _ _ _) (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.le_trans (csq_lip _ _) (um_lip z0 L' z w))))) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
        (R.mul_respects (mq_mul _ _) (R.eqv_refl _))))))

/-- **`G` has the derivative `G'`** on any rectangle inside the disc `‖z − z₀‖ ≤ L/4`. -/
theorem Gq_der {r : Rct} (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) :
    HasDerivOnD r.In (fun z _ => Gq hB z0 L' hsub hzq z) (fun z _ => Gq' hB z0 L' hsub hzq z)
      (fun k => 2 * (BqD hB.B 0 * cvB 0) * (2 * k + 1 + 1)) := by
  intro k z h hz hzh hle
  have hu4 := um_DQ (hin z hz)
  have huh4 := um_DQ (hin _ hzh)
  have euh : Eqv (um z0 L' (z + h)) (um z0 L' z + LiW L' * h) := um_alg _ z h z0
  have huLh : DQ (ofR (R.ofQ 0)) 0 (um z0 L' z + LiW L' * h) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm euh) (eqv_refl _))) huh4
  have hle' : R.Le (norm (LiW L' * h)) (R.ofQ (invSucc (2 * (BqD hB.B 0 * cvB 0) * (2 * k + 1 + 1)))) :=
    R.le_trans (norm_LiW_mul_le L' h) hle
  have d := qK_der (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half (um_DQ hzq)) (2 * k + 1) _ _ hu4 huLh hle'
  have e1 : Eqv (Gq hB z0 L' hsub hzq (z + h) + -Gq hB z0 L' hsub hzq z + -(Gq' hB z0 L' hsub hzq z * h))
      ((ic2pi * LiW L') * (qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half huLh) (hz_half (um_DQ hzq)) + -qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq))
        + -(qKq' (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq)) * (LiW L' * h)))) := by
    refine eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (qK_resp _ _ (eqv_trans (csq_eqv huh4) euh) _ _ _))) (neg_respects (mul_respects (eqv_refl _)
        (mul_respects (eqv_refl _) (qK_resp _ _ (csq_eqv hu4) _ _ _))))) (neg_respects (mul_respects
          (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
            (qKq'_resp _ _ (csq_eqv hu4) _ _ _)))) (eqv_refl _)))) (gqw_alg _ _ _ _ _ _)
  refine R.le_trans (R.le_of_eqv (norm_respects e1)) (R.le_trans (norm_mul_le_of (icLi_norm L')) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans d (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (norm_LiW_mul_le L' h)))) (two_halfW_le (norm_nonneg h) k)

/-- **`G` as `HoloR`** on any rectangle inside the disc `‖z − z₀‖ ≤ L/4`. -/
def Gq_holo {r : Rct} (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) :
    HoloR r (Gq hB z0 L' hsub hzq) (Gq' hB z0 L' hsub hzq) :=
  ⟨_, fun k => GqB' hB.B * (k + 1), fun k => GqL' hB.B * (k + 1), GqB hB.B, GqB' hB.B, Gq_der hB z0 L' hsub hzq hin,
    fun k z w _ _ hle => R.le_trans (Gq_lip hB z0 L' hsub hzq z w) (small_mul hle),
    fun k z w _ _ hle => R.le_trans (Gq'_lip hB z0 L' hsub hzq z w) (small_mul hle),
    fun z _ => Gq_bd hB z0 L' hsub hzq z, fun z _ => Gq'_bd hB z0 L' hsub hzq z,
    fun e => Gq_resp hB z0 L' hsub hzq e, fun e => Gq'_resp hB z0 L' hsub hzq e⟩

/-- **The factorisation `F(z) = (z − z*) G(z)`** where `F(z*) = 0`, on `‖z − z₀‖ ≤ L/4`. -/
theorem Gq_eq (h0 : Eqv (F zs) (ofR (R.ofQ 0))) {z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3))) :
    Eqv (F z) ((z + -zs) * Gq hB z0 L' hsub hzq z) := by
  have hu4 := um_DQ hz
  have sp := qK_split (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq))
  have c1 := cauchy_formula hu4 (scl_der hB z0 L' hsub) (scl_resp hB z0 L') (sclD_resp hB z0 L') (scl_bd hB z0 L' hsub)
    (sclD_bd hB z0 L' hsub) (uc_I0 (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4)).2
  have c2 := cauchy_formula (um_DQ hzq) (scl_der hB z0 L' hsub) (scl_resp hB z0 L') (sclD_resp hB z0 L')
    (scl_bd hB z0 L' hsub) (sclD_bd hB z0 L' hsub)
    (uc_I0 (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half (um_DQ hzq))).2
  have key : Eqv ((um z0 L' z + -um z0 L' zs) * qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq))) (c2pi * F z) :=
    eqv_trans sp (eqv_trans (add_respects (eqv_trans c1 (mul_respects (eqv_refl _) (sclF_um hB z0 L' z)))
      (neg_respects (eqv_trans c2 (mul_respects (eqv_refl _) (eqv_trans (sclF_um hB z0 L' zs) h0))))) (czero_alg _ _))
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (qK_resp (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (csq_eqv hu4) (csq_DH _) (hz_half hu4) (hz_half (um_DQ hzq))))))
    (eqv_trans (gew_alg z zs ic2pi (LiW L') _ z0) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) key) (eqv_trans (icc_alg _ _ _) (eqv_trans (mul_respects ic2pi_mul
    (eqv_refl _)) (one_mul_eqv' _)))

end Div

/-! ## The product rule for `(z − z*) G`, and uniqueness of derivatives on a rectangle -/

theorem norm_sub_ball {r : Rct} {M : Nat} (hM : r.Bd M) {z w : Cx} (hz : r.In z) (hw : r.In w) :
    R.Le (norm (z + -w)) (R.ofQ (mq (2 * M + 2 * M))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (in_ballR hM hz) (R.le_of_eqv_of_le (norm_neg _) (in_ballR hM hw)))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_addQ _ _)))))

/-- **Product rule** for `(z − z*) G(z)`. -/
theorem derivD_linmul {r : Rct} {M : Nat} (hM : r.Bd M) {G G' : Cx → Cx} {ωd ωG : Nat → Nat}
    (hd : HasDerivOnD r.In (fun z _ => G z) (fun z _ => G' z) ωd) (hu : UCS r.In G ωG) {zs : Cx} (hzs : r.In zs) :
    HasDerivOnD r.In (fun z _ => (z + -zs) * G z) (fun z _ => ofR (R.ofQ 1) * G z + (z + -zs) * G' z)
      (fun k => ωd ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1)) + ωG (2 * k + 1)) := by
  intro k z h hz hzh hle
  have hle1 : R.Le (norm h) (R.ofQ (invSucc (ωd ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1))))) :=
    R.le_trans hle (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hle2 : R.Le (norm ((z + h) + -z)) (R.ofQ (invSucc (ωG (2 * k + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (uh_alg z h)) (R.le_trans hle (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have d := hd _ z h hz hzh hle1
  have c := hu (2 * k + 1) (z + h) z hzh hz hle2
  have hA : R.Le (norm (z + -zs)) (R.ofQ (mq (2 * M + 2 * M))) := norm_sub_ball hM hz hzs
  have hk : Q.Le (mq (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1))) (invSucc (2 * k + 1)) :=
    fracW_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  refine R.le_trans (R.le_of_eqv (norm_respects (lm_alg z h zs _ _ _))) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of hA) (R.mul_le_mul_ofQ (ofInt_nonneg _) d))
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) c))) ?_
  refine R.le_of_le_of_eqv (R.add_le_add (R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.eqv_symm (R.mul_assoc _ _ _))
    (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (ofQ_mulW _ _) (R.ofQ_le hk)) (norm_nonneg h))) (R.eqv_refl _))
    (R.le_of_eqv (R.mul_comm _ _))) ?_
  exact R.eqv_trans (R.eqv_symm (R.add_mulW _ _ _)) (R.mul_respects (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (invSucc_double k))) (R.eqv_refl _))

/-- The segment from `z` to `c` stays in the rectangle. -/
theorem Rct.In_seg {r : Rct} {z c : Cx} (hz : r.In z) (hc : r.In c) {s : R} (h0 : R.Le (R.ofQ 0) s)
    (h1 : R.Le s (R.ofQ 1)) : r.In (z + ofR s * (c + -z)) := by
  have h1s : R.Le (R.ofQ 0) (R.ofQ 1 + -s) :=
    R.le_of_eqv_of_le (RE.eqv [s] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)
      (R.add_le_add h1 (R.le_refl _))
  have cv : ∀ (a b : R) (q : Q), R.Le (R.ofQ q) a → R.Le (R.ofQ q) b → R.Le (R.ofQ q) (a + s * (b + -a)) := fun a b q ha hb =>
    R.le_of_eqv_of_le (RE.eqv [s] (e1 := .const q) (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.const q))
      (.mul (.var 0) (.const q))) fun v => by qringc) (R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left' h1s ha)
        (R.mul_le_mul_left' h0 hb)) (RE.eqv [s, a, b] (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
          (.mul (.var 0) (.var 2))) (e2 := .add (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) fun v => by qringc))
  have cv' : ∀ (a b : R) (q : Q), R.Le a (R.ofQ q) → R.Le b (R.ofQ q) → R.Le (a + s * (b + -a)) (R.ofQ q) := fun a b q ha hb =>
    R.le_of_eqv_of_le (RE.eqv [s, a, b] (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
      (.mul (.var 0) (.var 2))) (e1 := .add (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) fun v => by qringc)
      (R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left' h1s ha) (R.mul_le_mul_left' h0 hb))
        (RE.eqv [s] (e2 := .const q) (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.const q))
          (.mul (.var 0) (.const q))) fun v => by qringc))
  have er : R.Eqv (z + ofR s * (c + -z)).re (z.re + s * (c.re + -z.re)) :=
    RE.eqv [s, z.re, c.re, z.im, c.im] (e1 := .add (.var 1) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))
      (.neg (.mul (.const 0) (.add (.var 4) (.neg (.var 3))))))) (e2 := .add (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      fun v => by qringc
  have ei : R.Eqv (z + ofR s * (c + -z)).im (z.im + s * (c.im + -z.im)) :=
    RE.eqv [s, z.re, c.re, z.im, c.im] (e1 := .add (.var 3) (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 3))))
      (.mul (.const 0) (.add (.var 2) (.neg (.var 1)))))) (e2 := .add (.var 3) (.mul (.var 0) (.add (.var 4) (.neg (.var 3)))))
      fun v => by qringc
  exact ⟨⟨R.le_of_le_of_eqv (cv _ _ _ hz.1.1 hc.1.1) (R.eqv_symm er), R.le_of_eqv_of_le er (cv' _ _ _ hz.1.2 hc.1.2)⟩,
    ⟨R.le_of_le_of_eqv (cv _ _ _ hz.2.1 hc.2.1) (R.eqv_symm ei), R.le_of_eqv_of_le ei (cv' _ _ _ hz.2.2 hc.2.2)⟩⟩

/-- A positive rational is at least `1/den`. -/
theorem Q.invSucc_pred_le {q : Q} (h : Q.Lt 0 q) : Q.Le (invSucc (q.den - 1)) q := by
  unfold Q.Lt at h
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul, Int.mul_one] at h
  have hd := q.den_pos
  have this : (q.den - 1 + 1 : Nat) = q.den := by omega
  show (1 : Int) * (q.den : Int) ≤ q.num * ((q.den - 1 + 1 : Nat) : Int)
  rw [this, Int.one_mul]
  have h1 : (1 : Int) ≤ q.num := by push_cast at h; omega
  have := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg q.den)
  omega

theorem Q.sub_pos {a b : Q} (h : Q.Lt a b) : Q.Lt 0 (b + -a) := by
  unfold Q.Lt at *
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    Int.zero_mul, Int.mul_one, Int.neg_mul]
  omega

theorem zero_addW (x : R) : R.Eqv (R.ofQ 0 + x) x :=
  RE.eqv [x] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc

theorem one_mulW (x : R) : R.Eqv (R.ofQ 1 * x) x :=
  RE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc

/-- Cancelling a factor bounded below: `X Q ≤ X P ⇒ Q ≤ P` for `X ≥ 1/(c+1)`. -/
theorem R.le_cancelW {c : Nat} {X P Q : R} (hX : R.Le (R.ofQ (invSucc c)) X) (h : R.Le (X * Q) (X * P)) : R.Le Q P := by
  have pb : R.PosBound X := R.posBound_of_ge c hX
  have hm := R.mul_inv X pb
  have hi := R.inv_nonneg X pb
  have e : ∀ Y : R, R.Eqv Y (R.inv X pb * (X * Y)) := fun Y =>
    R.eqv_trans (RE.eqv [Y] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _)) (RE.eqv [X, R.inv X pb, Y]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qringc))
  exact R.le_of_eqv_of_le (e Q) (R.le_of_le_of_eqv (R.mul_le_mul_left' hi h) (R.eqv_symm (e P)))

/-- **Derivatives are unique on a rectangle.** -/
theorem deriv_unique_rect {r : Rct} {M : Nat} (hM : r.Bd M) {F F1 F2 : Cx → Cx} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F1 z) ω1)
    (h2 : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F2 z) ω2) {z : Cx} (hz : r.In z) : Eqv (F1 z) (F2 z) := by
  -- the two corners `c₁ = (x₁, y₁)` and `c₂ = c₁ + q`, `q = x₂ − x₁ > 0`
  have hq : Q.Lt 0 (r.x2 + -r.x1) := Q.sub_pos r.hx
  have hqd : Q.Le (invSucc ((r.x2 + -r.x1).den - 1)) (r.x2 + -r.x1) := Q.invSucc_pred_le hq
  have hc1 : r.In ⟨R.ofQ r.x1, R.ofQ r.y1⟩ :=
    ⟨⟨R.le_refl _, R.ofQ_le (Q.le_of_lt r.hx)⟩, ⟨R.le_refl _, R.ofQ_le (Q.le_of_lt r.hy)⟩⟩
  have e2 : R.Eqv (R.ofQ r.x1 + R.ofQ (r.x2 + -r.x1)) (R.ofQ r.x2) :=
    R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
  have hc2 : r.In (⟨R.ofQ r.x1, R.ofQ r.y1⟩ + ofR (R.ofQ (r.x2 + -r.x1))) :=
    ⟨⟨R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.le_of_lt hq))),
      R.le_of_eqv e2⟩, ⟨R.le_of_eqv (R.eqv_symm (R.add_zero0 _)), R.le_of_eqv_of_le (R.add_zero0 _) (R.ofQ_le (Q.le_of_lt r.hy))⟩⟩
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 16 * M * ((r.x2 + -r.x1).den - 1 + 1)) (Y := R.ofQ 0) fun k => ?_)
  -- the step `s = 1/((4M)(W+1))`, `W = ω₁ k + ω₂ k`, along the two corners
  have hsW : Q.Le (mq (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) (invSucc (ω1 k + ω2 k)) :=
    R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulW _ _)) (small_mul (R.le_refl _)))
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) := R.ofQ_le (invSucc_nonneg _)
  have hs1 : R.Le (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) (R.ofQ 1) := R.ofQ_le (invSucc_le_one _)
  have hnorm : ∀ c, r.In c → R.Le (norm (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z)))
      (R.ofQ (mq (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) := fun c hc =>
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hs0) (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_left' hs0 (norm_sub_ball hM hc hz)) (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (ofQ_mulW _ _))))
  have hsmall : ∀ c, r.In c → R.Le (norm (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z)))
      (R.ofQ (invSucc (ω1 k + ω2 k))) := fun c hc => R.le_trans (hnorm c hc) (R.ofQ_le hsW)
  -- the derivative inequalities along both steps give `‖(F₁ − F₂) h‖ ≤ 2ε‖h‖`
  have step : ∀ c, r.In c → R.Le (norm ((F1 z + -F2 z) * (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z))))
      ((R.ofQ (invSucc k) + R.ofQ (invSucc k)) * (R.ofQ (mq (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))))) := by
    intro c hc
    have hmem := Rct.In_seg hz hc hs0 hs1
    have d1 := h1 k z _ hz hmem (R.le_trans (hsmall c hc) (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    have d2 := h2 k z _ hz hmem (R.le_trans (hsmall c hc) (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (dq_alg (F (z + ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z))) (F z) _ _ _)))) (R.le_trans (norm_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add d2 (R.le_of_eqv_of_le (norm_neg _) d1)) ?_
    exact R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (hnorm c hc))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (hnorm c hc))) (R.eqv_symm (R.add_mulW _ _ _))
  have s1 := step _ hc1
  have s2 := step _ hc2
  -- the difference of the two steps is `−s q`
  have ediff : Eqv ((F1 z + -F2 z) * (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (⟨R.ofQ r.x1, R.ofQ r.y1⟩ + -z))
      + -((F1 z + -F2 z) * (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * ((⟨R.ofQ r.x1, R.ofQ r.y1⟩ + ofR (R.ofQ (r.x2 + -r.x1))) + -z))))
      (-(ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) * R.ofQ (r.x2 + -r.x1)) * (F1 z + -F2 z))) :=
    eqv_trans (dsubw_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (dh12_alg _ _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (c12_alg _ _)) (sq_alg _ _)))) (dnegw_alg _ _))
  have hsq0 : R.Le (R.ofQ 0) (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) * R.ofQ (r.x2 + -r.x1)) :=
    R.mul_nonneg hs0 (R.ofQ_le (Q.le_of_lt hq))
  have main : R.Le ((R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) * R.ofQ (r.x2 + -r.x1)) * norm (F1 z + -F2 z))
      ((R.ofQ (invSucc k) + R.ofQ (invSucc k)) * (R.ofQ (mq (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))))
        + (R.ofQ (invSucc k) + R.ofQ (invSucc k)) * (R.ofQ (mq (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))))) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects ediff) (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR_mul _ _)
      (R.mul_respects (R.abs_of_nonneg hsq0) (R.eqv_refl _)))))) (R.le_trans (norm_add_le _ _)
        (R.add_le_add s1 (R.le_of_eqv_of_le (norm_neg _) s2)))
  -- cancel `s`, then bound `q` below by `1/den`
  have cancel : R.Le (R.ofQ (r.x2 + -r.x1) * norm (F1 z + -F2 z))
      (R.ofQ ((invSucc k + invSucc k) * (mq (2 * M + 2 * M) + mq (2 * M + 2 * M)))) := by
    refine R.le_cancelW (c := (2 * M + 2 * M) * (ω1 k + ω2 k + 1)) (R.le_refl _) ?_
    refine R.le_of_eqv_of_le (R.eqv_symm (R.mul_assoc _ _ _)) (R.le_trans main (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (invSucc k), R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))]
      (e1 := .add (.mul (.add (.var 0) (.var 0)) (.mul (.const (mq (2 * M + 2 * M))) (.var 1)))
        (.mul (.add (.var 0) (.var 0)) (.mul (.const (mq (2 * M + 2 * M))) (.var 1))))
      (e2 := .mul (.var 1) (.mul (.add (.var 0) (.var 0)) (.add (.const (mq (2 * M + 2 * M))) (.const (mq (2 * M + 2 * M))))))
      fun v => by qringc
  have hden : R.Le (R.ofQ (invSucc ((r.x2 + -r.x1).den - 1)) * norm (F1 z + -F2 z))
      (R.ofQ (invSucc ((r.x2 + -r.x1).den - 1)) * R.ofQ (mq ((r.x2 + -r.x1).den - 1 + 1) *
        ((invSucc k + invSucc k) * (mq (2 * M + 2 * M) + mq (2 * M + 2 * M))))) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hqd) (norm_nonneg _)) (R.le_trans cancel (R.le_of_eqv ?_))
    refine R.eqv_trans (R.eqv_symm (one_mulW _)) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.eqv_trans (ofQ_mulW _ _)
      (R.ofQ_eqv (Q.eqv_trans (Q.mul_comm _ _) (me_one _))))) (R.eqv_refl _)) (R.eqv_trans (R.mul_assoc _ _ _)
        (R.mul_respects (R.eqv_refl _) (ofQ_mulW _ _))))
  have fin := R.le_cancelW (c := (r.x2 + -r.x1).den - 1) (R.le_refl _) hden
  refine R.le_trans fin (R.le_of_eqv (R.eqv_trans (R.eqv_symm (zero_addW _)) (R.add_respects (R.eqv_refl _) (R.ofQ_eqv ?_))))
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-! ## The derivative identity and the boundary lower bound -/

section DivEnd
variable {rB : Rct} {F F' : Cx → Cx} (hB : HoloR rB F F') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
  {zs : Cx} (hzq : R.Le (norm (zs + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
  {r : Rct} (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
  {M : Nat} (hM : r.Bd M) (hzs : r.In zs) (h0 : Eqv (F zs) (ofR (R.ofQ 0)))

include hin hM hzs h0 in
/-- **`F' = G + (z − z*) G'`** on the rectangle, by the product rule and uniqueness of derivatives. -/
theorem Gq_eq' (hF : HoloR r F F') {z : Cx} (hz : r.In z) :
    Eqv (F' z) (ofR (R.ofQ 1) * Gq hB z0 L' hsub hzq z + (z + -zs) * Gq' hB z0 L' hsub hzq z) := by
  have hd := derivD_linmul hM (Gq_holo hB z0 L' hsub hzq hin).der (Gq_holo hB z0 L' hsub hzq hin).uF hzs
  have hd' : HasDerivOnD r.In (fun z _ => F z)
      (fun z _ => ofR (R.ofQ 1) * Gq hB z0 L' hsub hzq z + (z + -zs) * Gq' hB z0 L' hsub hzq z)
      (fun k => (Gq_holo hB z0 L' hsub hzq hin).ωd ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1)) +
        (Gq_holo hB z0 L' hsub hzq hin).ωF (2 * k + 1)) := by
    intro k w h hw hwh hle
    refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Gq_eq hB z0 L' hsub hzq h0 (hin _ hwh))
      (neg_respects (Gq_eq hB z0 L' hsub hzq h0 (hin _ hw)))) (eqv_refl _))) (hd k w h hw hwh hle)
  exact deriv_unique_rect hM hF.der hd' hz

include hin hM hzs h0 in
/-- **`|G| ≥ 1/((4M)(c+1))` where `|F| ≥ 1/(c+1)`**, since `|z − z*| ≤ 4M`. -/
theorem Gq_low_pt (hM1 : 1 ≤ M) {c : Nat} {z : Cx} (hz : r.In z) (hl : R.Le (R.ofQ (invSucc c)) (norm (F z))) :
    R.Le (R.ofQ (invSucc ((2 * M + 2 * M) * (c + 1) + c))) (norm (Gq hB z0 L' hsub hzq z)) := by
  have hX : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (2 * M + 2 * M))) :=
    R.ofQ_le (by unfold Q.Le invSucc mq ofInt; simp only [Int.mul_one, Int.one_mul]; push_cast; omega)
  refine R.le_cancelW hX ?_
  refine R.le_trans (R.le_of_eqv_of_le (ofQ_mulW _ _) (R.ofQ_le (fracW_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))) ?_
  refine R.le_trans hl (R.le_of_eqv_of_le (norm_respects (Gq_eq hB z0 L' hsub hzq h0 (hin z hz))) ?_)
  exact R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_sub_ball hM hz hzs) (norm_nonneg _))

include hin hM hzs h0 in
theorem Gq_low (hM1 : 1 ≤ M) {c : Nat} (hlow : BdLowF r F c) :
    BdLowF r (Gq hB z0 L' hsub hzq) ((2 * M + 2 * M) * (c + 1) + c) := fun t =>
  ⟨Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hlow t).1,
   Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hlow t).2.1,
   Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hlow t).2.2.1,
   Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩

end DivEnd

end Cx

end TDLean.Constructive
