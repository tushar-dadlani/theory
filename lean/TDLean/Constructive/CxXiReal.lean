/-
  TDLean.Constructive.CxXiReal -- **the real form of `Ξ`**: on the critical line `w = 1/4 + it/2`,
  `Ξ(t) = 1/2 − (t² + 1/4)·Re I(w)` with `I(w) = ∫_0^∞ e^{wu} ψ(e^u) du`, `ψ(x) = Σ_{n≥1} e^{−πn²x}`
  (`Cx.RXi_real`): `2w(w − 1/2) = −(1/8 + t²/2)` is real, and `Λ₀(w) = I(w) + I(1/2 − w) = I(w) + conj I(w)`
  since `1/2 − w = w̄` on the line. The starting point for certified evaluation of `Ξ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLocNZ

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `Re Λ₀(w) = 2 Re I(w)` on the line. -/
theorem lz_re_two (t : R) : R.Eqv (Lz (wLine t)).re ((Iw (wLine t)).re + (Iw (wLine t)).re) := by
  have e : Eqv (Iw (hf + -wLine t)) (conj (Iw (wLine t))) :=
    eqv_trans (Iw_respects (eqv_symm (wLine_conj t))) (eqv_symm (cj_Iw _))
  have h1 : R.Eqv (Iw (hf + -wLine t)).re (conj (Iw (wLine t))).re := e.1
  have h2 : R.Eqv (conj (Iw (wLine t))).re (Iw (wLine t)).re := R.eqv_refl _
  show R.Eqv ((Iw (wLine t)).re + (Iw (hf + -wLine t)).re) _
  exact R.add_respects (R.eqv_refl _) (R.eqv_trans h1 h2)

/-- **`Ξ(t) = 1/2 − (t² + 1/4)·Re I(1/4 + it/2)`.** -/
theorem RXi_real (t : R) :
    R.Eqv (RXi t) (R.ofQ (invSucc 1) + -((R.ofQ (invSucc 3) + t * t) * (Iw (wLine t)).re)) := by
  have hX : Eqv (Xi (wLine t)) (ofR (-pT t) * Lz (wLine t) + hf) :=
    add_respects (mul_respects (xi_poly_line t) (eqv_refl _)) (eqv_refl _)
  have h1 : R.Eqv (RXi t) (-pT t * (Lz (wLine t)).re + -(R.ofQ 0 * (Lz (wLine t)).im) + R.ofQ (invSucc 1)) := hX.1
  refine R.eqv_trans h1 (R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (lz_re_two t))
    (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  exact RE.eqv [t, (Iw (wLine t)).re, (Lz (wLine t)).im]
    (e1 := .add (.add (.mul (.neg (.add (.const (invSucc 7)) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0)))))
      (.add (.var 1) (.var 1))) (.neg (.mul (.const 0) (.var 2)))) (.const (invSucc 1)))
    (e2 := .add (.const (invSucc 1)) (.neg (.mul (.add (.const (invSucc 3)) (.mul (.var 0) (.var 0))) (.var 1))))
    fun v => by qrh2

end Cx

end TDLean.Constructive
