/-
  TDLean.Constructive.CxHardyXi -- **G5 (Hardy): `Ξ(t) = (t² + 1/4) ∫_0^∞ H(x) cos(tx/2) dx`**.

  With `H(x) = ½e^{−x/4} − e^{x/4}ψ(eˣ)`: `∫_0^∞ ½e^{(−1/4 + it/2)x} dx = ½/(1/4 − it/2)` has real part
  `1/(2(t² + 1/4))` (`Cx.HInt_eL`), so `Cx.RXi_real` becomes `Ξ(t) = (t² + 1/4)·Re ∫_0^∞ H(x)e^{itx/2} dx`
  (`Cx.xi_HlF`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyShift
import TDLean.Constructive.CxXiReal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `1/4 − it/2`. -/
abbrev ccH (t : R) : Cx := ⟨R.ofQ (invSucc 3), -(R.ofQ (invSucc 1) * t)⟩

/-- **`H(x)e^{itx/2} = ½e^{(−1/4 + it/2)x} − e^{(1/4 + it/2)x}ψ(eˣ)`** on `x ≥ 0`. -/
abbrev HlF (t : R) (x : R) : Cx := ofR (R.ofQ (invSucc 1)) * eL (ccH t) x + ofR (-R.ofQ 1) * GV (wLine t) x

theorem ccH_re (t : R) : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (ccH t).re := R.le_refl _

/-- `(1/4 + t²) Re (1/(1/4 − it/2)) = 1`. -/
theorem ccH_inv_re (t : R) (a : Apart0 (ccH t)) : R.Eqv ((R.ofQ (invSucc 3) + t * t) * (inv (ccH t) a).re) (R.ofQ 1) := by
  have m := mul_inv (ccH t) a
  have e1 : R.Eqv (R.ofQ (invSucc 3) * (inv (ccH t) a).re + -(-(R.ofQ (invSucc 1) * t) * (inv (ccH t) a).im)) (R.ofQ 1) := m.1
  have e2 : R.Eqv (R.ofQ (invSucc 3) * (inv (ccH t) a).im + -(R.ofQ (invSucc 1) * t) * (inv (ccH t) a).re) (R.ofQ 0) := m.2
  refine R.eqv_trans (RE.eqv [t, (inv (ccH t) a).re, (inv (ccH t) a).im]
    (e1 := .mul (.add (.const (invSucc 3)) (.mul (.var 0) (.var 0))) (.var 1))
    (e2 := .add (.add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.neg (.mul (.const (invSucc 1)) (.var 0))) (.var 2))))
      (.mul (.mul (.const (-2)) (.var 0)) (.add (.mul (.const (invSucc 3)) (.var 2))
        (.mul (.neg (.mul (.const (invSucc 1)) (.var 0))) (.var 1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring) ?_
  refine R.eqv_trans (R.add_respects e1 (R.mul_respects (R.eqv_refl _) e2)) ?_
  exact RE.eqv [t] (e1 := .add (.const 1) (.mul (.mul (.const (-2)) (.var 0)) (.const 0))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; qeq

/-- **`Ξ(t) = (1/4 + t²) Re ∫_0^∞ H(x)e^{itx/2} dx`.** -/
theorem xi_HlF (t : R) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (HlF t) ω) (hD : RDecay (HlF t) K) :
    R.Eqv (RXi t) ((R.ofQ (invSucc 3) + t * t) * (HInt (HlF t) hU hD).re) := by
  have hU1 := locuc_cmul (ofR (R.ofQ (invSucc 1))) (eL_locuc (ccH t))
  have hD1 := rdecay_cmul' (ofR (R.ofQ (invSucc 1))) (eL_rdecay (ccH_re t) (norm_le_cxM (ccH t)))
  have hU2 := locuc_cmul (ofR (-R.ofQ 1)) (Gv_locuc (wLine t) (norm_le_cxM _))
  have hD2 := rdecay_cmul' (ofR (-R.ofQ 1)) (Gv_rdecay (wLine t) (norm_le_cxM _))
  have e := eqv_trans (HInt_add hU1 hD1 hU2 hD2 hU hD) (add_respects
    (eqv_trans (HInt_cmul _ _ _ hU1 hD1) (mul_respects (eqv_refl _) (HInt_eL (ccH_re t) (norm_le_cxM _))))
    (HInt_cmul _ (Gv_locuc (wLine t) (norm_le_cxM _)) (Gv_rdecay (wLine t) (norm_le_cxM _)) hU2 hD2))
  have hi := ccH_inv_re t (apart_of_re (ccH_re t))
  refine R.eqv_trans (RXi_real t) (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) e.1) ?_))
  change R.Eqv ((R.ofQ (invSucc 3) + t * t) * ((R.ofQ (invSucc 1) * (inv (ccH t) _).re + -(R.ofQ 0 * (inv (ccH t) _).im)) +
    (-R.ofQ 1 * (Iw (wLine t)).re + -(R.ofQ 0 * (Iw (wLine t)).im)))) _
  refine R.eqv_trans (RE.eqv [R.ofQ (invSucc 3) + t * t, (inv (ccH t) (apart_of_re (ccH_re t))).re,
      (inv (ccH t) (apart_of_re (ccH_re t))).im, (Iw (wLine t)).re, (Iw (wLine t)).im]
    (e1 := .mul (.var 0) (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (.add (.mul (.neg (.const 1)) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))
    (e2 := .add (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 3)))) fun v => by
      simp only [RE.ev]; qeq) ?_
  exact R.add_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _) hi) (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1))
    (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; exact Q.mul_one_eqv _)) (R.eqv_refl _)

end Cx

end TDLean.Constructive
