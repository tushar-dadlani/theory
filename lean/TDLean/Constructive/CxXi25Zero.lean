/-
  TDLean.Constructive.CxXi25Zero -- **W566: a certified zero of `ζ` on the critical line in
  `[24.91, 25.11]`**.

  As in W565 (`Cx.re_xi_le`, `Cx.re_xi_ge`), the polynomial model at the centre `1/4 + 101i/8` gives the
  sign of `Ξ` at rational heights: `Ξ(24.91) ≥ 0 ≥ Ξ(25.11)`, Hardy's `Z` changes sign on `[24.91, 25.11]`,
  and the exact intermediate value theorem with the local non-vanishing of `Ξ` (`Cx.zeta_line_zero'`, the orientation `Z(a) ≤ 0 ≤ Z(b)`) gives a
  real `t₃ ∈ [24.91, 25.11]`, as a Cauchy sequence of rationals, with `ζ(1/2 + it₃) = 0` (`Cx.zeta25`,
  `Cx.zeta_zero_25`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiBox3
import TDLean.Constructive.CxXi22Zero

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `u₀ = −17i/100` (`t = 24.91`) and `u₀ = −7i/100` (`t = 25.11`) in the region of the centre `1/4 + 101i/8`. -/
abbrev uApt3 : CQ := (0, -(⟨17, 100, by decide⟩ : Q))
abbrev uBpt3 : CQ := (0, -(⟨7, 100, by decide⟩ : Q))

set_option maxRecDepth 100000 in
theorem xiA3_nonneg : Q.Le 0 (((shiftP uApt3 (Qhat bC3 tabC3)).headD qc0).1 + -tileErr bC3 uApt3 0 EbC3) := by decide +kernel

set_option maxRecDepth 100000 in
theorem xiB3_nonpos : Q.Le (((shiftP uBpt3 (Qhat bC3 tabC3)).headD qc0).1 + tileErr bC3 uBpt3 0 EbC3) 0 := by decide +kernel

theorem wLine2491 : Eqv (wLine (R.ofQ (mq 2491 * invSucc 99))) (vB bC3 + cqc uApt3) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 3)) (.const 0))
     fun _ => show Q.Eqv (invSucc 3) (invSucc 3 + 0) by decide,
   RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 2491 * invSucc 99))) (e2 := .add (.const bC3) (.const uApt3.2))
     fun _ => show Q.Eqv (invSucc 1 * (mq 2491 * invSucc 99)) (bC3 + uApt3.2) by unfold bC3; decide⟩

theorem wLine2511 : Eqv (wLine (R.ofQ (mq 2511 * invSucc 99))) (vB bC3 + cqc uBpt3) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 3)) (.const 0))
     fun _ => show Q.Eqv (invSucc 3) (invSucc 3 + 0) by decide,
   RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 2511 * invSucc 99))) (e2 := .add (.const bC3) (.const uBpt3.2))
     fun _ => show Q.Eqv (invSucc 1 * (mq 2511 * invSucc 99)) (bC3 + uBpt3.2) by unfold bC3; decide⟩

/-- **`Ξ(24.91) ≥ 0`.** -/
theorem RXi2491_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ (mq 2491 * invSucc 99))) := by
  have h := re_xi_ge datP3_ok datP3_len tabC3_ok eRm_ok EbC3_ok ctrC3_ok (u0 := uApt3) (by decide) (by decide)
  exact R.le_trans (R.ofQ_le xiA3_nonneg) (R.le_trans h (R.le_of_eqv (R.eqv_symm (Xi_respects wLine2491).1)))

/-- **`Ξ(25.11) ≤ 0`.** -/
theorem RXi2511_nonpos : R.Le (RXi (R.ofQ (mq 2511 * invSucc 99))) (R.ofQ 0) := by
  have h := re_xi_le datP3_ok datP3_len tabC3_ok eRm_ok EbC3_ok ctrC3_ok (u0 := uBpt3) (by decide) (by decide)
  exact R.le_trans (R.le_of_eqv (Xi_respects wLine2511).1) (R.le_trans h (R.ofQ_le xiB3_nonpos))

theorem z25hab : Q.Lt 0 (mq 2511 * invSucc 99 + -(mq 2491 * invSucc 99)) := by decide
theorem z25hTa : Q.Le (-(mq 26)) (mq 2491 * invSucc 99) := by decide
theorem z25hTb : Q.Le (mq 2511 * invSucc 99) (mq 26) := by decide
theorem z25hL : Q.Le (mq 2511 * invSucc 99 + -(mq 2491 * invSucc 99)) (mq (0 + 1)) := by decide
theorem z25hZa : R.Le (HZ (R.ofQ (mq 2491 * invSucc 99))) (R.ofQ 0) := HZ_nonpos_of RXi2491_nonneg
theorem z25hZb : R.Le (R.ofQ 0) (HZ (R.ofQ (mq 2511 * invSucc 99))) := HZ_nonneg_of RXi2511_nonpos

/-- **The certified third zero**: a real `t₃ ∈ [24.91, 25.11]` (a Cauchy sequence of rationals). -/
def zeta25 : R := zZero' z25hab z25hZa z25hZb (xiLocNZ' z25hTa z25hTb) z25hL

/-- **`ζ(1/2 + i·zeta25) = 0` with `24.91 ≤ zeta25 ≤ 25.11`**, checked by machine. -/
theorem zeta_zero_25 : Eqv (zLine zeta25) (ofR (R.ofQ 0)) ∧ R.Eqv (RXi zeta25) (R.ofQ 0) ∧
    R.Le (R.ofQ (mq 2491 * invSucc 99)) zeta25 ∧ R.Le zeta25 (R.ofQ (mq 2511 * invSucc 99)) :=
  have r := zeta_line_zero' z25hab z25hTa z25hTb z25hL z25hZa z25hZb (xiLocNZ' z25hTa z25hTb)
  ⟨r.2.1, r.1, r.2.2.1, r.2.2.2⟩

end Cx

end TDLean.Constructive
