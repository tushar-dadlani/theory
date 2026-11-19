/-
  TDLean.Constructive.CxJgPos0 -- **W1075: `γ(0) = 8ξ(1/2) ≥ 2`** (move 15, P1, first part).

  `m_0(1/4) = I(1/4)` (`Cx.jg_mom0`) and `|I(1/4)| ≤ 1` (`Cx.Iw0_bd`, W-era `CxXiZero0`: each theta term is small on
  `u ≥ n`), so `b_0 = 1/2 − m_0(1/4)/4 ≥ 1/4` and **`γ(0) = 8 b_0 ≥ 2`** (`Cx.jg_gam0`), with no numerics beyond the
  crude theta bound. With `Cx.jensen_rh_of` (W1074): `Cx.jensen_rh_of0` needs only `γ(n) ≥ 0` and lower bounds for
  `n ≥ 1`, which the integration by parts of `TDLean.Constructive.CxJgPos` is to supply.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgRH
import TDLean.Constructive.CxXiZero0

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem jg_jq_line : Eqv jq (wLine (R.ofQ 0)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) fun v => by
    simp only [RE.ev]; decide⟩

/-- **`m_0(1/4) = I(1/4)`.** -/
theorem jg_mom0 : Eqv (liMom jq 0) (Iw (wLine (R.ofQ 0))) := by
  show Eqv (HInt (liMomF jq 0) (momF_locuc jq 0) (momF_rdecay jq 0)) (HInt (GV (wLine (R.ofQ 0))) _ _)
  refine HInt_congr _ _ _ _ fun u => ?_
  show Eqv (ofR (R.ofQ 1) * GV jq u) (GV (wLine (R.ofQ 0)) u)
  refine eqv_trans (CE.eqv [GV jq u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering)
    (fun v => by cering)) (Gv_congr jg_jq_line (norm_le_cxM _) (norm_le_cxM _) u)

theorem jg_jM0 : R.Le (jM 0) (R.ofQ 1) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (lc_re_le _) (R.le_of_eqv_of_le (norm_respects jg_mom0) Iw0_bd))

theorem jg_gam0_alg {M : R} (hM : R.Le M (R.ofQ 1)) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (8 * 1) * 1) * (R.ofQ (invSucc 1) + -(R.ofQ (invSucc 7) * (R.ofQ (mq 2 * 1) * M)))) := by
  refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [M] (e1 := .add (.const (mq 4)) (.neg (.mul (.const (mq 2)) (.var 0))))
    (e2 := .mul (.const (mq (8 * 1) * 1)) (.add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 7))
      (.mul (.const (mq 2 * 1)) (.var 0)))))) fun v => by qrc))
  refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hM)))
  exact R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) (mq 4 + -(mq 2 * 1)))) (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq 4 + -(mq 2 * 1))) (e2 := .add (.const (mq 4)) (.neg (.mul (.const (mq 2)) (.const 1))))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _))

/-- **`γ(0) = 8ξ(1/2) ≥ 1`** (in fact `≥ 2`). -/
theorem jg_gam0 : R.Le (R.ofQ (invSucc 0)) (jgam 0) := jg_gam0_alg jg_jM0

/-- **`jensen_rh_of0`**: `jensen_rh_of` with `γ(0)` discharged. -/
theorem jensen_rh_of0 (hg : ∀ j, R.Le (R.ofQ 0) (jgam j))
    (hgd : ∀ d, ∃ e, R.Le (R.ofQ (invSucc e)) (jgam d)) (hJ : ∀ d, 1 ≤ d → JHyp d 0) : RiemannHypothesis :=
  jensen_rh_of hg jg_gam0 hgd hJ

end Cx

end TDLean.Constructive
