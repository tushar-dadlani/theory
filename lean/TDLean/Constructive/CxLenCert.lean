/-
  TDLean.Constructive.CxLenCert -- **W1181: the length instances L = 0, 1, 2, 3 of the window inequality, certified**
  (move 18, length form).

  With RH's own constant `C = qSh(0)/2` (the constant of `Cx.rh_window`, `Cx.rh_length_nat`), the window inequality at
  the integer centres `u = L` holds for `L = 0, 1, 2, 3`, unconditionally:
  * `Cx.len_q_le`: `qSh(L) ≤ qSh(0)` for `L ≤ 3`, from the existing interval enclosures
    (`qM_zero`/`qSh_zero`; `qM_one` and `g2_b1h`: `q(1) < 0`; `qM2_in`: `q(2) < 0`; `qM3_in`: `q(3) ≤ 2.6818·10⁻⁴`;
    `WFam0_in`: `q(0) ≥ 1.0615·10⁻³`, all in Lean units π·q);
  * **`Cx.len_inst : ∀ L ≤ 3, WinAt (½·qSh 0) L`** (through `Cx.len_of_qsh`).

  These are finitely many instances, checked by intervals (the kernel re-checks the certificates of W920, W925, W1127,
  W1128). They are consistent with RH and say nothing about RH beyond them (RH is already verified far higher; the
  converse `Cx.len_rh` needs every centre of a fine lattice at every length). RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLenRH
import TDLean.Constructive.CxMeshQ3
import TDLean.Constructive.CxWeilGram2M
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- RH's constant in the window form: `C = qSh(0)/2`. -/
abbrev lenC0 : R := R.ofQ (invSucc 1) * qSh (R.ofQ 0)

theorem len_qs0_lo : R.Le (R.ofQ wZL) (qSh (R.ofQ 0)) :=
  R.le_trans WFam0_in.1.1 (R.le_of_eqv (R.eqv_symm qSh_zero))

/-- **`qSh(L) ≤ qSh(0)` for `L = 0, 1, 2, 3`** (interval enclosures). -/
theorem len_q_le : ∀ L : Nat, L ≤ 3 → R.Le (qM L) (qSh (R.ofQ 0))
  | 0, _ => R.le_of_eqv (R.eqv_trans qM_zero (R.eqv_symm qSh_zero))
  | 1, _ => R.le_trans (R.le_of_eqv qM_one) (R.le_trans g2_b1h
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) len_qs0_lo))
  | 2, _ => R.le_trans qM2_in.2 (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) len_qs0_lo)
  | 3, _ => R.le_trans qM3_in.2 (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) len_qs0_lo)
  | n + 4, h => absurd h (by omega)

/-- **The window inequality at the integer lengths `L = 0, 1, 2, 3`, with RH's constant `qSh(0)/2`** (unconditional
  instances; RH stays open). -/
theorem len_inst : ∀ L : Nat, L ≤ 3 → WinAt lenC0 (R.ofQ (mq L)) := fun L hL =>
  len_of_qsh (R.ofQ_le (ofInt_nonneg L)) (R.le_trans (len_q_le L hL) (R.le_of_eqv
    (RE.eqv [qSh (R.ofQ 0)] (e1 := .var 0) (e2 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.var 0)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring)))

end Cx

end TDLean.Constructive
