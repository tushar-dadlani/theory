/-
  TDLean.Constructive.CxExpCert -- **certified enclosures of `exp` at rationals**: `e^a` lies within
  `M^K/K!` of the exact Taylor sum `T_K(a)` (`M` the integer bound of `a`, `K ≥ 2M`)
  (`R.exp_ofQ_ge`, `R.exp_ofQ_le`); e.g. `e³ ≥ 16` (`Cx.e3_ge16`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPiCert

namespace TDLean.Constructive

open Q

theorem R.exp_ofQ_close (a : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ a) ≤ K) (n : Nat) :
    Q.Le (Q.abs ((R.exp (R.ofQ a)).seq n - tay a K)) (tm (mq (R.bound (R.ofQ a))) K + invSucc n) := by
  change Q.Le (Q.abs (tay a (deg (R.bound (R.ofQ a)) n) - tay a K)) _
  have hu : Q.Le (Q.abs a) (mq (R.bound (R.ofQ a))) := R.bound_spec (R.ofQ a) 0
  cases Nat.decLe K (deg (R.bound (R.ofQ a)) n) with
  | isTrue h =>
    exact Q.le_trans (tay_close hu hK h) (Q.le_add_of_nonneg_right (invSucc_nonneg n))
  | isFalse h =>
    have t := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hu (le_deg _ n) (Nat.le_of_lt (Nat.lt_of_not_le h)))) (tm_deg_le _ n))
      (invSucc_anti (show n ≤ 2 * n + 1 by omega))
    exact Q.le_trans t (Q.le_add_of_nonneg_left (tm_nonneg _ K))

/-- **`e^a ≥ T_K(a) − M^K/K!`.** -/
theorem R.exp_ofQ_ge (a : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ a) ≤ K) :
    R.Le (R.ofQ (tay a K + -(tm (mq (R.bound (R.ofQ a))) K))) (R.exp (R.ofQ a)) := fun n =>
  shift_ge (Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (R.exp_ofQ_close a hK n))) (invSucc_nonneg n)

/-- **`e^a ≤ T_K(a) + M^K/K!`.** -/
theorem R.exp_ofQ_le (a : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ a) ≤ K) :
    R.Le (R.exp (R.ofQ a)) (R.ofQ (tay a K + tm (mq (R.bound (R.ofQ a))) K)) := fun n =>
  shift_le (Q.le_add_of_abs_sub_le (R.exp_ofQ_close a hK n)) (invSucc_nonneg n)

namespace Cx

/-- **`e³ ≥ 16`.** -/
theorem e3_ge16 : R.Le (R.ofQ (mq 16)) (R.exp (R.ofQ (mq 3))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge (mq 3) (K := 30) (by decide))

end Cx

end TDLean.Constructive
