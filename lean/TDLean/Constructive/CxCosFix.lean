/-
  TDLean.Constructive.CxCosFix -- **a fixed-point evaluator for `cos`** at rationals of any size:
  `cos a` within `M^K/K!` of `cosT a K` for `|a| ≤ M`, `2M ≤ K` (`R.cos_ofQ_geM`, `R.cos_ofQ_leM`), and
  rounded alternating sums bracketing `cosT` (`Cx.cosLo_le`, `Cx.cosHi_ge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExpFix

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.ofSeries_ofQ_closeM (S : Series) {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat}
    (hK : 2 * M ≤ K) (n : Nat) :
    Q.Le (Q.abs ((R.ofSeries S (R.ofQ a)).seq n - S.P a K)) (tm (mq M) K + invSucc n) := by
  change Q.Le (Q.abs (S.P a (deg (R.bound (R.ofQ a)) n) - S.P a K)) _
  have hu : Q.Le (Q.abs a) (mq (R.bound (R.ofQ a))) := R.bound_spec (R.ofQ a) 0
  cases Nat.decLe K (deg (R.bound (R.ofQ a)) n) with
  | isTrue h =>
    exact Q.le_trans (S.tail ha hK h) (Q.le_add_of_nonneg_right (invSucc_nonneg n))
  | isFalse h =>
    have t := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (S.tail hu (le_deg _ n) (Nat.le_of_lt (Nat.lt_of_not_le h)))) (tm_deg_le _ n))
      (invSucc_anti (show n ≤ 2 * n + 1 by omega))
    exact Q.le_trans t (Q.le_add_of_nonneg_left (tm_nonneg _ K))

theorem R.cos_ofQ_geM {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ (cosT a K + -(tm (mq M) K))) (R.cos (R.ofQ a)) := fun n =>
  shift_ge (Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (R.ofSeries_ofQ_closeM cosSeries ha hK n))) (invSucc_nonneg n)

theorem R.cos_ofQ_leM {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.cos (R.ofQ a)) (R.ofQ (cosT a K + tm (mq M) K)) := fun n =>
  shift_le (Q.le_add_of_abs_sub_le (R.ofSeries_ofQ_closeM cosSeries ha hK n)) (invSucc_nonneg n)

namespace Cx

/-- Rounded lower sum of `cosT`. -/
def cosLo (P : Nat) (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => cosLo P q K + (if (K + 1) % 2 = 0 then tmLo P q (2 * (K + 1)) else -tmHi P q (2 * (K + 1)))

/-- Rounded upper sum of `cosT`. -/
def cosHi (P : Nat) (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => cosHi P q K + (if (K + 1) % 2 = 0 then tmHi P q (2 * (K + 1)) else -tmLo P q (2 * (K + 1)))

theorem cosLo_le (P : Nat) {q : Q} (hq : Q.Le 0 q) : ∀ K, Q.Le (cosLo P q K) (cosT q K)
  | 0 => Q.le_refl _
  | K + 1 => by
    show Q.Le (cosLo P q K + _) (cosT q K + TDLean.Constructive.sgn (K + 1) (tm q (2 * (K + 1))))
    unfold TDLean.Constructive.sgn
    split
    · exact Q.add_le_add (cosLo_le P hq K) (tmLo_spec P hq _).2
    · exact Q.add_le_add (cosLo_le P hq K) (Q.neg_le_neg' (tmHi_spec P hq _))

theorem cosHi_ge (P : Nat) {q : Q} (hq : Q.Le 0 q) : ∀ K, Q.Le (cosT q K) (cosHi P q K)
  | 0 => Q.le_refl _
  | K + 1 => by
    show Q.Le (cosT q K + TDLean.Constructive.sgn (K + 1) (tm q (2 * (K + 1)))) (cosHi P q K + _)
    unfold TDLean.Constructive.sgn
    split
    · exact Q.add_le_add (cosHi_ge P hq K) (tmHi_spec P hq _)
    · exact Q.add_le_add (cosHi_ge P hq K) (Q.neg_le_neg' (tmLo_spec P hq _).2)

/-- **`cos q ≥ cosLo − M^K/K!`** for `0 ≤ q ≤ M`. -/
theorem cos_lo {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ (cosLo P q K + -(tm (mq M) K))) (R.cos (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (cosLo_le P hq K) (Q.le_refl _))) (R.cos_ofQ_geM hM hK)

/-- **`cos q ≤ cosHi + M^K/K!`**. -/
theorem cos_hi {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.cos (R.ofQ q)) (R.ofQ (cosHi P q K + tm (mq M) K)) :=
  R.le_trans (R.cos_ofQ_leM hM hK) (R.ofQ_le (Q.add_le_add (cosHi_ge P hq K) (Q.le_refl _)))

end Cx

end TDLean.Constructive
