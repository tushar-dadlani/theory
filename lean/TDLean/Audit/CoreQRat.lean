/-
  TDLean.Audit.CoreQRat -- axiom guards and evaluation tests for `TDLean.Core.QRat`, the
  Mathlib-free normalised rationals (step 5). Every declaration is within [propext, Quot.sound];
  none uses Classical.choice.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate module so that adding
  it does not re-elaborate the existing guards.
-/
import TDLean.Core.QRat

open TDLean.Core

/-! ### Evaluation: `QRat` computes, and closed facts are decided by the kernel -/

/-- info: 5/6 -/
#guard_msgs in
#eval (1 / 2 + 1 / 3 : QRat)

/-- info: 1/2 -/
#guard_msgs in
#eval (2 / 4 : QRat)

/-- info: -1/2 -/
#guard_msgs in
#eval (-3 / 6 : QRat)

/-- info: 8/27 -/
#guard_msgs in
#eval ((2 / 3 : QRat) ^ 3)

/-- info: 1 -/
#guard_msgs in
#eval (1 / 2 + 1 / 2 : QRat)

/-- info: -7/3 -/
#guard_msgs in
#eval (7 / 3 : QRat)⁻¹⁻¹ * -1

/-- info: true -/
#guard_msgs in
#eval decide ((1 / 3 : QRat) < 1 / 2)

/-- info: (-2, -1, 2, 3) -/
#guard_msgs in
#eval ((-3 / 2 : QRat).floor, (-3 / 2 : QRat).ceil, (5 / 2 : QRat).floor, (5 / 2 : QRat).ceil)

/-- info: 1/10 -/
#guard_msgs in
#eval QRat.abs (1 / 5 - 3 / 10)

example : (1 / 2 : QRat) + 1 / 2 = 1 := by decide
example : (1 / 128 : QRat) ≤ 900000 / 1000000 := by decide
example : (45 / 90 : QRat) = 1 / 2 := by decide
-- `qring` closes rational identities by normalising to an integer identity
example (lo hi : QRat) : (lo + hi) / 2 - lo = (hi - lo) / 2 := by qring
example (a b : QRat) : (a + b) * (a - b) = a * a - b * b := by qring

/-! ### Axiom guards (whitespace-lax so they do not depend on line wrapping) -/

/-- info: 'TDLean.Core.QRat.den_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.den_pos

/-- info: 'TDLean.Core.QRat.den_pos_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.den_pos_int

/-- info: 'TDLean.Core.QRat.den_ne_zero_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.den_ne_zero_int

/-- info: 'TDLean.Core.QRat.ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ext

/-- info: 'TDLean.Core.QRat.den_dvd_of_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.den_dvd_of_cross

/-- info: 'TDLean.Core.QRat.eq_of_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_of_cross

/-- info: 'TDLean.Core.QRat.eq_iff_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_iff_cross

/-- info: 'TDLean.Core.QRat.natAbs_ediv_of_dvd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natAbs_ediv_of_dvd

/-- info: 'TDLean.Core.QRat.gcd_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.gcd_pos

/-- info: 'TDLean.Core.QRat.div_gcd_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_gcd_ne_zero

/-- info: 'TDLean.Core.QRat.normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.normalize

/-- info: 'TDLean.Core.QRat.normalize_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.normalize_cross

/-- info: 'TDLean.Core.QRat.Frac.d_pos_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.d_pos_int

/-- info: 'TDLean.Core.QRat.Frac.d_ne_zero_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.d_ne_zero_int

/-- info: 'TDLean.Core.QRat.Frac.R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.R

/-- info: 'TDLean.Core.QRat.Frac.Le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.Le

/-- info: 'TDLean.Core.QRat.Frac.Lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.Lt

/-- info: 'TDLean.Core.QRat.Frac.R.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.R.refl

/-- info: 'TDLean.Core.QRat.Frac.R.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.R.symm

/-- info: 'TDLean.Core.QRat.Frac.R.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.R.trans

/-- info: 'TDLean.Core.QRat.Frac.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.add

/-- info: 'TDLean.Core.QRat.Frac.mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.mul

/-- info: 'TDLean.Core.QRat.Frac.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.neg

/-- info: 'TDLean.Core.QRat.Frac.abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.abs

/-- info: 'TDLean.Core.QRat.Frac.add_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.add_congr

/-- info: 'TDLean.Core.QRat.Frac.mul_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.mul_congr

/-- info: 'TDLean.Core.QRat.Frac.neg_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.neg_congr

/-- info: 'TDLean.Core.QRat.Frac.abs_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.abs_congr

/-- info: 'TDLean.Core.QRat.Frac.le_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.le_congr

/-- info: 'TDLean.Core.QRat.Frac.lt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.lt_congr

/-- info: 'TDLean.Core.QRat.toFrac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.toFrac

/-- info: 'TDLean.Core.QRat.Frac.norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.norm

/-- info: 'TDLean.Core.QRat.Frac.norm_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.norm_R

/-- info: 'TDLean.Core.QRat.Frac.norm_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.norm_congr

/-- info: 'TDLean.Core.QRat.norm_toFrac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_toFrac

/-- info: 'TDLean.Core.QRat.Frac.norm_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.Frac.norm_eq_iff

/-- info: 'TDLean.Core.QRat.eq_iff_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_iff_R

/-- info: 'TDLean.Core.QRat.ofInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt

/-- info: 'TDLean.Core.QRat.ofInt_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_num

/-- info: 'TDLean.Core.QRat.ofInt_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_den

/-- info: 'TDLean.Core.QRat.intCast_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.intCast_def

/-- info: 'TDLean.Core.QRat.natCast_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_def

/-- info: 'TDLean.Core.QRat.ofNat_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofNat_def

/-- info: 'TDLean.Core.QRat.ofNat_eq_natCast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofNat_eq_natCast

/-- info: 'TDLean.Core.QRat.zero_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.zero_num

/-- info: 'TDLean.Core.QRat.zero_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.zero_den

/-- info: 'TDLean.Core.QRat.one_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.one_num

/-- info: 'TDLean.Core.QRat.one_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.one_den

/-- info: 'TDLean.Core.QRat.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add

/-- info: 'TDLean.Core.QRat.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul

/-- info: 'TDLean.Core.QRat.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg

/-- info: 'TDLean.Core.QRat.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv

/-- info: 'TDLean.Core.QRat.pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow

/-- info: 'TDLean.Core.QRat.abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs

/-- info: 'TDLean.Core.QRat.add_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_def

/-- info: 'TDLean.Core.QRat.mul_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_def

/-- info: 'TDLean.Core.QRat.sub_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_def

/-- info: 'TDLean.Core.QRat.div_def' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_def

/-- info: 'TDLean.Core.QRat.neg_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_num

/-- info: 'TDLean.Core.QRat.neg_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_den

/-- info: 'TDLean.Core.QRat.abs_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_num

/-- info: 'TDLean.Core.QRat.abs_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_den

/-- info: 'TDLean.Core.QRat.neg_toFrac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_toFrac

/-- info: 'TDLean.Core.QRat.abs_toFrac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_toFrac

/-- info: 'TDLean.Core.QRat.pow_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow_zero

/-- info: 'TDLean.Core.QRat.pow_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow_succ

/-- info: 'TDLean.Core.QRat.norm_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_add_left

/-- info: 'TDLean.Core.QRat.norm_add_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_add_right

/-- info: 'TDLean.Core.QRat.norm_mul_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_mul_left

/-- info: 'TDLean.Core.QRat.norm_mul_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_mul_right

/-- info: 'TDLean.Core.QRat.neg_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_norm

/-- info: 'TDLean.Core.QRat.abs_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_norm

/-- info: 'TDLean.Core.QRat.add_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_comm

/-- info: 'TDLean.Core.QRat.add_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_assoc

/-- info: 'TDLean.Core.QRat.zero_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.zero_add

/-- info: 'TDLean.Core.QRat.add_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_zero

/-- info: 'TDLean.Core.QRat.add_neg_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_neg_cancel

/-- info: 'TDLean.Core.QRat.neg_add_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_add_cancel

/-- info: 'TDLean.Core.QRat.sub_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_self

/-- info: 'TDLean.Core.QRat.mul_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_comm

/-- info: 'TDLean.Core.QRat.mul_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_assoc

/-- info: 'TDLean.Core.QRat.one_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.one_mul

/-- info: 'TDLean.Core.QRat.mul_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_one

/-- info: 'TDLean.Core.QRat.zero_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.zero_mul

/-- info: 'TDLean.Core.QRat.mul_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_zero

/-- info: 'TDLean.Core.QRat.mul_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_add

/-- info: 'TDLean.Core.QRat.add_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_mul

/-- info: 'TDLean.Core.QRat.neg_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_neg

/-- info: 'TDLean.Core.QRat.neg_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_zero

/-- info: 'TDLean.Core.QRat.neg_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_add

/-- info: 'TDLean.Core.QRat.neg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_mul

/-- info: 'TDLean.Core.QRat.mul_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_neg

/-- info: 'TDLean.Core.QRat.neg_one_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_one_mul

/-- info: 'TDLean.Core.QRat.add_left_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_left_comm

/-- info: 'TDLean.Core.QRat.add_right_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_right_comm

/-- info: 'TDLean.Core.QRat.mul_left_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_left_comm

/-- info: 'TDLean.Core.QRat.sub_add_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_add_cancel

/-- info: 'TDLean.Core.QRat.add_sub_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_sub_cancel

/-- info: 'TDLean.Core.QRat.sub_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_zero

/-- info: 'TDLean.Core.QRat.zero_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.zero_sub

/-- info: 'TDLean.Core.QRat.neg_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_sub

/-- info: 'TDLean.Core.QRat.mul_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_sub

/-- info: 'TDLean.Core.QRat.sub_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_mul

/-- info: 'TDLean.Core.QRat.add_left_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_left_cancel

/-- info: 'TDLean.Core.QRat.add_right_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_right_cancel

/-- info: 'TDLean.Core.QRat.eq_of_sub_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_of_sub_eq_zero

/-- info: 'TDLean.Core.QRat.sub_eq_zero_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_eq_zero_of_eq

/-- info: 'TDLean.Core.QRat.sub_eq_iff_eq_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_eq_iff_eq_add

/-- info: 'TDLean.Core.QRat.two_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.two_mul

/-- info: 'TDLean.Core.QRat.eq_zero_iff_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_zero_iff_num

/-- info: 'TDLean.Core.QRat.inv_of_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_of_neg

/-- info: 'TDLean.Core.QRat.inv_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_of_pos

/-- info: 'TDLean.Core.QRat.inv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_zero

/-- info: 'TDLean.Core.QRat.mul_inv_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_inv_cancel

/-- info: 'TDLean.Core.QRat.inv_mul_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_mul_cancel

/-- info: 'TDLean.Core.QRat.div_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_self

/-- info: 'TDLean.Core.QRat.div_mul_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_mul_cancel

/-- info: 'TDLean.Core.QRat.mul_div_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_div_cancel

/-- info: 'TDLean.Core.QRat.eq_div_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_div_iff

/-- info: 'TDLean.Core.QRat.div_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_eq_iff

/-- info: 'TDLean.Core.QRat.mul_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_eq_zero

/-- info: 'TDLean.Core.QRat.mul_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_ne_zero

/-- info: 'TDLean.Core.QRat.inv_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_ne_zero

/-- info: 'TDLean.Core.QRat.mul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_inv

/-- info: 'TDLean.Core.QRat.div_add_div_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_add_div_same

/-- info: 'TDLean.Core.QRat.mul_div_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_div_assoc

/-- info: 'TDLean.Core.QRat.div_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_div

/-- info: 'TDLean.Core.QRat.le_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_def

/-- info: 'TDLean.Core.QRat.lt_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_def

/-- info: 'TDLean.Core.QRat.decLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.decLe

/-- info: 'TDLean.Core.QRat.decLt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.decLt

/-- info: 'TDLean.Core.QRat.norm_le_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_le_norm

/-- info: 'TDLean.Core.QRat.norm_lt_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.norm_lt_norm

/-- info: 'TDLean.Core.QRat.le_norm_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_norm_iff

/-- info: 'TDLean.Core.QRat.lt_norm_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_norm_iff

/-- info: 'TDLean.Core.QRat.le_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_refl

/-- info: 'TDLean.Core.QRat.lt_irrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_irrefl

/-- info: 'TDLean.Core.QRat.le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_of_lt

/-- info: 'TDLean.Core.QRat.le_of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_of_eq

/-- info: 'TDLean.Core.QRat.not_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.not_le

/-- info: 'TDLean.Core.QRat.not_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.not_lt

/-- info: 'TDLean.Core.QRat.le_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_total

/-- info: 'TDLean.Core.QRat.le_antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_antisymm

/-- info: 'TDLean.Core.QRat.le_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_trans

/-- info: 'TDLean.Core.QRat.lt_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_of_lt_of_le

/-- info: 'TDLean.Core.QRat.lt_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_of_le_of_lt

/-- info: 'TDLean.Core.QRat.lt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_trans

/-- info: 'TDLean.Core.QRat.ne_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ne_of_lt

/-- info: 'TDLean.Core.QRat.ne_of_gt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ne_of_gt

/-- info: 'TDLean.Core.QRat.lt_or_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_or_le

/-- info: 'TDLean.Core.QRat.le_or_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_or_lt

/-- info: 'TDLean.Core.QRat.lt_trichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_trichotomy

/-- info: 'TDLean.Core.QRat.lt_iff_le_not_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_iff_le_not_le

/-- info: 'TDLean.Core.QRat.lt_iff_le_and_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_iff_le_and_ne

/-- info: 'TDLean.Core.QRat.add_le_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_le_add_left

/-- info: 'TDLean.Core.QRat.add_lt_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add_left

/-- info: 'TDLean.Core.QRat.add_le_add_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_le_add_right

/-- info: 'TDLean.Core.QRat.add_lt_add_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add_right

/-- info: 'TDLean.Core.QRat.add_le_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_le_add

/-- info: 'TDLean.Core.QRat.add_lt_add_of_lt_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add_of_lt_of_le

/-- info: 'TDLean.Core.QRat.add_lt_add_of_le_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add_of_le_of_lt

/-- info: 'TDLean.Core.QRat.add_lt_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add

/-- info: 'TDLean.Core.QRat.le_of_add_le_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_of_add_le_add_left

/-- info: 'TDLean.Core.QRat.lt_of_add_lt_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_of_add_lt_add_left

/-- info: 'TDLean.Core.QRat.add_le_add_iff_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_le_add_iff_left

/-- info: 'TDLean.Core.QRat.add_lt_add_iff_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add_iff_left

/-- info: 'TDLean.Core.QRat.add_le_add_iff_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_le_add_iff_right

/-- info: 'TDLean.Core.QRat.add_lt_add_iff_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_lt_add_iff_right

/-- info: 'TDLean.Core.QRat.sub_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_nonneg

/-- info: 'TDLean.Core.QRat.sub_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_pos

/-- info: 'TDLean.Core.QRat.sub_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_nonpos

/-- info: 'TDLean.Core.QRat.sub_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.sub_neg

/-- info: 'TDLean.Core.QRat.neg_le_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_le_neg

/-- info: 'TDLean.Core.QRat.neg_lt_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_lt_neg

/-- info: 'TDLean.Core.QRat.nonneg_iff_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.nonneg_iff_num

/-- info: 'TDLean.Core.QRat.pos_iff_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pos_iff_num

/-- info: 'TDLean.Core.QRat.nonpos_iff_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.nonpos_iff_num

/-- info: 'TDLean.Core.QRat.neg_iff_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_iff_num

/-- info: 'TDLean.Core.QRat.mul_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_nonneg

/-- info: 'TDLean.Core.QRat.mul_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_pos

/-- info: 'TDLean.Core.QRat.mul_le_mul_of_nonneg_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_le_mul_of_nonneg_left

/-- info: 'TDLean.Core.QRat.mul_le_mul_of_nonneg_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_le_mul_of_nonneg_right

/-- info: 'TDLean.Core.QRat.mul_lt_mul_of_pos_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_lt_mul_of_pos_left

/-- info: 'TDLean.Core.QRat.mul_lt_mul_of_pos_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_lt_mul_of_pos_right

/-- info: 'TDLean.Core.QRat.inv_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_pos

/-- info: 'TDLean.Core.QRat.inv_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_nonneg

/-- info: 'TDLean.Core.QRat.div_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_pos

/-- info: 'TDLean.Core.QRat.div_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_nonneg

/-- info: 'TDLean.Core.QRat.inv_lt_inv_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_lt_inv_of_lt

/-- info: 'TDLean.Core.QRat.inv_le_inv_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_le_inv_of_le

/-- info: 'TDLean.Core.QRat.one_div_lt_one_div_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.one_div_lt_one_div_of_lt

/-- info: 'TDLean.Core.QRat.div_lt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.div_lt_one

/-- info: 'TDLean.Core.QRat.abs_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_nonneg

/-- info: 'TDLean.Core.QRat.abs_of_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_of_nonneg

/-- info: 'TDLean.Core.QRat.abs_of_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_of_nonpos

/-- info: 'TDLean.Core.QRat.abs_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_neg

/-- info: 'TDLean.Core.QRat.abs_sub_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_sub_comm

/-- info: 'TDLean.Core.QRat.abs_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_mul

/-- info: 'TDLean.Core.QRat.le_abs_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_abs_self

/-- info: 'TDLean.Core.QRat.neg_abs_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.neg_abs_le

/-- info: 'TDLean.Core.QRat.abs_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_add_le

/-- info: 'TDLean.Core.QRat.abs_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.abs_le_of

/-- info: 'TDLean.Core.QRat.ofInt_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_add

/-- info: 'TDLean.Core.QRat.ofInt_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_mul

/-- info: 'TDLean.Core.QRat.ofInt_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_neg

/-- info: 'TDLean.Core.QRat.ofInt_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_sub

/-- info: 'TDLean.Core.QRat.ofInt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_le

/-- info: 'TDLean.Core.QRat.ofInt_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_lt

/-- info: 'TDLean.Core.QRat.ofInt_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_inj

/-- info: 'TDLean.Core.QRat.natCast_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_add

/-- info: 'TDLean.Core.QRat.natCast_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_mul

/-- info: 'TDLean.Core.QRat.natCast_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_succ

/-- info: 'TDLean.Core.QRat.natCast_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_le

/-- info: 'TDLean.Core.QRat.natCast_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_lt

/-- info: 'TDLean.Core.QRat.natCast_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_nonneg

/-- info: 'TDLean.Core.QRat.intCast_natCast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.intCast_natCast

/-- info: 'TDLean.Core.QRat.pow_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow_nonneg

/-- info: 'TDLean.Core.QRat.pow_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow_pos

/-- info: 'TDLean.Core.QRat.one_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.one_pow

/-- info: 'TDLean.Core.QRat.mul_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.mul_pow

/-- info: 'TDLean.Core.QRat.pow_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow_add

/-- info: 'TDLean.Core.QRat.ofInt_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofInt_pow

/-- info: 'TDLean.Core.QRat.pow_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.pow_ne_zero

/-- info: 'TDLean.Core.QRat.max_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.max_def

/-- info: 'TDLean.Core.QRat.min_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.min_def

/-- info: 'TDLean.Core.QRat.le_max_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_max_left

/-- info: 'TDLean.Core.QRat.le_max_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_max_right

/-- info: 'TDLean.Core.QRat.max_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.max_le

/-- info: 'TDLean.Core.QRat.min_le_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.min_le_left

/-- info: 'TDLean.Core.QRat.min_le_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.min_le_right

/-- info: 'TDLean.Core.QRat.le_min' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_min

/-- info: 'TDLean.Core.QRat.floor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.floor

/-- info: 'TDLean.Core.QRat.ceil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ceil

/-- info: 'TDLean.Core.QRat.floor_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.floor_le

/-- info: 'TDLean.Core.QRat.lt_floor_add_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.lt_floor_add_one

/-- info: 'TDLean.Core.QRat.le_ceil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.le_ceil

/-- info: 'TDLean.Core.QRat.ceil_sub_one_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ceil_sub_one_lt

/-- info: 'TDLean.Core.QRat.exists_nat_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.exists_nat_gt

/-- info: 'TDLean.Core.QRat.one_div_natCast_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.one_div_natCast_succ

/-- info: 'TDLean.Core.QRat.exists_nat_one_div_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.exists_nat_one_div_lt

/-- info: 'TDLean.Core.QRat.eq_half_of_add_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_half_of_add_self

/-- info: 'TDLean.Core.QRat.add_self_of_eq_one_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.add_self_of_eq_one_sub

/-- info: 'TDLean.Core.QRat.eq_half_of_eq_one_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_half_of_eq_one_sub

/-- info: 'TDLean.Core.QRat.eq_half_of_two_mul_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.eq_half_of_two_mul_sub_one

/-- info: 'TDLean.Core.QRat.ofNat_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofNat_num

/-- info: 'TDLean.Core.QRat.ofNat_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.ofNat_den

/-- info: 'TDLean.Core.QRat.natCast_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_num

/-- info: 'TDLean.Core.QRat.natCast_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_den

/-- info: 'TDLean.Core.QRat.intCast_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.intCast_num

/-- info: 'TDLean.Core.QRat.intCast_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.intCast_den

/-- info: 'TDLean.Core.QRat.natCast_ofNat_int' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.natCast_ofNat_int

/-- info: 'TDLean.Core.QRat.inv_two_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_two_num

/-- info: 'TDLean.Core.QRat.inv_two_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_two_den

/-- info: 'TDLean.Core.QRat.inv_three_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_three_num

/-- info: 'TDLean.Core.QRat.inv_three_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_three_den

/-- info: 'TDLean.Core.QRat.inv_four_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_four_num

/-- info: 'TDLean.Core.QRat.inv_four_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_four_den

/-- info: 'TDLean.Core.QRat.inv_ten_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_ten_num

/-- info: 'TDLean.Core.QRat.inv_ten_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.QRat.inv_ten_den

