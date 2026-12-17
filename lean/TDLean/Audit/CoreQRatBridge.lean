/-
  TDLean.Audit.CoreQRatBridge -- axiom guards for `TDLean.NumberTheory.QRatBridge`, the bridge
  between `TDLean.Core.QRat` and Mathlib's `ℚ` (step 5). A bridge may use choice: Mathlib's
  field and order lemmas on `ℚ` do, so most of these guards record `Classical.choice`. The
  definitions `toRat` / `ofRat` themselves and the field-copy lemmas do not.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate module so that adding
  it does not re-elaborate the existing guards.
-/
import TDLean.NumberTheory.QRatBridge

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_ofRat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_ofRat

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_toRat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_toRat

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_num

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_den

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_injective

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_inj

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_injective

/-- info: 'TDLean.NumberTheory.QRatBridge.equiv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.equiv

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_eq_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_eq_div

/-- info: 'TDLean.NumberTheory.QRatBridge.den_ne_zero_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.den_ne_zero_rat

/-- info: 'TDLean.NumberTheory.QRatBridge.den_pos_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.den_pos_rat

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_normalize

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_norm

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_zero

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_one

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_ofInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_ofInt

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_intCast

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_natCast

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_ofNat

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_add

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_mul

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_neg

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_sub

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_inv

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_div

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_pow

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_le

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_lt

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_abs

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_max

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_min

/-- info: 'TDLean.NumberTheory.QRatBridge.toRat_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.toRat_floor

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_add

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_mul

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_neg

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_sub

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_inv

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_div

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_pow

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_zero

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_one

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_natCast

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_intCast

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_ofNat

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_le

/-- info: 'TDLean.NumberTheory.QRatBridge.ofRat_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ofRat_lt

/-- info: 'TDLean.NumberTheory.QRatBridge.ringEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.ringEquiv

/-- info: 'TDLean.NumberTheory.QRatBridge.orderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.QRatBridge.orderIso

