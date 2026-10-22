/-
  TDLean.Audit.PureRealWave8 -- axiom guards for: axiom-free reals, R8: the bridge from TDLean.PureReal
  to TDLean.Constructive (equality and order the same relations, toR/ofR inverse up to equality,
  toR a homomorphism, exp and e agree by uniqueness of the flow). propext and Quot.sound enter here;
  never Classical.choice.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Bridge

/-! ### R8: the PureReal ↔ Constructive bridge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.PureBridge.zInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt

/-- info: 'TDLean.Constructive.PureBridge.zOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zOf

/-- info: 'TDLean.Constructive.PureBridge.zInt_zOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_zOf

/-- info: 'TDLean.Constructive.PureBridge.zInt_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_eqv

/-- info: 'TDLean.Constructive.PureBridge.zInt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_le

/-- info: 'TDLean.Constructive.PureBridge.zInt_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_add

/-- info: 'TDLean.Constructive.PureBridge.zInt_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_neg

/-- info: 'TDLean.Constructive.PureBridge.zInt_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_mul

/-- info: 'TDLean.Constructive.PureBridge.zInt_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_ofNat

/-- info: 'TDLean.Constructive.PureBridge.zInt_absZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.zInt_absZ

/-- info: 'TDLean.Constructive.PureBridge.den_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.den_lt

/-- info: 'TDLean.Constructive.PureBridge.toQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ

/-- info: 'TDLean.Constructive.PureBridge.ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofQ

/-- info: 'TDLean.Constructive.PureBridge.toQ_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_num

/-- info: 'TDLean.Constructive.PureBridge.den_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.den_cast

/-- info: 'TDLean.Constructive.PureBridge.qeqv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.qeqv_iff

/-- info: 'TDLean.Constructive.PureBridge.qle_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.qle_iff

/-- info: 'TDLean.Constructive.PureBridge.padd_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.padd_num

/-- info: 'TDLean.Constructive.PureBridge.padd_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.padd_den

/-- info: 'TDLean.Constructive.PureBridge.pmul_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.pmul_num

/-- info: 'TDLean.Constructive.PureBridge.pmul_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.pmul_den

/-- info: 'TDLean.Constructive.PureBridge.pneg_num' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.pneg_num

/-- info: 'TDLean.Constructive.PureBridge.pneg_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.pneg_den

/-- info: 'TDLean.Constructive.PureBridge.toQ_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_add

/-- info: 'TDLean.Constructive.PureBridge.toQ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_mul

/-- info: 'TDLean.Constructive.PureBridge.toQ_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_neg

/-- info: 'TDLean.Constructive.PureBridge.toQ_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_abs

/-- info: 'TDLean.Constructive.PureBridge.toQ_invSucc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_invSucc

/-- info: 'TDLean.Constructive.PureBridge.toQ_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_one

/-- info: 'TDLean.Constructive.PureBridge.toQ_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toQ_ofQ

/-- info: 'TDLean.Constructive.PureBridge.abs_sub_toQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.abs_sub_toQ

/-- info: 'TDLean.Constructive.PureBridge.two_toQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.two_toQ

/-- info: 'TDLean.Constructive.PureBridge.toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR

/-- info: 'TDLean.Constructive.PureBridge.ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofR

/-- info: 'TDLean.Constructive.PureBridge.eqv_of_pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.eqv_of_pw

/-- info: 'TDLean.Constructive.PureBridge.eqv_iffR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.eqv_iffR

/-- info: 'TDLean.Constructive.PureBridge.le_iffR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.le_iffR

/-- info: 'TDLean.Constructive.PureBridge.toR_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_ofR

/-- info: 'TDLean.Constructive.PureBridge.ofR_toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofR_toR

/-- info: 'TDLean.Constructive.PureBridge.ofR_eqv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofR_eqv_iff

/-- info: 'TDLean.Constructive.PureBridge.ofR_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofR_respects

/-- info: 'TDLean.Constructive.PureBridge.toR_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_add

/-- info: 'TDLean.Constructive.PureBridge.toR_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_neg

/-- info: 'TDLean.Constructive.PureBridge.toR_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_abs

/-- info: 'TDLean.Constructive.PureBridge.toR_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_ofQ

/-- info: 'TDLean.Constructive.PureBridge.four_K_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.four_K_eqv

/-- info: 'TDLean.Constructive.PureBridge.mul_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.mul_reindex

/-- info: 'TDLean.Constructive.PureBridge.toR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_mul

/-- info: 'TDLean.Constructive.PureBridge.ofR_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofR_add

/-- info: 'TDLean.Constructive.PureBridge.pureExp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.pureExp

/-- info: 'TDLean.Constructive.PureBridge.toR_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_exp

/-- info: 'TDLean.Constructive.PureBridge.ofR_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.ofR_exp

/-- info: 'TDLean.Constructive.PureBridge.toR_e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.toR_e
