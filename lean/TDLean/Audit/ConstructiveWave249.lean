/-
  TDLean.Audit.ConstructiveWave249 -- axiom guards for: Constructive ladder --
  zeta times the Mobius series is 1 on Re s > 1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMuSeries

/-- info: 'TDLean.Constructive.Cx.cxInt_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cxInt_mul

/-- info: 'TDLean.Constructive.Cx.cxInt_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cxInt_add

/-- info: 'TDLean.Constructive.Cx.cxInt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cxInt_zero

/-- info: 'TDLean.Constructive.Cx.cxInt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cxInt_one

/-- info: 'TDLean.Constructive.Cx.cle'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cle'

/-- info: 'TDLean.Constructive.Cx.norm_cxInt_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cxInt_mu

/-- info: 'TDLean.Constructive.Cx.muT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.muT

/-- info: 'TDLean.Constructive.Cx.muT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.muT_dbound

/-- info: 'TDLean.Constructive.Cx.muSer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.muSer

/-- info: 'TDLean.Constructive.Cx.esum_cxInt_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_cxInt_shift

/-- info: 'TDLean.Constructive.Cx.dsum_pick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_pick

/-- info: 'TDLean.Constructive.Cx.dconv_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dconv_mu

/-- info: 'TDLean.Constructive.Cx.rpowNeg_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpowNeg_zero

/-- info: 'TDLean.Constructive.Cx.norm_cxInt_delta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cxInt_delta

/-- info: 'TDLean.Constructive.Cx.dconv_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dconv_dbound

/-- info: 'TDLean.Constructive.Cx.dsum_dconv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_dconv

/-- info: 'TDLean.Constructive.Cx.one_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_sub_one

/-- info: 'TDLean.Constructive.Cx.dLim_dconv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_dconv

/-- info: 'TDLean.Constructive.Cx.zeta_muSer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_muSer
