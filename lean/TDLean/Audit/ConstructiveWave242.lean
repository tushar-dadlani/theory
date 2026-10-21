/-
  TDLean.Audit.ConstructiveWave242 -- axiom guards for: Constructive ladder --
  size of the zeta lower bound

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxASize

/-- info: 'TDLean.Constructive.Cx.PolyB.pow_mono_e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.pow_mono_e

/-- info: 'TDLean.Constructive.Cx.PolyB.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.mono

/-- info: 'TDLean.Constructive.Cx.PolyB.const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.const

/-- info: 'TDLean.Constructive.Cx.PolyB.lin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.lin

/-- info: 'TDLean.Constructive.Cx.PolyB.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.add

/-- info: 'TDLean.Constructive.Cx.PolyB.mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.mul

/-- info: 'TDLean.Constructive.Cx.PolyB.pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.pow

/-- info: 'TDLean.Constructive.Cx.pow_blen_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_blen_le

/-- info: 'TDLean.Constructive.Cx.ypow_blen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ypow_blen

/-- info: 'TDLean.Constructive.Cx.PolyB.blenPow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PolyB.blenPow

/-- info: 'TDLean.Constructive.Cx.pb_S' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_S

/-- info: 'TDLean.Constructive.Cx.pb_S1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_S1

/-- info: 'TDLean.Constructive.Cx.pb_emCB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_emCB

/-- info: 'TDLean.Constructive.Cx.pb_emK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_emK

/-- info: 'TDLean.Constructive.Cx.pb_zEB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_zEB

/-- info: 'TDLean.Constructive.Cx.pb_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_X

/-- info: 'TDLean.Constructive.Cx.pb_Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_Z

/-- info: 'TDLean.Constructive.Cx.pow_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_B

/-- info: 'TDLean.Constructive.Cx.pb_Y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_Y

/-- info: 'TDLean.Constructive.Cx.pb_A0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_A0

/-- info: 'TDLean.Constructive.Cx.pb_EL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_EL

/-- info: 'TDLean.Constructive.Cx.pb_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_C

/-- info: 'TDLean.Constructive.Cx.bpm_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpm_exp

/-- info: 'TDLean.Constructive.Cx.bpA_polyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA_polyB

/-- info: 'TDLean.Constructive.Cx.zA_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zA_le

/-- info: 'TDLean.Constructive.Cx.zeta_lowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lowP
