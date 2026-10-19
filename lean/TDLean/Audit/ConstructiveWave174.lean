/-
  TDLean.Audit.ConstructiveWave174 -- axiom guards for: Constructive ladder --
  the winding kernel around a real point, Lipschitz in the centre, integrality away from the boundary

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindPt

/-- info: 'TDLean.Constructive.Cx.wsub1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsub1

/-- info: 'TDLean.Constructive.Cx.wsub2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsub2

/-- info: 'TDLean.Constructive.Cx.wsub0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsub0

/-- info: 'TDLean.Constructive.Cx.wkn_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_respects

/-- info: 'TDLean.Constructive.Cx.wkn_ctr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_ctr

/-- info: 'TDLean.Constructive.Cx.wkn_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_inv

/-- info: 'TDLean.Constructive.Cx.wkn_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_ucs

/-- info: 'TDLean.Constructive.Cx.wkn_center_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkn_center_lip

/-- info: 'TDLean.Constructive.Cx.wint_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wint_lip

/-- info: 'TDLean.Constructive.Cx.sideA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideA

/-- info: 'TDLean.Constructive.Cx.cI_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cI_ofR

/-- info: 'TDLean.Constructive.Cx.side_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_exp

/-- info: 'TDLean.Constructive.Cx.hp_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_step

/-- info: 'TDLean.Constructive.Cx.vp_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_step

/-- info: 'TDLean.Constructive.Cx.far_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_low

/-- info: 'TDLean.Constructive.Cx.far_wkn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_wkn

/-- info: 'TDLean.Constructive.Cx.pb_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_norm

/-- info: 'TDLean.Constructive.Cx.wside_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wside_h

/-- info: 'TDLean.Constructive.Cx.wside_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wside_v

/-- info: 'TDLean.Constructive.Cx.wint_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wint_int
