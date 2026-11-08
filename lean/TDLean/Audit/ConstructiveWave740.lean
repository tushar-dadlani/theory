/-
  TDLean.Audit.ConstructiveWave740 -- axiom guards for: L1, uniform RH with its rate as data (W740).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHUData3

/-! ### W740

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.findNat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.findNat

/-- info: 'TDLean.Constructive.Cx.apartData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apartData

/-- info: 'TDLean.Constructive.Cx.holo_localP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_localP

/-- info: 'TDLean.Constructive.Cx.rh_localP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_localP

/-- info: 'TDLean.Constructive.Cx.rh_localD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_localD

/-- info: 'TDLean.Constructive.Cx.rh_zfhpUD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_zfhpUD

/-- info: 'TDLean.Constructive.Cx.left_G_lowD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_G_lowD

/-- info: 'TDLean.Constructive.Cx.zfhp_rhUD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhp_rhUD

/-- info: 'TDLean.Constructive.Cx.rh_rhUD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_rhUD

/-- info: 'TDLean.Constructive.Cx.rhUD_rhU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhUD_rhU

/-- info: 'TDLean.Constructive.Cx.rh_iff_rhUD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_rhUD
