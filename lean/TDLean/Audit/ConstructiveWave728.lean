/-
  TDLean.Audit.ConstructiveWave728 -- axiom guards for: the ζ model centred on a Turing side (W728).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZModelC

/-! ### W728

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zpH_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpH_len

/-- info: 'TDLean.Constructive.Cx.zpH_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpH_lead

/-- info: 'TDLean.Constructive.Cx.zsamp_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsamp_s

/-- info: 'TDLean.Constructive.Cx.norm_Rω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_Rω

/-- info: 'TDLean.Constructive.Cx.re_Rω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_Rω

/-- info: 'TDLean.Constructive.Cx.im_Rω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_Rω

/-- info: 'TDLean.Constructive.Cx.zh_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zh_ge

/-- info: 'TDLean.Constructive.Cx.zh_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zh_abs

/-- info: 'TDLean.Constructive.Cx.zboxH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zboxH

/-- info: 'TDLean.Constructive.Cx.zmodelH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodelH

/-- info: 'TDLean.Constructive.Cx.zcentreH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcentreH

/-- info: 'TDLean.Constructive.Cx.zmodelH_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodelH_c0

/-- info: 'TDLean.Constructive.Cx.zmodelH_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodelH_up
