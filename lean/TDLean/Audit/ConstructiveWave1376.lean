/-
  TDLean.Audit.ConstructiveWave1376 -- axiom guards for: W1376: good lines for any holomorphic function: |G| >= 1/A and G'/G bounded.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGoodLine3

/-! ### W1376: good lines for any holomorphic function: |G| >= 1/A and G'/G bounded

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.affDc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.affDc

/-- info: 'TDLean.Constructive.Cx.sub0c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub0c

/-- info: 'TDLean.Constructive.Cx.norm_ofR_invc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofR_invc

/-- info: 'TDLean.Constructive.Cx.norm_le_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_four

/-- info: 'TDLean.Constructive.Cx.hcondH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcondH

/-- info: 'TDLean.Constructive.Cx.hGv_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hGv_der

/-- info: 'TDLean.Constructive.Cx.hm_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hm_line

/-- info: 'TDLean.Constructive.Cx.holo_logd_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_logd_line

