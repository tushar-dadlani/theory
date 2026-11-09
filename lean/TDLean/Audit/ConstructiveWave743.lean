/-
  TDLean.Audit.ConstructiveWave743 -- axiom guards for: A1 for xi on the whole band off the line, the delta form, and the sharp growth (W743).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiA1
import TDLean.Constructive.CxXiA1Sharp

/-! ### W743

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xi_near_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_near_half

/-- info: 'TDLean.Constructive.Cx.xi_far_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_low

/-- info: 'TDLean.Constructive.Cx.xi_lowD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_lowD

/-- info: 'TDLean.Constructive.Cx.xi_lowD_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_lowD_mirror

/-- info: 'TDLean.Constructive.Cx.xi_A1rightD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1rightD

/-- info: 'TDLean.Constructive.Cx.xi_A1leftD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1leftD

/-- info: 'TDLean.Constructive.Cx.xi_A1fullD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1fullD

/-- info: 'TDLean.Constructive.Cx.xi_A1fullRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1fullRH

/-- info: 'TDLean.Constructive.Cx.sLo3_le12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sLo3_le12

/-- info: 'TDLean.Constructive.Cx.xi_A1deltaRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1deltaRH

/-- info: 'TDLean.Constructive.Cx.gam_band_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_band_nsq

/-- info: 'TDLean.Constructive.Cx.xi_sharpD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpD

/-- info: 'TDLean.Constructive.Cx.xi_sharpRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpRH
