/-
  TDLean.Audit.ConstructiveWave568 -- axiom guards for: W568: the Stirling remainder, sharply.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirSharp

/-! ### W568: the Stirling remainder, sharply

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.spth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spth

/-- info: 'TDLean.Constructive.Cx.sG_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sG_deriv

/-- info: 'TDLean.Constructive.Cx.intI_sg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_sg

/-- info: 'TDLean.Constructive.Cx.intI_sW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_sW

/-- info: 'TDLean.Constructive.Cx.rS_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_int

/-- info: 'TDLean.Constructive.Cx.rS_im_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_im_sharp

/-- info: 'TDLean.Constructive.Cx.rS_re_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_re_sharp

/-- info: 'TDLean.Constructive.Cx.rS_norm_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_norm_sharp

