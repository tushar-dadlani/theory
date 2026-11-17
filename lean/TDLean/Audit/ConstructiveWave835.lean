/-
  TDLean.Audit.ConstructiveWave835 -- axiom guards for: the 1/ζ size rung of the ladder (ZetaInvRung, qladder_iff_zetaInv); Move 8

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuasiZetaInv

/-! ### W835

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZetaInvRung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZetaInvRung

/-- info: 'TDLean.Constructive.Cx.zfhpU_zetaInv1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhpU_zetaInv1

/-- info: 'TDLean.Constructive.Cx.zfhpU_zetaInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhpU_zetaInv

/-- info: 'TDLean.Constructive.Cx.zi_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zi_far

/-- info: 'TDLean.Constructive.Cx.zetaInv_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaInv_zfhp

/-- info: 'TDLean.Constructive.Cx.qladder_of_zetaInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_of_zetaInv

/-- info: 'TDLean.Constructive.Cx.qladder_iff_zetaInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qladder_iff_zetaInv
