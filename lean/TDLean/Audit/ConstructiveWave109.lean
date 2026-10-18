/-
  TDLean.Audit.ConstructiveWave109 -- axiom guards for: Constructive ladder --
  Newman's contour identity.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanIdent

/-! ### Constructive ladder -- Newman's contour identity

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.in_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_ball

/-- info: 'TDLean.Constructive.Cx.in_pbox' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_pbox

/-- info: 'TDLean.Constructive.Cx.holo_nF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_nF

/-- info: 'TDLean.Constructive.Cx.holo_nFP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_nFP

/-- info: 'TDLean.Constructive.Cx.newman_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.newman_ident

/-- info: 'TDLean.Constructive.Cx.eN_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eN_one

/-- info: 'TDLean.Constructive.Cx.nF_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nF_one
