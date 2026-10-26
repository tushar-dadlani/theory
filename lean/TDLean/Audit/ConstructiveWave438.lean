/-
  TDLean.Audit.ConstructiveWave438 -- axiom guards for: W438 holomorphic functions off model roots.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoloPt

/-! ### W438 holomorphic functions off model roots

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hB_okG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hB_okG

/-- info: 'TDLean.Constructive.Cx.hlam_okG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlam_okG

/-- info: 'TDLean.Constructive.Cx.holo_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_pt

