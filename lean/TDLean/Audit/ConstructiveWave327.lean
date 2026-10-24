/-
  TDLean.Audit.ConstructiveWave327 -- axiom guards for: Constructive ladder -- W327: EF9c, the low box, mirror images and reflected sides.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFBlocks3

/-! ### Constructive ladder -- W327: EF9c, the low box, mirror images and reflected sides

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.vint_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vint_conj

/-- info: 'TDLean.Constructive.Cx.low_hlf_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_hlf_bd

/-- info: 'TDLean.Constructive.Cx.hlf_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlf_conj
