/-
  TDLean.Audit.ConstructiveWave391 -- axiom guards for: Constructive ladder -- W391: rounding to the chain's centres, the cover above height 3.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaCover

/-! ### Constructive ladder -- W391: rounding to the chain's centres, the cover above height 3

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.iterK_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iterK_mono

/-- info: 'TDLean.Constructive.Cx.nfl_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nfl_spec

/-- info: 'TDLean.Constructive.Cx.round_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.round_lo

/-- info: 'TDLean.Constructive.Cx.round_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.round_hi

/-- info: 'TDLean.Constructive.Cx.chain_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_upper

