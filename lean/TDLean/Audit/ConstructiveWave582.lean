/-
  TDLean.Audit.ConstructiveWave582 -- axiom guards for: Constructive W582: the zeros below height 51.5 are simple.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRH51
import TDLean.Constructive.CxWindSimple

/-! ### Constructive W582: the zeros below height 51.5 are simple

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HoloR.subc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.subc

/-- info: 'TDLean.Constructive.Cx.low_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_inside

/-- info: 'TDLean.Constructive.Cx.norm_prodL_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_prodL_ge

/-- info: 'TDLean.Constructive.Cx.quot_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quot_ge

/-- info: 'TDLean.Constructive.Cx.simple_of_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_of_count

/-- info: 'TDLean.Constructive.Cx.simple_51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_51

/-- info: 'TDLean.Constructive.Cx.simple_51_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_51_first

