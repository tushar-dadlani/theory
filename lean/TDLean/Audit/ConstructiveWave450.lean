/-
  TDLean.Audit.ConstructiveWave450 -- axiom guards for: W450 (Hardy G2): Fubini on a rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFubini

/-! ### W450 (Hardy G2): Fubini on a rectangle

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_RS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_RS

/-- info: 'TDLean.Constructive.Cx.dsum_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_swap

/-- info: 'TDLean.Constructive.Cx.riem_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.riem_close

/-- info: 'TDLean.Constructive.Cx.fubini_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fubini_rect

