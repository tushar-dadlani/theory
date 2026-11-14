/-
  TDLean.Audit.ConstructiveWave805 -- axiom guards for: convexity of |xi|^2 in Re w on a window gives the sign on the window, hence zeros on the line there (a criterion with a hypothesis; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSignConv

/-! ### W805

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.XiConvW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiConvW

/-- info: 'TDLean.Constructive.Cx.conv_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_sign

/-- info: 'TDLean.Constructive.Cx.conv_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_online
