/-
  TDLean.Audit.ConstructiveWave804 -- axiom guards for: the sign criterion on one window of heights: if Re(xi' conj xi) >= 0 on 1/4 <= Re w <= 5/4 in a window, every zero of xi in the window is on the critical line (a criterion with a hypothesis; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSignWindow

/-! ### W804

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.XiSignW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiSignW

/-- info: 'TDLean.Constructive.Cx.sw_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_line

/-- info: 'TDLean.Constructive.Cx.sw_zero_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_zero_left

/-- info: 'TDLean.Constructive.Cx.sw_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_seg

/-- info: 'TDLean.Constructive.Cx.chain_of_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_of_seg

/-- info: 'TDLean.Constructive.Cx.sw_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_nozero

/-- info: 'TDLean.Constructive.Cx.sw_nozero_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_nozero_right

/-- info: 'TDLean.Constructive.Cx.sw_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_refl

/-- info: 'TDLean.Constructive.Cx.sw_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_online
