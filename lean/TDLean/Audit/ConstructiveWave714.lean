/-
  TDLean.Audit.ConstructiveWave714 -- axiom guards for: Selberg phase H6, positive proportion at every height (W714).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelFin4

/-! ### W714

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sel_pi_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_pi_approx

/-- info: 'TDLean.Constructive.Cx.sel_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_split

/-- info: 'TDLean.Constructive.Cx.sel_interp_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_interp_nat

/-- info: 'TDLean.Constructive.Cx.selberg_interp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_interp

/-- info: 'TDLean.Constructive.Cx.selberg_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_positive
