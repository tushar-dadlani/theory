/-
  TDLean.Audit.ConstructiveWave801 -- axiom guards for: under RH, a Laguerre inequality on the critical line with an explicit constant, and simple zeros of xi' where xi is apart from 0 (consequences of RH; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLaguerre

/-! ### W801

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.far_mixed_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_mixed_deriv

/-- info: 'TDLean.Constructive.Cx.xi_mixed_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_mixed_deriv

/-- info: 'TDLean.Constructive.Cx.mixed_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mixed_respects

/-- info: 'TDLean.Constructive.Cx.xi_mixed_wline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_mixed_wline

/-- info: 'TDLean.Constructive.Cx.xi_mixed_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_mixed_line

/-- info: 'TDLean.Constructive.Cx.shift_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_back

/-- info: 'TDLean.Constructive.Cx.rh_laguerre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_laguerre

/-- info: 'TDLean.Constructive.Cx.rh_laguerre_crit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_laguerre_crit

/-- info: 'TDLean.Constructive.Cx.rh_xidd_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xidd_apart
