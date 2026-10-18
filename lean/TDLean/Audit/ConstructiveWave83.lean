/-
  TDLean.Audit.ConstructiveWave83 -- axiom guards for: Constructive ladder --
  the derivative of a holomorphic function is holomorphic.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoloDeriv

/-! ### Constructive ladder -- `‖aₙ‖ρⁿ ≤ 4B`; `F = S`, `F' = S'`; `F'` has the derivative `S''`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qpw_respects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_respects

/-- info: 'TDLean.Constructive.Cx.qpw_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_inv

/-- info: 'TDLean.Constructive.Cx.tcoef_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_bound

/-- info: 'TDLean.Constructive.Cx.tcoef_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_rho

/-- info: 'TDLean.Constructive.Cx.esum_psumN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_psumN

/-- info: 'TDLean.Constructive.Cx.hu4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hu4

/-- info: 'TDLean.Constructive.Cx.F_eq_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_eq_S

/-- info: 'TDLean.Constructive.Cx.hz48' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hz48

/-- info: 'TDLean.Constructive.Cx.shift8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift8

/-- info: 'TDLean.Constructive.Cx.DB_of_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DB_of_small

/-- info: 'TDLean.Constructive.Cx.Fd_eq_Sd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fd_eq_Sd

/-- info: 'TDLean.Constructive.Cx.hj2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hj2

/-- info: 'TDLean.Constructive.Cx.h8d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h8d

/-- info: 'TDLean.Constructive.Cx.holo_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_deriv
