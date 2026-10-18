/-
  TDLean.Audit.ConstructiveWave94 -- axiom guards for: Constructive ladder --
  a zero-free rectangle with explicit data.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanApart

/-! ### Constructive ladder -- |1 + (s-1) eta(s)| >= 1/(K(T)+1) on |sigma - 1| <= delta(T), |t| <= T

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Q.gap_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.gap_lt

/-- info: 'TDLean.Constructive.R.gapLt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.gapLt

/-- info: 'TDLean.Constructive.Cx.rate_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rate_q

/-- info: 'TDLean.Constructive.Cx.div_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.div_out

/-- info: 'TDLean.Constructive.Cx.nrect_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nrect_pole

/-- info: 'TDLean.Constructive.Cx.nden_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nden_apart
