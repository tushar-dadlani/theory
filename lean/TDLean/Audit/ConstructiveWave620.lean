/-
  TDLean.Audit.ConstructiveWave620 -- axiom guards for: xi = G zeta(2w) pointwise and the log split (W620).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiSplit

/-! ### xi = G zeta(2w) pointwise and the log split (W620)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.logC_mul_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.logC_mul_low

/-- info: 'TDLean.Constructive.Cx.xi_split_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_split_pt

/-- info: 'TDLean.Constructive.Cx.xi_normSq_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_normSq_split

/-- info: 'TDLean.Constructive.Cx.xi_logsplit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_logsplit

/-- info: 'TDLean.Constructive.Cx.sideUs_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_split

