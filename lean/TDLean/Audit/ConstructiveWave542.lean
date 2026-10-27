/-
  TDLean.Audit.ConstructiveWave542 -- axiom guards for: W542: the lower bound int|Re F_K| >= c(x0 y0^2 (q-p) - 8 sum|x| (sum|y|)^2) - eps(q-p) (Selberg L4b).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLowInt

/-! ### W542: the lower bound int|Re F_K| >= c(x0 y0^2 (q-p) - 8 sum|x| (sum|y|)^2) - eps(q-p) (Selberg L4b)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uci_absre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_absre

/-- info: 'TDLean.Constructive.Cx.uci_nrm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_nrm

/-- info: 'TDLean.Constructive.Cx.nrm_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nrm_lb

/-- info: 'TDLean.Constructive.Cx.norm_int_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_int_le

/-- info: 'TDLean.Constructive.Cx.low_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_int

