/-
  TDLean.Audit.ConstructiveWave657 -- axiom guards for: the budget loop closed logarithmically, m = 2·blen(a+b) + 10
  (W657).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFDegree
import TDLean.Constructive.CxTuringFar

/-! ### the logarithmic budget (W657)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.log_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_pow

/-- info: 'TDLean.Constructive.Cx.bpm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpm_le

/-- info: 'TDLean.Constructive.Cx.bp_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_lin

/-- info: 'TDLean.Constructive.Cx.bpA_polyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA_polyB

/-- info: 'TDLean.Constructive.Cx.zeta_logint_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_log

/-- info: 'TDLean.Constructive.Cx.turing_certify_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far

/-! The new exponent of the budget polynomial, evaluated by the kernel (was 1226753207648963940 before W657). -/
open TDLean.Constructive Cx in
example : (bpA_polyB (zK 7)).e = 785220 := by decide
