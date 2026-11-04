/-
  TDLean.Audit.ConstructiveWave726 -- axiom guards for: the polynomial Poisson-Jensen bound along a side (sharp Turing sides 9) (W726).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPJInt

/-! ### W726

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ucOn_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucOn_congr

/-- info: 'TDLean.Constructive.Cx.lS_diff_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_diff_poly

/-- info: 'TDLean.Constructive.Cx.sumP_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumP_ucOn

/-- info: 'TDLean.Constructive.Cx.normSq_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_inv_le

/-- info: 'TDLean.Constructive.Cx.int_sumP_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_sumP_ge

/-- info: 'TDLean.Constructive.Cx.pj_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pj_int
