/-
  TDLean.Audit.ConstructiveWave1398 -- axiom guards for: W1398: truncating the theta integral of Lambda mod 5.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamTrunc

/-! ### W1398: truncating the theta integral of Lambda mod 5

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_neg_l4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_l4

/-- info: 'TDLean.Constructive.Cx.hT_eq4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hT_eq4

/-- info: 'TDLean.Constructive.Cx.re_thL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_thL

/-- info: 'TDLean.Constructive.Cx.thL_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thL_term

/-- info: 'TDLean.Constructive.Cx.thL_term2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thL_term2

/-- info: 'TDLean.Constructive.Cx.tail_exp_mL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_mL

/-- info: 'TDLean.Constructive.Cx.tail_exp_uL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_uL

/-- info: 'TDLean.Constructive.Cx.IvL_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvL_far

/-- info: 'TDLean.Constructive.Cx.gL_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gL_split

/-- info: 'TDLean.Constructive.Cx.IvL_trunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvL_trunc

