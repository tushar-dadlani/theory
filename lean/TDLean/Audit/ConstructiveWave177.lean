/-
  TDLean.Audit.ConstructiveWave177 -- axiom guards for: Constructive ladder --
  the Cauchy bound for the roots of a monic polynomial

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRootBd

/-- info: 'TDLean.Constructive.Cx.rbC_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rbC_nonneg

/-- info: 'TDLean.Constructive.Cx.one_le_succ_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_succ_nn

/-- info: 'TDLean.Constructive.Cx.rb_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rb_term

/-- info: 'TDLean.Constructive.Cx.rb_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rb_sq

/-- info: 'TDLean.Constructive.Cx.rb_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rb_B

/-- info: 'TDLean.Constructive.Cx.R.le_of_add_le_add_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_of_add_le_add_r

/-- info: 'TDLean.Constructive.Cx.rb_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rb_big

/-- info: 'TDLean.Constructive.Cx.R.nonneg_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.nonneg_of_pos

/-- info: 'TDLean.Constructive.Cx.root_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_bound
