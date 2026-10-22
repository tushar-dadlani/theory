/-
  TDLean.Audit.ConstructiveWave268 -- axiom guards for: Constructive ladder --
  the chain from Re s = 3 to the critical line

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiChain

/-- info: 'TDLean.Constructive.Cx.norm_pow_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_pow_scale

/-- info: 'TDLean.Constructive.Cx.norm_mul_ofR'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_ofR'

/-- info: 'TDLean.Constructive.Cx.norm_mul_iU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_iU

/-- info: 'TDLean.Constructive.Cx.norm_dirL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dirL

/-- info: 'TDLean.Constructive.Cx.norm_dirU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dirU

/-- info: 'TDLean.Constructive.Cx.axis_dirL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.axis_dirL

/-- info: 'TDLean.Constructive.Cx.axis_dirU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.axis_dirU

/-- info: 'TDLean.Constructive.Cx.zc_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_ball

/-- info: 'TDLean.Constructive.Cx.chPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chPt

/-- info: 'TDLean.Constructive.Cx.zc_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_step

/-- info: 'TDLean.Constructive.Cx.two_eighths' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_eighths

/-- info: 'TDLean.Constructive.Cx.tri_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri_le

/-- info: 'TDLean.Constructive.Cx.chain_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_inv
