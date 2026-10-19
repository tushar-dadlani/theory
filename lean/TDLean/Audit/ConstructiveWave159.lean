/-
  TDLean.Audit.ConstructiveWave159 -- axiom guards for: Constructive ladder --
  the Stirling remainder r(z) = O(1/|z|^2)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirR

/-- info: 'TDLean.Constructive.Cx.st_abs_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.st_abs_sq

/-- info: 'TDLean.Constructive.Cx.norm_mul_norm_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_norm_inv

/-- info: 'TDLean.Constructive.Cx.re_succ1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_succ1

/-- info: 'TDLean.Constructive.Cx.rsi_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsi_alg

/-- info: 'TDLean.Constructive.Cx.z2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z2_alg

/-- info: 'TDLean.Constructive.Cx.lcK_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcK_nonneg

/-- info: 'TDLean.Constructive.Cx.rS_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_real

/-- info: 'TDLean.Constructive.Cx.norm_qhalf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_qhalf_le

/-- info: 'TDLean.Constructive.Cx.rS_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_bound
