/-
  TDLean.Audit.ConstructiveWave194 -- axiom guards for: Constructive ladder --
  paths compared through any continuous logarithm

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogRatio

/-- info: 'TDLean.Constructive.Cx.kk_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kk_alg

/-- info: 'TDLean.Constructive.Cx.lr_pr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_pr_alg

/-- info: 'TDLean.Constructive.Cx.apart_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_exp

/-- info: 'TDLean.Constructive.Cx.log_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_ratio

/-- info: 'TDLean.Constructive.Cx.log_ratio_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_ratio_K
