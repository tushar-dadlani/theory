/-
  TDLean.Audit.ConstructiveWave160 -- axiom guards for: Constructive ladder --
  the Gauss term as an exponential and the Stirling telescoping

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirTel

/-- info: 'TDLean.Constructive.R.inv_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.inv_resp

/-- info: 'TDLean.Constructive.Cx.log_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_resp

/-- info: 'TDLean.Constructive.Cx.wk_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wk_zero

/-- info: 'TDLean.Constructive.Cx.wk_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wk_succ

/-- info: 'TDLean.Constructive.Cx.IP_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IP_exp

/-- info: 'TDLean.Constructive.Cx.fact_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fact_exp

/-- info: 'TDLean.Constructive.Cx.gauss_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_exp

/-- info: 'TDLean.Constructive.Cx.ts_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ts_alg

/-- info: 'TDLean.Constructive.Cx.tsum_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_alg

/-- info: 'TDLean.Constructive.Cx.tel_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tel_step

/-- info: 'TDLean.Constructive.Cx.tel_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tel_sum

/-- info: 'TDLean.Constructive.Cx.rk_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_eqv
