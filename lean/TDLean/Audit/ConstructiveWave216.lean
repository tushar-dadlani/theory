/-
  TDLean.Audit.ConstructiveWave216 -- axiom guards for: Constructive ladder --
  monic normalisation of the zeta_E polynomial

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMMonic

/-- info: 'TDLean.Constructive.Cx.mon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mon

/-- info: 'TDLean.Constructive.Cx.mon_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mon_length

/-- info: 'TDLean.Constructive.Cx.mon_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mon_lead

/-- info: 'TDLean.Constructive.Cx.peval_mon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_mon

/-- info: 'TDLean.Constructive.Cx.mn_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mn_alg

/-- info: 'TDLean.Constructive.Cx.eta_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_pow_le

/-- info: 'TDLean.Constructive.Cx.mon_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mon_err

/-- info: 'TDLean.Constructive.Cx.gmon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmon

/-- info: 'TDLean.Constructive.Cx.gmon_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmon_length

/-- info: 'TDLean.Constructive.Cx.gmon_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmon_lead

/-- info: 'TDLean.Constructive.Cx.gmon_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmon_err
