/-
  TDLean.Audit.ConstructiveWave173 -- axiom guards for: Constructive ladder --
  the factor theorem and factorisation into linear factors

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFactor

/-- info: 'TDLean.Constructive.Cx.fc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc0

/-- info: 'TDLean.Constructive.Cx.fc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc1

/-- info: 'TDLean.Constructive.Cx.fc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc2

/-- info: 'TDLean.Constructive.Cx.fc3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc3

/-- info: 'TDLean.Constructive.Cx.fc5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc5

/-- info: 'TDLean.Constructive.Cx.fc6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc6

/-- info: 'TDLean.Constructive.Cx.pquo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pquo

/-- info: 'TDLean.Constructive.Cx.pquo_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pquo_eval

/-- info: 'TDLean.Constructive.Cx.pquo_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pquo_length

/-- info: 'TDLean.Constructive.Cx.pquo_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pquo_lead

/-- info: 'TDLean.Constructive.Cx.factor_thm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.factor_thm

/-- info: 'TDLean.Constructive.Cx.prodLin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin

/-- info: 'TDLean.Constructive.Cx.pfactor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfactor

/-- info: 'TDLean.Constructive.Cx.prodLin_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_mem

/-- info: 'TDLean.Constructive.Cx.pfactor_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfactor_root
