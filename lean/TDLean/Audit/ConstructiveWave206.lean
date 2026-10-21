/-
  TDLean.Audit.ConstructiveWave206 -- axiom guards for: Constructive ladder --
  Euler-Maclaurin remainder function, Taylor cancellation

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMTaylor

/-- info: 'TDLean.Constructive.Cx.emS0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS0

/-- info: 'TDLean.Constructive.Cx.emS1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS1

/-- info: 'TDLean.Constructive.Cx.emS2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS2

/-- info: 'TDLean.Constructive.Cx.emS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS3

/-- info: 'TDLean.Constructive.Cx.emS4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS4

/-- info: 'TDLean.Constructive.Cx.sum_swap5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_swap5

/-- info: 'TDLean.Constructive.Cx.em_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.em_dist

/-- info: 'TDLean.Constructive.Cx.em_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.em_fact

/-- info: 'TDLean.Constructive.Cx.assoc6_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.assoc6_alg

/-- info: 'TDLean.Constructive.Cx.emfin2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emfin2_alg

/-- info: 'TDLean.Constructive.Cx.pm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pm_alg

/-- info: 'TDLean.Constructive.Cx.emfin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emfin_alg

/-- info: 'TDLean.Constructive.Cx.pow_mulC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_mulC

/-- info: 'TDLean.Constructive.Cx.psum4_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum4_split

/-- info: 'TDLean.Constructive.Cx.emT_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emT_zero
