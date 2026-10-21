/-
  TDLean.Audit.ConstructiveWave207 -- axiom guards for: Constructive ladder --
  size of the Euler-Maclaurin remainder function

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMBound

/-- info: 'TDLean.Constructive.Cx.emFT_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emFT_alg

/-- info: 'TDLean.Constructive.Cx.norm_q_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_q_le2

/-- info: 'TDLean.Constructive.Cx.norm_q_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_q_le1

/-- info: 'TDLean.Constructive.Cx.sm1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sm1_bd

/-- info: 'TDLean.Constructive.Cx.emA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emA_bd

/-- info: 'TDLean.Constructive.Cx.emB_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emB_bd

/-- info: 'TDLean.Constructive.Cx.emc_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emc_gen

/-- info: 'TDLean.Constructive.Cx.nadd3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nadd3

/-- info: 'TDLean.Constructive.Cx.nneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nneg

/-- info: 'TDLean.Constructive.Cx.le_add_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_nn

/-- info: 'TDLean.Constructive.Cx.le_add_nn'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_nn'

/-- info: 'TDLean.Constructive.Cx.emc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emc_bd

/-- info: 'TDLean.Constructive.Cx.emterm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_bd

/-- info: 'TDLean.Constructive.Cx.sub_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_zero_alg

/-- info: 'TDLean.Constructive.Cx.emF_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emF_bd
