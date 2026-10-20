/-
  TDLean.Audit.ConstructiveWave201 -- axiom guards for: Constructive ladder --
  a whole horizontal side piece by piece

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiSide

/-- info: 'TDLean.Constructive.Cx.pc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pc_alg

/-- info: 'TDLean.Constructive.Cx.ss_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg

/-- info: 'TDLean.Constructive.Cx.LD_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LD_respects

/-- info: 'TDLean.Constructive.Cx.xi_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_ok

/-- info: 'TDLean.Constructive.Cx.tp_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_succ

/-- info: 'TDLean.Constructive.Cx.tp_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_zero

/-- info: 'TDLean.Constructive.Cx.tp_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_lt

/-- info: 'TDLean.Constructive.Cx.tp_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_ge

/-- info: 'TDLean.Constructive.Cx.tp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_le

/-- info: 'TDLean.Constructive.Cx.tp_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tp_abs

/-- info: 'TDLean.Constructive.Cx.pt_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_eqv

/-- info: 'TDLean.Constructive.Cx.piece_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_step

/-- info: 'TDLean.Constructive.Cx.side_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_sum

/-- info: 'TDLean.Constructive.Cx.side_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_im

/-- info: 'TDLean.Constructive.Cx.hpc_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpc_norm

/-- info: 'TDLean.Constructive.Cx.hpc_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpc_FD

/-- info: 'TDLean.Constructive.Cx.hpc_LDi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpc_LDi

/-- info: 'TDLean.Constructive.Cx.hpc_LDmi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpc_LDmi

/-- info: 'TDLean.Constructive.Cx.hpc_Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpc_Z
