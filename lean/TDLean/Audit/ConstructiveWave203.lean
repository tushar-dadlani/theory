/-
  TDLean.Audit.ConstructiveWave203 -- axiom guards for: Constructive ladder --
  N(T) assembled

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNT

/-- info: 'TDLean.Constructive.Cx.asm_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.asm_core

/-- info: 'TDLean.Constructive.Cx.nt_asm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nt_asm_alg

/-- info: 'TDLean.Constructive.Cx.im_split_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_split_bd

/-- info: 'TDLean.Constructive.Cx.im5_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im5_bd

/-- info: 'TDLean.Constructive.Cx.N_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_im

/-- info: 'TDLean.Constructive.Cx.c2pi_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_im

/-- info: 'TDLean.Constructive.Cx.N_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_T
