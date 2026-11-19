/-
  TDLean.Audit.ConstructiveWave1056 -- axiom guards for: a Gaussian damping factor, real on the critical line (dpPhi, dpEnt); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiGauss

/-! ### W1056

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dpq4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpq4

/-- info: 'TDLean.Constructive.Cx.dpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpU

/-- info: 'TDLean.Constructive.Cx.dpc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpc

/-- info: 'TDLean.Constructive.Cx.dpK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK

/-- info: 'TDLean.Constructive.Cx.dpPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi

/-- info: 'TDLean.Constructive.Cx.dpPhi'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi'

/-- info: 'TDLean.Constructive.Cx.dpK_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK_respects

/-- info: 'TDLean.Constructive.Cx.dpPhi_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi_respects

/-- info: 'TDLean.Constructive.Cx.dpPhi'_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi'_respects

/-- info: 'TDLean.Constructive.Cx.norm_gc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_gc

/-- info: 'TDLean.Constructive.Cx.norm_gq4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_gq4

/-- info: 'TDLean.Constructive.Cx.dpU_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpU_bd

/-- info: 'TDLean.Constructive.Cx.dpBK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpBK

/-- info: 'TDLean.Constructive.Cx.dpK_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK_bd

/-- info: 'TDLean.Constructive.Cx.dpG_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpG_bd

/-- info: 'TDLean.Constructive.Cx.dpK_der_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK_der_alg

/-- info: 'TDLean.Constructive.Cx.dp_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dp_small

/-- info: 'TDLean.Constructive.Cx.dpK_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK_der

/-- info: 'TDLean.Constructive.Cx.dpB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpB

/-- info: 'TDLean.Constructive.Cx.dpPhi_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi_der

/-- info: 'TDLean.Constructive.Cx.dpEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpEnt

/-- info: 'TDLean.Constructive.Cx.dpK_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK_re

/-- info: 'TDLean.Constructive.Cx.dpPhi_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi_norm

/-- info: 'TDLean.Constructive.Cx.dpK_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpK_line

/-- info: 'TDLean.Constructive.Cx.dpLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpLine

/-- info: 'TDLean.Constructive.Cx.dpPhi_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi_line

/-- info: 'TDLean.Constructive.Cx.dpline_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpline_nonneg

/-- info: 'TDLean.Constructive.Cx.dpline_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpline_le1

/-- info: 'TDLean.Constructive.Cx.dpPhi_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi_symm

/-- info: 'TDLean.Constructive.Cx.dpPhi_near1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpPhi_near1
