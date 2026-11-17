/-
  TDLean.Audit.ConstructiveWave908 -- axiom guards for: spectral test weights: entire, even, z⁴H = c₀ + Σ c_j(e^{iλ_j z} + e^{−iλ_j z}) (spH, spec_closed); Move 10, Gram family

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecWt

/-! ### W908

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rsS4c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS4c

/-- info: 'TDLean.Constructive.Cx.rsS4_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS4_exp

/-- info: 'TDLean.Constructive.Cx.rsS4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS4

/-- info: 'TDLean.Constructive.Cx.rsS4'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS4'

/-- info: 'TDLean.Constructive.Cx.rsS4Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS4Ent

/-- info: 'TDLean.Constructive.Cx.rsS4_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS4_resp

/-- info: 'TDLean.Constructive.Cx.spw_t0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spw_t0

/-- info: 'TDLean.Constructive.Cx.spw_t1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spw_t1

/-- info: 'TDLean.Constructive.Cx.spw_t2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spw_t2

/-- info: 'TDLean.Constructive.Cx.spw_t3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spw_t3

/-- info: 'TDLean.Constructive.Cx.sp_e0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_e0

/-- info: 'TDLean.Constructive.Cx.sp_e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_e1

/-- info: 'TDLean.Constructive.Cx.sp_e2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_e2

/-- info: 'TDLean.Constructive.Cx.sp_e3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_e3

/-- info: 'TDLean.Constructive.Cx.sp_exp4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_exp4

/-- info: 'TDLean.Constructive.Cx.sp_cosh_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_cosh_alg

/-- info: 'TDLean.Constructive.Cx.sp_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_sq

/-- info: 'TDLean.Constructive.Cx.sp_q4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_q4

/-- info: 'TDLean.Constructive.Cx.sp_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_main

/-- info: 'TDLean.Constructive.Cx.sp_cll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_cll

/-- info: 'TDLean.Constructive.Cx.sp_piece_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_piece_alg

/-- info: 'TDLean.Constructive.Cx.sp_argw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_argw

/-- info: 'TDLean.Constructive.Cx.sp_argmw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_argmw

/-- info: 'TDLean.Constructive.Cx.sp_expmw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_expmw

/-- info: 'TDLean.Constructive.Cx.sp_arg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_arg1

/-- info: 'TDLean.Constructive.Cx.sp_arg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_arg2

/-- info: 'TDLean.Constructive.Cx.sp_dist_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_dist_alg

/-- info: 'TDLean.Constructive.Cx.sp_nil_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_nil_alg

/-- info: 'TDLean.Constructive.Cx.sp_cons_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_cons_alg

/-- info: 'TDLean.Constructive.Cx.sp_cosh4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_cosh4

/-- info: 'TDLean.Constructive.Cx.spConstD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spConstD

/-- info: 'TDLean.Constructive.Cx.Ent.cst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.cst

/-- info: 'TDLean.Constructive.Cx.Ent.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.add

/-- info: 'TDLean.Constructive.Cx.spq_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spq_bd

/-- info: 'TDLean.Constructive.Cx.spFr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spFr

/-- info: 'TDLean.Constructive.Cx.spK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spK

/-- info: 'TDLean.Constructive.Cx.spP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spP

/-- info: 'TDLean.Constructive.Cx.spP'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spP'

/-- info: 'TDLean.Constructive.Cx.spFr_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spFr_bd

/-- info: 'TDLean.Constructive.Cx.spK_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spK_bd

/-- info: 'TDLean.Constructive.Cx.spPEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spPEnt

/-- info: 'TDLean.Constructive.Cx.spX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spX

/-- info: 'TDLean.Constructive.Cx.spP_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spP_closed

/-- info: 'TDLean.Constructive.Cx.spP_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spP_even

/-- info: 'TDLean.Constructive.Cx.spH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH

/-- info: 'TDLean.Constructive.Cx.spH'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH'

/-- info: 'TDLean.Constructive.Cx.spHEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spHEnt

/-- info: 'TDLean.Constructive.Cx.spXs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXs

/-- info: 'TDLean.Constructive.Cx.spM0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM0

/-- info: 'TDLean.Constructive.Cx.spM2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM2

/-- info: 'TDLean.Constructive.Cx.spH_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_closed

/-- info: 'TDLean.Constructive.Cx.spH_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_even

/-- info: 'TDLean.Constructive.Cx.Spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spec

/-- info: 'TDLean.Constructive.Cx.Spec.c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spec.c0

/-- info: 'TDLean.Constructive.Cx.spec_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spec_closed
