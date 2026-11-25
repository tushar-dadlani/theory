/-
  TDLean.Audit.ConstructiveWave1351 -- axiom guards for: W1351: Gaussian second-order Taylor bounds.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddP1

/-! ### W1351: Gaussian second-order Taylor bounds

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rexp_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_rem

/-- info: 'TDLean.Constructive.Cx.sq_le_2exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_le_2exp

/-- info: 'TDLean.Constructive.Cx.gl_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gl_bd

/-- info: 'TDLean.Constructive.Cx.expabs_r2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expabs_r2

/-- info: 'TDLean.Constructive.Cx.gRl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gRl

/-- info: 'TDLean.Constructive.Cx.gHl_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHl_ofR

/-- info: 'TDLean.Constructive.Cx.abs_sqE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_sqE

/-- info: 'TDLean.Constructive.Cx.gR_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gR_abs

/-- info: 'TDLean.Constructive.Cx.gwK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwK

/-- info: 'TDLean.Constructive.Cx.gauss_w_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_w_R

/-- info: 'TDLean.Constructive.Cx.grK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grK

/-- info: 'TDLean.Constructive.Cx.exp_ge1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ge1

/-- info: 'TDLean.Constructive.Cx.gauss_rem_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_rem_R

/-- info: 'TDLean.Constructive.Cx.rem3s_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rem3s_alg

/-- info: 'TDLean.Constructive.Cx.dLim_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_rem

