/-
  TDLean.Audit.ConstructiveWave923 -- axiom guards for: linearity of both sides of Weil s formula in the weight (gWArith_lin, sumW_lin2); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGWLin

/-! ### W923

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lin2_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin2_bd

/-- info: 'TDLean.Constructive.Cx.lin2_Y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin2_Y

/-- info: 'TDLean.Constructive.Cx.AdmW.lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.AdmW.lin2

/-- info: 'TDLean.Constructive.Cx.adW_lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.adW_lin2

/-- info: 'TDLean.Constructive.Cx.lint_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lint_lin

/-- info: 'TDLean.Constructive.Cx.linX_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linX_alg

/-- info: 'TDLean.Constructive.Cx.lint_linX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lint_linX

/-- info: 'TDLean.Constructive.Cx.gwPole_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPole_lin

/-- info: 'TDLean.Constructive.Cx.gwPsi_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi_lin

/-- info: 'TDLean.Constructive.Cx.gwLam_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLam_lin

/-- info: 'TDLean.Constructive.Cx.gwInt0_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInt0_lin

/-- info: 'TDLean.Constructive.Cx.lin_cmul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_cmul_alg

/-- info: 'TDLean.Constructive.Cx.lin_neg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_neg_alg

/-- info: 'TDLean.Constructive.Cx.lin_add_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_add_alg

/-- info: 'TDLean.Constructive.Cx.gwLogPi_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLogPi_lin

/-- info: 'TDLean.Constructive.Cx.gWArith_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_lin

/-- info: 'TDLean.Constructive.Cx.lin_re_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_re_alg

/-- info: 'TDLean.Constructive.Cx.gWArith_lin_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_lin_re

/-- info: 'TDLean.Constructive.Cx.lin_z_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_z_alg

/-- info: 'TDLean.Constructive.Cx.lin_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_zero_alg

/-- info: 'TDLean.Constructive.Cx.sumW_lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumW_lin2
