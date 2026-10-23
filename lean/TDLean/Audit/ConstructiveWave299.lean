/-
  TDLean.Audit.ConstructiveWave299 -- axiom guards for: Constructive ladder -- W299: the psi_1 identity (Dirichlet series through the Perron kernel, term by term, with the tail).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsi1A
import TDLean.Constructive.CxPsi1B
import TDLean.Constructive.CxPsi1C

/-! ### Constructive ladder -- W299: the psi_1 identity (Dirichlet series through the Perron kernel, term by term, with the tail)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_bd

/-- info: 'TDLean.Constructive.Cx.pI_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pI_uci

/-- info: 'TDLean.Constructive.Cx.JK_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JK_uci

/-- info: 'TDLean.Constructive.Cx.one_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_term

/-- info: 'TDLean.Constructive.Cx.JK_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JK_bd

/-- info: 'TDLean.Constructive.Cx.npow_ePow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_ePow

/-- info: 'TDLean.Constructive.Cx.lamT_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamT_g

/-- info: 'TDLean.Constructive.Cx.dsum_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_g

/-- info: 'TDLean.Constructive.Cx.gfac_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gfac_bd

/-- info: 'TDLean.Constructive.Cx.rpow_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_sum

/-- info: 'TDLean.Constructive.Cx.norm_lamT_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_lamT_real

/-- info: 'TDLean.Constructive.Cx.lam_sum_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_sum_bd

/-- info: 'TDLean.Constructive.Cx.psi1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1

/-- info: 'TDLean.Constructive.Cx.errsum_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errsum_bd

/-- info: 'TDLean.Constructive.Cx.le_of_small_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_small_R

/-- info: 'TDLean.Constructive.Cx.psi1_perron' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_perron

