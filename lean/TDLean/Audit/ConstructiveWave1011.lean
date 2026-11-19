/-
  TDLean.Audit.ConstructiveWave1011 -- axiom guards for: the digamma term of Weil s functional in closed form for every spectral weight with nonnegative frequencies (gwPsi_gen); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecPsiGen

/-! ### W1011

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gq

/-- info: 'TDLean.Constructive.Cx.eLm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm

/-- info: 'TDLean.Constructive.Cx.jgA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgA

/-- info: 'TDLean.Constructive.Cx.jgB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgB

/-- info: 'TDLean.Constructive.Cx.jr1_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jr1_split

/-- info: 'TDLean.Constructive.Cx.spE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spE

/-- info: 'TDLean.Constructive.Cx.spB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spB

/-- info: 'TDLean.Constructive.Cx.spM1q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM1q

/-- info: 'TDLean.Constructive.Cx.jrS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jrS_step

/-- info: 'TDLean.Constructive.Cx.jrS_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jrS_split

/-- info: 'TDLean.Constructive.Cx.spBm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spBm

/-- info: 'TDLean.Constructive.Cx.spB_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spB_step

/-- info: 'TDLean.Constructive.Cx.spB_mom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spB_mom

/-- info: 'TDLean.Constructive.Cx.wc1G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc1G

/-- info: 'TDLean.Constructive.Cx.wc2G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc2G

/-- info: 'TDLean.Constructive.Cx.wc3G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc3G

/-- info: 'TDLean.Constructive.Cx.wc4G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc4G

/-- info: 'TDLean.Constructive.Cx.wfE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfE

/-- info: 'TDLean.Constructive.Cx.wsF_gen_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_gen_alg

/-- info: 'TDLean.Constructive.Cx.m2_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m2_zero

/-- info: 'TDLean.Constructive.Cx.m2_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.m2_term

/-- info: 'TDLean.Constructive.Cx.gwsF_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF_gen

/-- info: 'TDLean.Constructive.Cx.spAbsq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spAbsq

/-- info: 'TDLean.Constructive.Cx.eLm_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm_arg

/-- info: 'TDLean.Constructive.Cx.spE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spE_bd

/-- info: 'TDLean.Constructive.Cx.dbE_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbE_alg

/-- info: 'TDLean.Constructive.Cx.dbE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbE

/-- info: 'TDLean.Constructive.Cx.wGS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGS

/-- info: 'TDLean.Constructive.Cx.wGS_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGS_eqv

/-- info: 'TDLean.Constructive.Cx.wPsiG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiG

/-- info: 'TDLean.Constructive.Cx.wPsiG_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiG_alg

/-- info: 'TDLean.Constructive.Cx.gwPsi_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi_gen
