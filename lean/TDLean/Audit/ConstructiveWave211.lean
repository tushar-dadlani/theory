/-
  TDLean.Audit.ConstructiveWave211 -- axiom guards for: Constructive ladder --
  Euler-Maclaurin continuation agrees with zeta_C

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMAgree

/-- info: 'TDLean.Constructive.Cx.ag_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ag_split

/-- info: 'TDLean.Constructive.Cx.ag_tstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ag_tstep

/-- info: 'TDLean.Constructive.Cx.ag_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ag_head

/-- info: 'TDLean.Constructive.Cx.ag_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ag_comb

/-- info: 'TDLean.Constructive.Cx.ag_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ag_fin

/-- info: 'TDLean.Constructive.Cx.ag_h2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ag_h2

/-- info: 'TDLean.Constructive.Cx.dsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_shift

/-- info: 'TDLean.Constructive.Cx.cterm_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_split

/-- info: 'TDLean.Constructive.Cx.cterm_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_tel

/-- info: 'TDLean.Constructive.Cx.em_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.em_finite

/-- info: 'TDLean.Constructive.Cx.npow_end_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_end_small

/-- info: 'TDLean.Constructive.Cx.zc_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_sub_alg

/-- info: 'TDLean.Constructive.Cx.zetaE_eqv_zetaC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_eqv_zetaC
