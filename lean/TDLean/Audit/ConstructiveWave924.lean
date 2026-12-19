/-
  TDLean.Audit.ConstructiveWave924 -- axiom guards for: the hat as a spectral weight, its digamma term in closed form (S0, gwPsi_S0); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecPsi0

/-! ### W924

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.S0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S0L

/-- info: 'TDLean.Constructive.Cx.S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S0

/-- info: 'TDLean.Constructive.Cx.S0pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S0pos

/-- info: 'TDLean.Constructive.Cx.S0g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S0g0

/-- info: 'TDLean.Constructive.Cx.gwInt0_S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInt0_S0

/-- info: 'TDLean.Constructive.Cx.wc1Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc1Z

/-- info: 'TDLean.Constructive.Cx.wc2Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc2Z

/-- info: 'TDLean.Constructive.Cx.wc3Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc3Z

/-- info: 'TDLean.Constructive.Cx.wc4Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc4Z

/-- info: 'TDLean.Constructive.Cx.wD0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wD0

/-- info: 'TDLean.Constructive.Cx.wf4Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf4Z

/-- info: 'TDLean.Constructive.Cx.JrS_S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JrS_S0

/-- info: 'TDLean.Constructive.Cx.wsF_real0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_real0

/-- info: 'TDLean.Constructive.Cx.gwsF_split0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF_split0

/-- info: 'TDLean.Constructive.Cx.wD0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wD0_bd

/-- info: 'TDLean.Constructive.Cx.pdb4Z_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdb4Z_alg

/-- info: 'TDLean.Constructive.Cx.db4S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db4S0

/-- info: 'TDLean.Constructive.Cx.wG0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG0

/-- info: 'TDLean.Constructive.Cx.wG0_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG0_eqv

/-- info: 'TDLean.Constructive.Cx.wPsiR0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiR0

/-- info: 'TDLean.Constructive.Cx.wPsiR0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiR0_alg

/-- info: 'TDLean.Constructive.Cx.gwPsi_S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi_S0

/-- info: 'TDLean.Constructive.Cx.wD0_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wD0_geo

/-- info: 'TDLean.Constructive.Cx.gcT0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcT0

/-- info: 'TDLean.Constructive.Cx.wf4Z_tb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf4Z_tb

/-- info: 'TDLean.Constructive.Cx.tail_norm0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_norm0

/-- info: 'TDLean.Constructive.Cx.g0k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0k

/-- info: 'TDLean.Constructive.Cx.g0Rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0Rs

/-- info: 'TDLean.Constructive.Cx.dsum_re4Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_re4Z

/-- info: 'TDLean.Constructive.Cx.wG0_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG0_near

/-- info: 'TDLean.Constructive.Cx.g0lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0lo

/-- info: 'TDLean.Constructive.Cx.g0hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0hi

/-- info: 'TDLean.Constructive.Cx.g0ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0ok

/-- info: 'TDLean.Constructive.Cx.g0chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0chk

/-- info: 'TDLean.Constructive.Cx.g0q_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0q_alg

/-- info: 'TDLean.Constructive.Cx.g0ok_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0ok_spec

/-- info: 'TDLean.Constructive.Cx.g0R_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0R_in

/-- info: 'TDLean.Constructive.Cx.G0Lq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G0Lq

/-- info: 'TDLean.Constructive.Cx.G0Uq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G0Uq

/-- info: 'TDLean.Constructive.Cx.g0chk8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0chk8

/-- info: 'TDLean.Constructive.Cx.wG0_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG0_in
