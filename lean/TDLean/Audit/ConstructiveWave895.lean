/-
  TDLean.Audit.ConstructiveWave895 -- axiom guards for: rectangle residues for e^{cz}K², e^{cz}K³ and e^{cz}K⁴K_a (pa_res2, pa_res3, pa_resA); Move 10, digamma stage C

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiResA

/-! ### W895

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.paS1c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS1c

/-- info: 'TDLean.Constructive.Cx.paS1_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS1_exp

/-- info: 'TDLean.Constructive.Cx.paS1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS1

/-- info: 'TDLean.Constructive.Cx.paS1Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS1Ent

/-- info: 'TDLean.Constructive.Cx.paS2c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS2c

/-- info: 'TDLean.Constructive.Cx.paS2_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS2_exp

/-- info: 'TDLean.Constructive.Cx.paS2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS2

/-- info: 'TDLean.Constructive.Cx.paS2Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS2Ent

/-- info: 'TDLean.Constructive.Cx.pa_exp1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_exp1

/-- info: 'TDLean.Constructive.Cx.pa_exp2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_exp2

/-- info: 'TDLean.Constructive.Cx.paS1_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS1_zero

/-- info: 'TDLean.Constructive.Cx.paS2_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paS2_zero

/-- info: 'TDLean.Constructive.Cx.paE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paE

/-- info: 'TDLean.Constructive.Cx.paEEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paEEnt

/-- info: 'TDLean.Constructive.Cx.pa_cz0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_cz0

/-- info: 'TDLean.Constructive.Cx.paE_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paE_eqv

/-- info: 'TDLean.Constructive.Cx.pa_e00' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_e00

/-- info: 'TDLean.Constructive.Cx.pa_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_box

/-- info: 'TDLean.Constructive.Cx.pa_q0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_q0

/-- info: 'TDLean.Constructive.Cx.pa_cifE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_cifE

/-- info: 'TDLean.Constructive.Cx.pa_zK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_zK

/-- info: 'TDLean.Constructive.Cx.pa2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa2_alg

/-- info: 'TDLean.Constructive.Cx.pa3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa3_alg

/-- info: 'TDLean.Constructive.Cx.paF1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paF1

/-- info: 'TDLean.Constructive.Cx.paF2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paF2

/-- info: 'TDLean.Constructive.Cx.pa_ctr0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_ctr0

/-- info: 'TDLean.Constructive.Cx.pa_res2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_res2

/-- info: 'TDLean.Constructive.Cx.pa_res3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_res3

/-- info: 'TDLean.Constructive.Cx.pa_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_D

/-- info: 'TDLean.Constructive.Cx.pa_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_tel

/-- info: 'TDLean.Constructive.Cx.pa_pow4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_pow4

/-- info: 'TDLean.Constructive.Cx.pa_u1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_u1

/-- info: 'TDLean.Constructive.Cx.pa_u2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_u2

/-- info: 'TDLean.Constructive.Cx.pa_u3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_u3

/-- info: 'TDLean.Constructive.Cx.pa_u4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_u4

/-- info: 'TDLean.Constructive.Cx.pa_pf_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_pf_alg

/-- info: 'TDLean.Constructive.Cx.paVA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.paVA

/-- info: 'TDLean.Constructive.Cx.pa_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_fin_alg

/-- info: 'TDLean.Constructive.Cx.pa_resA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa_resA
