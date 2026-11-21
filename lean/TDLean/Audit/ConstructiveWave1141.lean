/-
  TDLean.Audit.ConstructiveWave1141 -- axiom guards for: a kernel-free upward shift: such weights integrate to zero against e^{ibx} (ou_zero, odd_pw_zero); Move 16 H2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddUp

/-! ### W1141

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.OuFar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.OuFar

/-- info: 'TDLean.Constructive.Cx.ou_b4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_b4

/-- info: 'TDLean.Constructive.Cx.ou_Y_mix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_mix

/-- info: 'TDLean.Constructive.Cx.ou_Y_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_pt

/-- info: 'TDLean.Constructive.Cx.ou_Y_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_dec

/-- info: 'TDLean.Constructive.Cx.ou_q_mix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_q_mix

/-- info: 'TDLean.Constructive.Cx.ou_Y_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_tail

/-- info: 'TDLean.Constructive.Cx.ou_Y_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_mid

/-- info: 'TDLean.Constructive.Cx.ou_Y_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_int

/-- info: 'TDLean.Constructive.Cx.ou_vside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_vside

/-- info: 'TDLean.Constructive.Cx.ou_Y_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_Y_loc

/-- info: 'TDLean.Constructive.Cx.ou_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_zero

/-- info: 'TDLean.Constructive.Cx.ouG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouG

/-- info: 'TDLean.Constructive.Cx.ouGEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouGEnt

/-- info: 'TDLean.Constructive.Cx.ou_k5_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_k5_alg

/-- info: 'TDLean.Constructive.Cx.ou_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_far

/-- info: 'TDLean.Constructive.Cx.ou_loc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_loc0

/-- info: 'TDLean.Constructive.Cx.ou_n1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_n1

/-- info: 'TDLean.Constructive.Cx.ouD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouD

/-- info: 'TDLean.Constructive.Cx.ou_dec0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_dec0

/-- info: 'TDLean.Constructive.Cx.odd_pw_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odd_pw_zero

/-- info: 'TDLean.Constructive.Cx.ouGN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouGN

/-- info: 'TDLean.Constructive.Cx.ouGN_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouGN_pt

/-- info: 'TDLean.Constructive.Cx.ouGN_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouGN_loc

/-- info: 'TDLean.Constructive.Cx.ouGN_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ouGN_dec

/-- info: 'TDLean.Constructive.Cx.ou_lint_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ou_lint_refl

/-- info: 'TDLean.Constructive.Cx.odd_pw_zeroN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odd_pw_zeroN
