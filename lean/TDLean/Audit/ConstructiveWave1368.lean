/-
  TDLean.Audit.ConstructiveWave1368 -- axiom guards for: W1368: Lambda'/Lambda = log(N/pi) + psi(w) - 2 sum chi Lambda n^-2w on the right half-plane.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl5

/-! ### W1368: Lambda'/Lambda = log(N/pi) + psi(w) - 2 sum chi Lambda n^-2w on the right half-plane

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.LDr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LDr

/-- info: 'TDLean.Constructive.Cx.LDr_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LDr_respects

/-- info: 'TDLean.Constructive.Cx.LDr_gd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LDr_gd

/-- info: 'TDLean.Constructive.Cx.expc_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expc_der

/-- info: 'TDLean.Constructive.Cx.expcB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expcB

/-- info: 'TDLean.Constructive.Cx.expc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expc_bd

/-- info: 'TDLean.Constructive.Cx.lchS_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchS_resp

/-- info: 'TDLean.Constructive.Cx.lchS'_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchS'_resp

/-- info: 'TDLean.Constructive.Cx.lz_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_der

/-- info: 'TDLean.Constructive.Cx.lzB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzB

/-- info: 'TDLean.Constructive.Cx.lzB'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzB'

/-- info: 'TDLean.Constructive.Cx.lz_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_bd

/-- info: 'TDLean.Constructive.Cx.lz'_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz'_bd

/-- info: 'TDLean.Constructive.Cx.PL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PL

/-- info: 'TDLean.Constructive.Cx.PLD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PLD

/-- info: 'TDLean.Constructive.Cx.PL_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PL_der

/-- info: 'TDLean.Constructive.Cx.pl1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl1_alg

/-- info: 'TDLean.Constructive.Cx.pl2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl2_alg

/-- info: 'TDLean.Constructive.Cx.pl3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl3_alg

/-- info: 'TDLean.Constructive.Cx.PL_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PL_inv

/-- info: 'TDLean.Constructive.Cx.PLD_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PLD_div

/-- info: 'TDLean.Constructive.Cx.cPN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cPN

/-- info: 'TDLean.Constructive.Cx.ex2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ex2_alg

/-- info: 'TDLean.Constructive.Cx.ex3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ex3_alg

/-- info: 'TDLean.Constructive.Cx.aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aN

/-- info: 'TDLean.Constructive.Cx.aN_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aN_bd

/-- info: 'TDLean.Constructive.Cx.lamE_PL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_PL

/-- info: 'TDLean.Constructive.Cx.lamE'_PL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE'_PL

/-- info: 'TDLean.Constructive.Cx.lam_logd_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_logd_right

/-- info: 'TDLean.Constructive.Cx.arith_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arith_alg

/-- info: 'TDLean.Constructive.Cx.neg_of_negmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_of_negmul

/-- info: 'TDLean.Constructive.Cx.lam_logd_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_logd_arith

/-- info: 'TDLean.Constructive.Cx.lam_logd_chi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_logd_chi5

