/-
  TDLean.Audit.ConstructiveWave905 -- axiom guards for: the digamma term enclosed given Euler s constant (wPsi_in); Move 10, stage D

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiIn

/-! ### W905

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lin5_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin5_lo

/-- info: 'TDLean.Constructive.Cx.lin5_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin5_up

/-- info: 'TDLean.Constructive.Cx.pnlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnlo

/-- info: 'TDLean.Constructive.Cx.pnup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnup

/-- info: 'TDLean.Constructive.Cx.abs_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_enc

/-- info: 'TDLean.Constructive.Cx.GLq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GLq

/-- info: 'TDLean.Constructive.Cx.GUq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GUq

/-- info: 'TDLean.Constructive.Cx.gchk11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gchk11

/-- info: 'TDLean.Constructive.Cx.wG_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG_in

/-- info: 'TDLean.Constructive.Cx.GamIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamIn

/-- info: 'TDLean.Constructive.Cx.wZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wZ

/-- info: 'TDLean.Constructive.Cx.wPsiR_Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiR_Z

/-- info: 'TDLean.Constructive.Cx.ZLq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZLq

/-- info: 'TDLean.Constructive.Cx.ZUq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZUq

/-- info: 'TDLean.Constructive.Cx.pz1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz1

/-- info: 'TDLean.Constructive.Cx.pz3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz3

/-- info: 'TDLean.Constructive.Cx.pz4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz4

/-- info: 'TDLean.Constructive.Cx.pz5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz5

/-- info: 'TDLean.Constructive.Cx.wZ_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wZ_in

/-- info: 'TDLean.Constructive.Cx.zl_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl_nn

/-- info: 'TDLean.Constructive.Cx.wPL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPL

/-- info: 'TDLean.Constructive.Cx.wPU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPU

/-- info: 'TDLean.Constructive.Cx.wP_lo_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wP_lo_q

/-- info: 'TDLean.Constructive.Cx.wP_hi_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wP_hi_q

/-- info: 'TDLean.Constructive.Cx.piL_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piL_nn

/-- info: 'TDLean.Constructive.Cx.piU_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piU_nn

/-- info: 'TDLean.Constructive.Cx.wPsiR_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiR_in

/-- info: 'TDLean.Constructive.Cx.wPsi_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsi_in
