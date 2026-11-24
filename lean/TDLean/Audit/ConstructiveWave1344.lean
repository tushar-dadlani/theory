/-
  TDLean.Audit.ConstructiveWave1344 -- axiom guards for: W1344: Mellin transform of a twisted theta series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLMellin1

/-! ### W1344: Mellin transform of a twisted theta series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.thTw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thTw

/-- info: 'TDLean.Constructive.Cx.thTw_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thTw_tpb

/-- info: 'TDLean.Constructive.Cx.thTω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thTω

/-- info: 'TDLean.Constructive.Cx.thTw_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thTw_locuc

/-- info: 'TDLean.Constructive.Cx.Lw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lw

/-- info: 'TDLean.Constructive.Cx.lmc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lmc_alg

/-- info: 'TDLean.Constructive.Cx.mellin_psiw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mellin_psiw

/-- info: 'TDLean.Constructive.Cx.sq_le_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_le_shift

/-- info: 'TDLean.Constructive.Cx.decay_shiftC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decay_shiftC

/-- info: 'TDLean.Constructive.Cx.tdecay_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdecay_cmul

/-- info: 'TDLean.Constructive.Cx.LInt_shiftNeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_shiftNeg

/-- info: 'TDLean.Constructive.Cx.lnat_abs_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_abs_neg

/-- info: 'TDLean.Constructive.Cx.mellin_psiw_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mellin_psiw_N

