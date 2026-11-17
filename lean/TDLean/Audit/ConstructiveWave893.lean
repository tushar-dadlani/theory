/-
  TDLean.Audit.ConstructiveWave893 -- axiom guards for: swapping the Weierstrass series with the line integral of the test weight (ws_tpb, psi_swap); Move 10, stage B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiSwap

/-! ### W893

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ws_bd4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_bd4

/-- info: 'TDLean.Constructive.Cx.ws_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_loc

/-- info: 'TDLean.Constructive.Cx.wsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF

/-- info: 'TDLean.Constructive.Cx.wsF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_loc

/-- info: 'TDLean.Constructive.Cx.rE_sub1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_sub1_le

/-- info: 'TDLean.Constructive.Cx.ws_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_tpb

/-- info: 'TDLean.Constructive.Cx.ws_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_sum

/-- info: 'TDLean.Constructive.Cx.psi_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_swap
