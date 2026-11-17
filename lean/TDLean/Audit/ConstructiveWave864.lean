/-
  TDLean.Audit.ConstructiveWave864 -- axiom guards for: an explicit lower bound for |ξ| on the right edge (xiE_low); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilEdgeLow

/-! ### W864

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xi_lowN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_lowN

/-- info: 'TDLean.Constructive.Cx.rE_normA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_normA

/-- info: 'TDLean.Constructive.Cx.rE_fdA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_fdA

/-- info: 'TDLean.Constructive.Cx.zE_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_low

/-- info: 'TDLean.Constructive.Cx.mE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mE

/-- info: 'TDLean.Constructive.Cx.eE_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eE_low

/-- info: 'TDLean.Constructive.Cx.cmW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cmW

/-- info: 'TDLean.Constructive.Cx.wcm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcm_le

/-- info: 'TDLean.Constructive.Cx.cXE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cXE

/-- info: 'TDLean.Constructive.Cx.cXE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cXE_le

/-- info: 'TDLean.Constructive.Cx.xiE_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiE_low
