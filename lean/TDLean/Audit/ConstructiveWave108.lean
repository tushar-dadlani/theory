/-
  TDLean.Audit.ConstructiveWave108 -- axiom guards for: Constructive ladder --
  differentiation under the integral sign; the truncated integral and the head are entire.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanHead

/-! ### Constructive ladder -- entire pieces of Newman's function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.compD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.compD

/-- info: 'TDLean.Constructive.Cx.holo_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_exp

/-- info: 'TDLean.Constructive.Cx.cmulD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cmulD

/-- info: 'TDLean.Constructive.Cx.hasDerivOnD_congrG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivOnD_congrG

/-- info: 'TDLean.Constructive.Cx.holo_intI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_intI

/-- info: 'TDLean.Constructive.Cx.tint_ucω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tint_ucω

/-- info: 'TDLean.Constructive.Cx.tint_holoI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tint_holoI

/-- info: 'TDLean.Constructive.Cx.tsum_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_respects

/-- info: 'TDLean.Constructive.Cx.holo_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_tsum

/-- info: 'TDLean.Constructive.Cx.tsum_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_eq

/-- info: 'TDLean.Constructive.Cx.jexp_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jexp_hasDerivR

/-- info: 'TDLean.Constructive.Cx.holo_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_J

/-- info: 'TDLean.Constructive.Cx.J_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.J_eq

/-- info: 'TDLean.Constructive.Cx.holo_npow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_npow

/-- info: 'TDLean.Constructive.Cx.holo_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_hd

/-- info: 'TDLean.Constructive.Cx.hd_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hd_eq
