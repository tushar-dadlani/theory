/-
  TDLean.Audit.ConstructiveWave137 -- axiom guards for: Constructive ladder --
  the averaged double sums of the Gaussian coefficients.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPoisson3

/-! ### Constructive ladder -- `S_M = M W + O(1)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gC_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gC_bd

/-- info: 'TDLean.Constructive.Cx.dLim_shiftM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_shiftM

/-- info: 'TDLean.Constructive.Cx.gTail_tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTail_tele

/-- info: 'TDLean.Constructive.Cx.esum_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_rev

/-- info: 'TDLean.Constructive.Cx.gS_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gS_succ

/-- info: 'TDLean.Constructive.Cx.gS_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gS_close

/-- info: 'TDLean.Constructive.Cx.gS_close'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gS_close'
