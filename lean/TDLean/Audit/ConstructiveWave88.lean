/-
  TDLean.Audit.ConstructiveWave88 -- axiom guards for: Constructive ladder --
  `η'` is differentiable: `η''` near every point of the strip, including `s = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEtaHolo

/-! ### Constructive ladder -- `η` made total on a box; `η'` has a derivative; `η''` bounded

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.EDom_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EDom_respects

/-- info: 'TDLean.Constructive.Cx.eT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.eT_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eT_resp

/-- info: 'TDLean.Constructive.Cx.eTD_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eTD_resp

/-- info: 'TDLean.Constructive.Cx.eT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eT_bd

/-- info: 'TDLean.Constructive.Cx.eTD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eTD_bd

/-- info: 'TDLean.Constructive.Cx.eT_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eT_uc

/-- info: 'TDLean.Constructive.Cx.etaD_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD_holo

/-- info: 'TDLean.Constructive.Cx.eSdd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eSdd_bd
