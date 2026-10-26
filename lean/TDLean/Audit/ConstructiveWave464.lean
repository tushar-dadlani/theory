/-
  TDLean.Audit.ConstructiveWave464 -- axiom guards for: W464 (Hardy G7c): the Gaussian factor.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyGs

/-! ### W464 (Hardy G7c): the Gaussian factor

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gCst_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gCst_bd

/-- info: 'TDLean.Constructive.Cx.Gs_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gs_window

/-- info: 'TDLean.Constructive.Cx.Gs_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gs_all

/-- info: 'TDLean.Constructive.Cx.Gs_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gs_far

