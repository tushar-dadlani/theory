/-
  TDLean.Audit.ConstructiveWave461 -- axiom guards for: W461 (Hardy G6h): combining the family.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyComb

/-! ### W461 (Hardy G6h): combining the family

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_bound_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_bound_on

/-- info: 'TDLean.Constructive.Cx.lamCt_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamCt_mono

/-- info: 'TDLean.Constructive.Cx.dlt_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dlt_lam

/-- info: 'TDLean.Constructive.Cx.intI_split3_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_split3_bd

