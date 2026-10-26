/-
  TDLean.Audit.ConstructiveWave493 -- axiom guards for: P1 (Selberg): Gaussian-weighted mean square of trigonometric sums.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPlanch3
import TDLean.Constructive.CxPlanch4

/-! ### P1 (Selberg): Gaussian-weighted mean square of trigonometric sums

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.TSh_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TSh_sq

/-- info: 'TDLean.Constructive.Cx.gmvt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmvt_eq

/-- info: 'TDLean.Constructive.Cx.gmvt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmvt_le

/-- info: 'TDLean.Constructive.Cx.gCst_bdW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gCst_bdW

/-- info: 'TDLean.Constructive.Cx.gker_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gker_bd

