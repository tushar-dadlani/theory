/-
  TDLean.Audit.ConstructiveWave501 -- axiom guards for: Selberg D1 — oscillatory integrals by parts.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIBP

/-! ### Selberg D1 — oscillatory integrals by parts

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.eE_hasDerivRM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eE_hasDerivRM

/-- info: 'TDLean.Constructive.Cx.ibp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ibp_eq

/-- info: 'TDLean.Constructive.Cx.ibp_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ibp_bd

/-- info: 'TDLean.Constructive.Cx.im_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_mul_le

