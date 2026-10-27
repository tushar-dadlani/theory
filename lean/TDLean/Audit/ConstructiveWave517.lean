/-
  TDLean.Audit.ConstructiveWave517 -- axiom guards for: Selberg D17 — the kernel split into its pieces.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKdec

/-! ### Selberg D17 — the kernel split into its pieces

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Kmol_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kmol_dec

/-- info: 'TDLean.Constructive.Cx.sq3_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq3_le

/-- info: 'TDLean.Constructive.Cx.K1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K1_bd

/-- info: 'TDLean.Constructive.Cx.K3_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K3_bd

