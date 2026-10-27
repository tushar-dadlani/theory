/-
  TDLean.Audit.ConstructiveWave535 -- axiom guards for: The bound on K1 and K3 (Selberg D34).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBk

/-! ### The bound on K1 and K3 (Selberg D34)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Bk_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bk_bd

