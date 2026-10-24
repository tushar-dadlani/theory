/-
  TDLean.Audit.ConstructiveWave361 -- axiom guards for: Constructive ladder -- W361: Perron's formula for M_1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMuPerron

/-! ### Constructive ladder -- W361: Perron's formula for M_1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mu1_perron' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu1_perron

/-- info: 'TDLean.Constructive.Cx.JKM_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JKM_bd

/-- info: 'TDLean.Constructive.Cx.errsumM_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errsumM_bd
