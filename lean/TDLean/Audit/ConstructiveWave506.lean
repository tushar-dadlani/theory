/-
  TDLean.Audit.ConstructiveWave506 -- axiom guards for: Selberg D6 — the universal constant and the eps=0 blocks.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagC

/-! ### Selberg D6 — the universal constant and the eps=0 blocks

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.geo_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geo_half

/-- info: 'TDLean.Constructive.Cx.CR_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CR_bd

/-- info: 'TDLean.Constructive.Cx.d0_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.d0_pt

/-- info: 'TDLean.Constructive.Cx.diag_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_blk

