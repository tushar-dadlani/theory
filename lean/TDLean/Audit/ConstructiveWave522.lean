/-
  TDLean.Audit.ConstructiveWave522 -- axiom guards for: Selberg D22 — the unweighted theta-part on a block.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBlockSum

/-! ### Selberg D22 — the unweighted theta-part on a block

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.D0g_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D0g_uci

/-- info: 'TDLean.Constructive.Cx.pp_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pp_blk

/-- info: 'TDLean.Constructive.Cx.K2q_sq_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K2q_sq_int

/-- info: 'TDLean.Constructive.Cx.blk_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk_bd

