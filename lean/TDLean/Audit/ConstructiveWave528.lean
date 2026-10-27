/-
  TDLean.Audit.ConstructiveWave528 -- axiom guards for: |Km|^2 on one block and dyadically (Selberg D28).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBlkK

/-! ### |Km|^2 on one block and dyadically (Selberg D28)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_re_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_cmul

/-- info: 'TDLean.Constructive.Cx.blk_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk_h

/-- info: 'TDLean.Constructive.Cx.blk_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk_x

/-- info: 'TDLean.Constructive.Cx.Pmd_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pmd_succ

/-- info: 'TDLean.Constructive.Cx.Pmd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pmd_bd

/-- info: 'TDLean.Constructive.Cx.pos_dyad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pos_dyad

