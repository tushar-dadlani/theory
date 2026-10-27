/-
  TDLean.Audit.ConstructiveWave521 -- axiom guards for: Selberg D21 — the diagonal for any weight and interval; eps=0 pairs.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagQ

/-! ### Selberg D21 — the diagonal for any weight and interval; eps=0 pairs

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dspq_step2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dspq_step2

/-- info: 'TDLean.Constructive.Cx.diagq_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diagq_block

/-- info: 'TDLean.Constructive.Cx.ppq_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ppq_pt

/-- info: 'TDLean.Constructive.Cx.ppq_int_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ppq_int_bd

