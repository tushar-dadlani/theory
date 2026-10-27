/-
  TDLean.Audit.ConstructiveWave502 -- axiom guards for: Selberg D2 — the real theta profile.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiR

/-! ### Selberg D2 — the real theta profile

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psR_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psR_bd

/-- info: 'TDLean.Constructive.Cx.gz_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_theta

/-- info: 'TDLean.Constructive.Cx.gz_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_neg

/-- info: 'TDLean.Constructive.Cx.gz_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_pos

