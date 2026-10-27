/-
  TDLean.Audit.ConstructiveWave505 -- axiom guards for: Selberg D5 — one eps-weighted diagonal integral.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagE

/-! ### Selberg D5 — one eps-weighted diagonal integral

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dg_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dg_pt

/-- info: 'TDLean.Constructive.Cx.dpiece_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpiece_shift

/-- info: 'TDLean.Constructive.Cx.dpiece_PE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpiece_PE

/-- info: 'TDLean.Constructive.Cx.diag_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_eps

