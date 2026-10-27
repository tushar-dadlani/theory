/-
  TDLean.Audit.ConstructiveWave511 -- axiom guards for: Selberg D11 — the diagonal re-indexed.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagR

/-! ### Selberg D11 — the diagonal re-indexed

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dsum_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_single

/-- info: 'TDLean.Constructive.Cx.diag_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_nat

/-- info: 'TDLean.Constructive.Cx.diag_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_reindex

