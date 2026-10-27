/-
  TDLean.Audit.ConstructiveWave512 -- axiom guards for: Selberg D12 — a diagonal term is a theta term.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagT

/-! ### Selberg D12 — a diagonal term is a theta term

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lnat3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat3_eq

/-- info: 'TDLean.Constructive.Cx.alF_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alF_eq

/-- info: 'TDLean.Constructive.Cx.alpha_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alpha_r

/-- info: 'TDLean.Constructive.Cx.diag_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_term

