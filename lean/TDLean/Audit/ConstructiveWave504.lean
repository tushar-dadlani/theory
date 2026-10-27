/-
  TDLean.Audit.ConstructiveWave504 -- axiom guards for: Selberg D4 — tools for the diagonal integrals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagI

/-! ### Selberg D4 — tools for the diagonal integrals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hasDerivRM_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivRM_shift

/-- info: 'TDLean.Constructive.Cx.PE_shift_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PE_shift_int

/-- info: 'TDLean.Constructive.Cx.Rpf_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rpf_edge

/-- info: 'TDLean.Constructive.Cx.Rpl_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rpl_uci

