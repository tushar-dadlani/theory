/-
  TDLean.Audit.ConstructiveWave503 -- axiom guards for: Selberg D3 — the eps-weighted universal profile.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxProfE

/-! ### Selberg D3 — the eps-weighted universal profile

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psL_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psL_uci

/-- info: 'TDLean.Constructive.Cx.PE_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PE_eqv

/-- info: 'TDLean.Constructive.Cx.Rpf_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rpf_neg

/-- info: 'TDLean.Constructive.Cx.Rpf_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rpf_pos

