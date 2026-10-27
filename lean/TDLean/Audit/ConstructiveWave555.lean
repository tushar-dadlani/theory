/-
  TDLean.Audit.ConstructiveWave555 -- axiom guards for: Selberg F7: low_pt' and the sign link from the chain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWire4

/-! ### Selberg F7: low_pt' and the sign link from the chain

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.low_pt'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_pt'

/-- info: 'TDLean.Constructive.Cx.link_xi_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.link_xi_pos

/-- info: 'TDLean.Constructive.Cx.link_xi_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.link_xi_neg

