/-
  TDLean.Audit.ConstructiveWave554 -- axiom guards for: W554: the pointwise chain from the truncated transform to Xi (Selberg F6).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWire3

/-! ### W554: the pointwise chain from the truncated transform to Xi (Selberg F6)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tri_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri_chain

/-- info: 'TDLean.Constructive.Cx.Kf_uci_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kf_uci_t

/-- info: 'TDLean.Constructive.Cx.pt_wire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_wire

