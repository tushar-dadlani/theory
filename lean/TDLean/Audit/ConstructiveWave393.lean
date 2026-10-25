/-
  TDLean.Audit.ConstructiveWave393 -- axiom guards for: Constructive ladder -- W393: G'/G on the chain's disks (Borel-Caratheodory + Cauchy estimate).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogDeriv

/-! ### Constructive ladder -- W393: G'/G on the chain's disks (Borel-Caratheodory + Cauchy estimate)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ChainHyp.chain_ld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.chain_ld

