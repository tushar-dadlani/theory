/-
  TDLean.Audit.ConstructiveWave410 -- axiom guards for: Constructive ladder -- W410: iterating the three-circles step along the chain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeIter

/-! ### Constructive ladder -- W410: iterating the three-circles step along the chain

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gaps_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaps_anti

/-- info: 'TDLean.Constructive.Cx.TChain.α_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.α_bits

/-- info: 'TDLean.Constructive.Cx.TChain.Φ_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.Φ_bits

/-- info: 'TDLean.Constructive.Cx.TChain.S_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.S_bits

