/-
  TDLean.Audit.ConstructiveWave407 -- axiom guards for: Constructive ladder -- W407: the three-circles chain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeChain

/-! ### Constructive ladder -- W407: the three-circles chain

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.TChain.re_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.re_bound

/-- info: 'TDLean.Constructive.Cx.TChain.nsq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.nsq_eq

/-- info: 'TDLean.Constructive.Cx.TChain.nsq_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TChain.nsq_bound

