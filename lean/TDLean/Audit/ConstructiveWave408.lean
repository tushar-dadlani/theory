/-
  TDLean.Audit.ConstructiveWave408 -- axiom guards for: Constructive ladder -- W408: the three-circles chain on a chain of disks.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeZeta

/-! ### Constructive ladder -- W408: the three-circles chain on a chain of disks

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ChainHyp.hexp_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.hexp_mk

/-- info: 'TDLean.Constructive.Cx.ChainHyp.hstep_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.hstep_mk

/-- info: 'TDLean.Constructive.Cx.ChainHyp.hgeo_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.hgeo_mk

/-- info: 'TDLean.Constructive.Cx.ChainHyp.mkTChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.mkTChain

/-- info: 'TDLean.Constructive.Cx.ChainHyp.three_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.three_low

