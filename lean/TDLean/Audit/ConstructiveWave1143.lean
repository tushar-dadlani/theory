/-
  TDLean.Audit.ConstructiveWave1143 -- axiom guards for: the mean-zero dual-certificate form of Weil s functional (wb_posZ); Move 16 H2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddW

/-! ### W1143

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ozF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ozF3

/-- info: 'TDLean.Constructive.Cx.ozF3_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ozF3_loc

/-- info: 'TDLean.Constructive.Cx.ozF3_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ozF3_dec

/-- info: 'TDLean.Constructive.Cx.oz_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.oz_main

/-- info: 'TDLean.Constructive.Cx.ozW3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ozW3

/-- info: 'TDLean.Constructive.Cx.oz_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.oz_pt

/-- info: 'TDLean.Constructive.Cx.oz_hpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.oz_hpt

/-- info: 'TDLean.Constructive.Cx.wb_posZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wb_posZ
