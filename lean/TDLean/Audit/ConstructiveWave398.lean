/-
  TDLean.Audit.ConstructiveWave398 -- axiom guards for: Constructive ladder -- W398: psi through the Perron kernel 1/s.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPerron1Psi

/-! ### Constructive ladder -- W398: psi through the Perron kernel 1/s

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.JK1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JK1_bd

/-- info: 'TDLean.Constructive.Cx.lamT_g1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamT_g1

/-- info: 'TDLean.Constructive.Cx.dsum_g1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_g1

/-- info: 'TDLean.Constructive.Cx.gfac1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gfac1_bd

/-- info: 'TDLean.Constructive.Cx.errsum1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errsum1_bd

/-- info: 'TDLean.Constructive.Cx.mh_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mh_main

/-- info: 'TDLean.Constructive.Cx.psi_perron1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_perron1

