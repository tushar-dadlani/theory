/-
  TDLean.Audit.ConstructiveWave1358 -- axiom guards for: W1358: odd theta transformation at real points.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddR2

/-! ### W1358: odd theta transformation at real points

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cube_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube_close

/-- info: 'TDLean.Constructive.Cx.cube_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube_bd

/-- info: 'TDLean.Constructive.Cx.tauN_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tauN_bd

/-- info: 'TDLean.Constructive.Cx.ofR_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_cube

/-- info: 'TDLean.Constructive.Cx.odK1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odK1

/-- info: 'TDLean.Constructive.Cx.odK2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odK2

/-- info: 'TDLean.Constructive.Cx.odTB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odTB

/-- info: 'TDLean.Constructive.Cx.odA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odA

/-- info: 'TDLean.Constructive.Cx.odD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odD

/-- info: 'TDLean.Constructive.Cx.odE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odE

/-- info: 'TDLean.Constructive.Cx.odE_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odE_cube

/-- info: 'TDLean.Constructive.Cx.theta_odd_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_odd_real

