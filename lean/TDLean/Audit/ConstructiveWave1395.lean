/-
  TDLean.Audit.ConstructiveWave1395 -- axiom guards for: W1395: infinite Euler product, sum over generated integers.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBeurlingLim

/-! ### W1395: infinite Euler product, sum over generated integers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Lgs_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lgs_lip

/-- info: 'TDLean.Constructive.Cx.Lgs_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lgs_dbd

/-- info: 'TDLean.Constructive.Cx.euler_inf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.euler_inf

/-- info: 'TDLean.Constructive.Cx.cprod_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cprod_shift

/-- info: 'TDLean.Constructive.Cx.lsumC_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsumC_flatMap

/-- info: 'TDLean.Constructive.Cx.boxsum_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxsum_prod

/-- info: 'TDLean.Constructive.Cx.box_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_euler

/-- info: 'TDLean.Constructive.Cx.gprod_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gprod_close

/-- info: 'TDLean.Constructive.Cx.box_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_close

/-- info: 'TDLean.Constructive.Cx.pow_expC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_expC

/-- info: 'TDLean.Constructive.Cx.monoV_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoV_exp

