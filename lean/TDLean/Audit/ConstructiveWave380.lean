/-
  TDLean.Audit.ConstructiveWave380 -- axiom guards for: Constructive ladder -- W380: open problems stated (zero-free half-planes, power savings, Mertens 1/2, Lindelof, primes).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOpen

/-! ### Constructive ladder -- W380: open problems stated (zero-free half-planes, power savings, Mertens 1/2, Lindelof, primes)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zfhp_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhp_mono

/-- info: 'TDLean.Constructive.Cx.rh_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_zfhp

/-- info: 'TDLean.Constructive.Cx.no_zfhp_below_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_zfhp_below_half

/-- info: 'TDLean.Constructive.Cx.mertens_exponent_ge_half' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_exponent_ge_half

/-- info: 'TDLean.Constructive.Cx.goldbach_upto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.goldbach_upto

/-- info: 'TDLean.Constructive.Cx.legendre_upto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.legendre_upto

/-- info: 'TDLean.Constructive.Cx.twin_upto' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twin_upto

/-- info: 'TDLean.Constructive.Cx.squares_upto' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.squares_upto

