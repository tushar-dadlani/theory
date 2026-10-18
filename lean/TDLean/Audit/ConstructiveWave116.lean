/-
  TDLean.Audit.ConstructiveWave116 -- axiom guards for: Constructive ladder --
  the prime number theorem pi(N) log N ~ N with an explicit threshold.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPNTPi

/-! ### Constructive ladder -- `π(N) log N ~ N`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.primePi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.primePi_le

/-- info: 'TDLean.Constructive.Cx.theta_le_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_le_pi

/-- info: 'TDLean.Constructive.Cx.pi_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_split

/-- info: 'TDLean.Constructive.Cx.pi_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_upper

/-- info: 'TDLean.Constructive.Cx.lnat_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_pow2

/-- info: 'TDLean.Constructive.Cx.shift_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_big

/-- info: 'TDLean.Constructive.Cx.pnt_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnt_pi
