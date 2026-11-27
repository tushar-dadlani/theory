/-
  TDLean.Audit.TypeSysWave3b -- axiom guards for: TypeSys W3b: canonicity for Nat in System F.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Canon

/-! ### TypeSys W3b: canonicity for Nat in System F

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.step_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step_lift

/-- info: 'TDLean.TypeSys.conv_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_lift

/-- info: 'TDLean.TypeSys.thin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.thin

/-- info: 'TDLean.TypeSys.gen_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.gen_lam

/-- info: 'TDLean.TypeSys.gen_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.gen_app

/-- info: 'TDLean.TypeSys.gen_var' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.gen_var

/-- info: 'TDLean.TypeSys.gen_sp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.gen_sp

/-- info: 'TDLean.TypeSys.conv_sh_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_sh_nf

/-- info: 'TDLean.TypeSys.ne_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ne_x

/-- info: 'TDLean.TypeSys.canon_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.canon_x

/-- info: 'TDLean.TypeSys.ne_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ne_f

/-- info: 'TDLean.TypeSys.canon_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.canon_f

/-- info: 'TDLean.TypeSys.ne_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ne_X

/-- info: 'TDLean.TypeSys.canon_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.canon_X

/-- info: 'TDLean.TypeSys.ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ne_nil

/-- info: 'TDLean.TypeSys.nat_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_canonical

/-- info: 'TDLean.TypeSys.etaOne_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.etaOne_check

/-- info: 'TDLean.TypeSys.etaOne_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.etaOne_ne_one

/-- info: 'TDLean.TypeSys.etaOne_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.etaOne_app

/-- info: 'TDLean.TypeSys.nat_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_counts


/-- info: 'TDLean.TypeSys.count_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.count_unique
