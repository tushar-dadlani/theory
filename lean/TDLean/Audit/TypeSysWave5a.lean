/-
  TDLean.Audit.TypeSysWave5a -- axiom guards for: TypeSys W5a: subject reduction.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Subred

/-! ### TypeSys W5a: subject reduction

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.step_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step_inst

/-- info: 'TDLean.TypeSys.conv_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_inst

/-- info: 'TDLean.TypeSys.star_conv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.star_conv

/-- info: 'TDLean.TypeSys.der_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.der_subst

/-- info: 'TDLean.TypeSys.sh_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sh_step

/-- info: 'TDLean.TypeSys.inst_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.inst_free

/-- info: 'TDLean.TypeSys.subred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.subred

/-- info: 'TDLean.TypeSys.subred_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.subred_star

/-- info: 'TDLean.TypeSys.step?_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step?_complete

/-- info: 'TDLean.TypeSys.step?_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step?_none

/-- info: 'TDLean.TypeSys.ty_isNf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ty_isNf

/-- info: 'TDLean.TypeSys.sh_isNf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sh_isNf

/-- info: 'TDLean.TypeSys.sp_not_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sp_not_pi

/-- info: 'TDLean.TypeSys.typed_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.typed_nf

/-- info: 'TDLean.TypeSys.sn_nf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sn_nf

/-- info: 'TDLean.TypeSys.sn_typed_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.sn_typed_nf

/-- info: 'TDLean.TypeSys.nat_sn_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_sn_canonical

/-- info: 'TDLean.TypeSys.nat_sn_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.nat_sn_exact

