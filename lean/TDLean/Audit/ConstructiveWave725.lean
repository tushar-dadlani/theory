/-
  TDLean.Audit.ConstructiveWave725 -- axiom guards for: the Poisson-Jensen integrand, pointwise (sharp Turing sides 8) (W725).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPJPoint

/-! ### W725

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cx_zero_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cx_zero_add

/-- info: 'TDLean.Constructive.Cx.cx_add_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cx_add_assoc

/-- info: 'TDLean.Constructive.Cx.gLs_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gLs_append

/-- info: 'TDLean.Constructive.Cx.blI_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blI_append

/-- info: 'TDLean.Constructive.Cx.invL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invL_append

/-- info: 'TDLean.Constructive.Cx.ns_one_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_one_sub_le

/-- info: 'TDLean.Constructive.Cx.prodL_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodL_upper

/-- info: 'TDLean.Constructive.Cx.gLs_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gLs_upper

/-- info: 'TDLean.Constructive.Cx.blI_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blI_eq

/-- info: 'TDLean.Constructive.Cx.sumP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumP_eq

/-- info: 'TDLean.Constructive.Cx.pj_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pj_pt
