/-
  TDLean.Audit.ConstructiveWave1126 -- axiom guards for: a generic list certificate for the prime part of Weil s formula (gWArith_list); Move 16 H1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMeshPrime

/-! ### W1126

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.vmZB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vmZB

/-- info: 'TDLean.Constructive.Cx.vmPB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vmPB

/-- info: 'TDLean.Constructive.Cx.vmZ_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vmZ_of

/-- info: 'TDLean.Constructive.Cx.vmP_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vmP_of

/-- info: 'TDLean.Constructive.Cx.entOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.entOK

/-- info: 'TDLean.Constructive.Cx.entI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.entI

/-- info: 'TDLean.Constructive.Cx.pent_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pent_spec

/-- info: 'TDLean.Constructive.Cx.sR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sR

/-- info: 'TDLean.Constructive.Cx.prOKr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prOKr

/-- info: 'TDLean.Constructive.Cx.prIr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prIr

/-- info: 'TDLean.Constructive.Cx.prr_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prr_spec

/-- info: 'TDLean.Constructive.Cx.dsum_sR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_sR

/-- info: 'TDLean.Constructive.Cx.knotB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knotB

/-- info: 'TDLean.Constructive.Cx.knot_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.knot_of

/-- info: 'TDLean.Constructive.Cx.gwLam_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLam_list

/-- info: 'TDLean.Constructive.Cx.gWArith_list_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_list_eqv

/-- info: 'TDLean.Constructive.Cx.gWArith_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_list
