/-
  TDLean.Audit.ConstructiveWave571 -- axiom guards for: W571: a kernel certificate for zeta(1/2 + it).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaBox
import TDLean.Constructive.CxZetaCert
import TDLean.Constructive.CxZetaHalf30

/-! ### W571: a kernel certificate for zeta(1/2 + it)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inZB_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_add

/-- info: 'TDLean.Constructive.Cx.inZB_mulC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_mulC

/-- info: 'TDLean.Constructive.Cx.lnat_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_lo

/-- info: 'TDLean.Constructive.Cx.zx_neg_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zx_neg_lo

/-- info: 'TDLean.Constructive.Cx.cos_sub_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_sub_per

/-- info: 'TDLean.Constructive.Cx.cos_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_near

/-- info: 'TDLean.Constructive.Cx.td_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.td_spec

/-- info: 'TDLean.Constructive.Cx.tchk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tchk_spec

/-- info: 'TDLean.Constructive.Cx.zsum_boxB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsum_boxB

/-- info: 'TDLean.Constructive.Cx.emS_cq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS_cq

/-- info: 'TDLean.Constructive.Cx.inv_cqc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_cqc

/-- info: 'TDLean.Constructive.Cx.npow_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_sub_one

/-- info: 'TDLean.Constructive.Cx.tail_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_box

/-- info: 'TDLean.Constructive.Cx.zetaE_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_box

/-- info: 'TDLean.Constructive.Cx.zline_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zline_box

/-- info: 'TDLean.Constructive.Cx.zline_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zline_bounds

/-- info: 'TDLean.Constructive.Cx.zcert30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcert30

/-- info: 'TDLean.Constructive.Cx.tcs30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcs30

/-- info: 'TDLean.Constructive.Cx.zeta_half30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half30

