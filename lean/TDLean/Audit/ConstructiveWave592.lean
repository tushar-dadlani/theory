/-
  TDLean.Audit.ConstructiveWave592 -- axiom guards for: Riemann-Siegel RS7: Euclidean disks with checkpointed segments, cos decreasing on [0, 2], and the first instance Xi(1000.5) <= 0 (W592).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRS1000
import TDLean.Constructive.CxRSAngle
import TDLean.Constructive.CxRSBox
import TDLean.Constructive.CxRSCert
import TDLean.Constructive.CxRSDisk

/-! ### Riemann-Siegel RS7: Euclidean disks with checkpointed segments, cos decreasing on [0, 2], and the first instance Xi(1000.5) <= 0 (W592)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sqrtUb_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqrtUb_spec

/-- info: 'TDLean.Constructive.Cx.abs_le_of_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_le_of_sq_le

/-- info: 'TDLean.Constructive.Cx.lagrange_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lagrange_id

/-- info: 'TDLean.Constructive.Cx.dot_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dot_le

/-- info: 'TDLean.Constructive.Cx.normSq_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_add_le

/-- info: 'TDLean.Constructive.Cx.modUb_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.modUb_spec

/-- info: 'TDLean.Constructive.Cx.inDk_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_add

/-- info: 'TDLean.Constructive.Cx.inDk_mulC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_mulC

/-- info: 'TDLean.Constructive.Cx.inDk_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_mul

/-- info: 'TDLean.Constructive.Cx.inDk_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_round

/-- info: 'TDLean.Constructive.Cx.inDk_ofZB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_ofZB

/-- info: 'TDLean.Constructive.Cx.inDk_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_box

/-- info: 'TDLean.Constructive.Cx.inDk_of_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_of_norm

/-- info: 'TDLean.Constructive.Cx.kumD_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kumD_chain

/-- info: 'TDLean.Constructive.Cx.term_kumD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_kumD

/-- info: 'TDLean.Constructive.Cx.asyD_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.asyD_chain

/-- info: 'TDLean.Constructive.Cx.term_asyD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_asyD

/-- info: 'TDLean.Constructive.Cx.dkRun_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dkRun_spec

/-- info: 'TDLean.Constructive.Cx.inDk_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inDk_sub

/-- info: 'TDLean.Constructive.Cx.seg_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_chain

/-- info: 'TDLean.Constructive.Cx.kum_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kum_step

/-- info: 'TDLean.Constructive.Cx.term_kumS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_kumS

/-- info: 'TDLean.Constructive.Cx.asy_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.asy_step

/-- info: 'TDLean.Constructive.Cx.term_asyS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_asyS

/-- info: 'TDLean.Constructive.Cx.expBox_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expBox_spec

/-- info: 'TDLean.Constructive.Cx.expBoxN_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expBoxN_spec

/-- info: 'TDLean.Constructive.Cx.rsTerm_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsTerm_spec

/-- info: 'TDLean.Constructive.Cx.S_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S_box

/-- info: 'TDLean.Constructive.Cx.rs_xi_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_xi_sign

/-- info: 'TDLean.Constructive.R.sin_nonneg_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_nonneg_two

/-- info: 'TDLean.Constructive.R.cos_anti_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_anti_two

/-- info: 'TDLean.Constructive.Cx.cos_ge_of_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_ge_of_abs_le

/-- info: 'TDLean.Constructive.Cx.cosLow_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosLow_of

/-- info: 'TDLean.Constructive.Cx.boxLow_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxLow_of

/-- info: 'TDLean.Constructive.Cx.rsOKCxRS1000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsOKCxRS1000

/-- info: 'TDLean.Constructive.Cx.rsTermsCxRS1000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsTermsCxRS1000

/-- info: 'TDLean.Constructive.Cx.rsSegsCxRS1000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSegsCxRS1000

/-- info: 'TDLean.Constructive.Cx.rsSignCxRS1000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSignCxRS1000

